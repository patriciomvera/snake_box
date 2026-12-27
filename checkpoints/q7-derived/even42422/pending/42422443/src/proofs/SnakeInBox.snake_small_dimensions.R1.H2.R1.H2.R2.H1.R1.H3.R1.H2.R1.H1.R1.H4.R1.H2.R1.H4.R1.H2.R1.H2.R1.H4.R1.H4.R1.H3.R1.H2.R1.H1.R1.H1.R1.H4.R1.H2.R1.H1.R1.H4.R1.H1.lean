import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s32596 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506485) (lf 90117) (lf 90117)) (node (lf 8486322024707295297670) (lf 7895990182247599030312) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410416439435) (lf 1004411578487455764) (lf 120410416439435) (lf 120410416439435)) (node (lf 1876069) (lf 828743701202665492) (lf 1876069) (lf 1876069))) (node (node (lf 13624270987) (lf 3195235) (lf 13624270987) (lf 13624270987)) (node (lf 1433647) (lf 8855337969871575646252) (lf 1433647) (lf 1433647)) (node (lf 62128917192777) (lf 1004406082942500914) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194347) (lf 9002857874867945439268) (lf 16175194347) (lf 16175194347))) (node (node (lf 1237139) (lf 1008913530458210348) (lf 1237139) (lf 1237139)) (node (lf 135802102669491) (lf 1135030259721961524) (lf 135802102669491) (lf 135802102669491)) (node (lf 134705007206597) (lf 1004417079669555274) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577781943) (lf 7453367409167124955186) (lf 16577781943) (lf 16577781943))) (node (node (lf 270351) (lf 12214255632) (lf 270351) (lf 270351)) (node (lf 138551150084252) (lf 8265105225299742343240) (lf 138551150084252) (lf 138551150084252)) (node (lf 6510321693) (lf 7453331359479384997900) (lf 6510321693) (lf 6510321693)) (node (lf 2105535) (lf 9003002003250161090620) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1335435) (lf 3260741) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 109962437656616) (lf 1400875) (lf 1400875)) (node (lf 6241787973) (lf 1004400584444756004) (lf 6241787973) (lf 6241787973)) (node (lf 1958119) (lf 909808495837659156) (lf 1958119) (lf 1958119))) (node (node (lf 94568470126724) (lf 3375481) (lf 94568470126724) (lf 94568470126724)) (node (lf 7583686673) (lf 100067235512366) (lf 7583686673) (lf 7583686673)) (node (lf 102158438020456222141603906) (lf 860290895269298232) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1990771) (lf 936838888352776228) (lf 1990771) (lf 1990771))) (node (node (lf 101165808402580) (lf 13826023502) (lf 101165808402580) (lf 101165808402580)) (node (lf 1405189058262892584) (lf 116560715481146) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 135804116066455) (lf 120959097602136) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712114361) (lf 945853785531105330) (lf 16712114361) (lf 16712114361))) (node (node (lf 1237135) (lf 963883575726948368) (lf 1237135) (lf 1237135)) (node (lf 5704851525) (lf 8265105231896812109908) (lf 5704851525) (lf 5704851525)) (node (lf 1135030266232520916) (lf 9002902897670079692812) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8658034785) (lf 9002947964452679057476) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 10000375941) (lf 3440975) (lf 10000375941) (lf 10000375941)) (node (lf 8633913991695816810658) (lf 8043708250025619996712) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 100949364644900102929465358) (lf 990896932388569124) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175112393) (lf 1098959680724369428) (lf 16175112393) (lf 16175112393))) (node (node (lf 3422724115) (lf 3408255) (lf 3422724115) (lf 3422724115)) (node (lf 1089973376620322978) (lf 954863182198259764) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8929188018558074372242) (lf 891817742196850748) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727597867061) (lf 7231952430489609371686) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1286173) (lf 1080977171206242382) (lf 1286173) (lf 1286173)) (node (lf 138001394393267) (lf 117661569302606) (lf 138001394393267) (lf 138001394393267)) (node (lf 12691900403601495457864) (lf 6789140486433576091660) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 2072701) (lf 882806689282687032) (lf 2072701) (lf 2072701))) (node (node (lf 1368227) (lf 819740897712701468) (lf 1368227) (lf 1368227)) (node (lf 98531217821732469624815622) (lf 860278797688422412) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 106389051217826615441096736) (lf 76973062422540) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3178773) (lf 936859779073704010) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13356032135) (lf 3211609) (lf 13356032135) (lf 13356032135)) (node (lf 4094009357) (lf 100067101294636) (lf 4094009357) (lf 4094009357)) (node (lf 5436465225) (lf 105014501408806) (lf 5436465225) (lf 5436465225)) (node (lf 7315742795) (lf 8117369123332002562084) (lf 7315742795) (lf 7315742795))) (node (node (lf 46732801187861) (lf 900827138327379996) (lf 46732801187861) (lf 46732801187861)) (node (lf 64325524332597) (lf 927851479636181044) (lf 64325524332597) (lf 64325524332597)) (node (lf 51133264076821) (lf 1004418178778546244) (lf 51133264076821) (lf 51133264076821)) (node (lf 1135043461982863588) (lf 7453367404769078444074) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 121506840682645) (lf 11543085072) (lf 121506840682645) (lf 121506840682645)) (node (lf 68723570860077) (lf 138552827412566) (lf 68723570860077) (lf 68723570860077)) (node (lf 9224371956933029609626) (lf 7674611223571009454092) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153060609606975708) (lf 1098979471933669432) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1368103) (lf 8265042150715703230492) (lf 1368103) (lf 1368103)) (node (lf 1477229061658452038) (lf 122604942622732) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 106994141370981130044981282) (lf 9002758786880050085908) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260709) (lf 9003002014245277368400) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 155659) (lf 3506487) (lf 155659) (lf 155659)) (node (lf 3825541159) (lf 900812289283096616) (lf 3825541159) (lf 3825541159)) (node (lf 1053962173196812426) (lf 945860935041040404) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7852564549) (lf 846758099712180244) (lf 7852564549) (lf 7852564549))) (node (node (lf 7453250302387237781643) (lf 3244397) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384971431) (lf 7896161321232462676012) (lf 131403384971431) (lf 131403384971431)) (node (lf 123709085573321) (lf 1004411580500721714) (lf 123709085573321) (lf 123709085573321)) (node (lf 16040943823) (lf 7748515306650433257508) (lf 16040943823) (lf 16040943823))) (node (node (lf 12282159251) (lf 1335348) (lf 12282159251) (lf 12282159251)) (node (lf 135801968320663) (lf 109963377180726) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098999269653364932) (lf 111063493083210) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 66528305946681) (lf 8117450195821876772914) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 188431) (lf 14227767312) (lf 188431) (lf 188431)) (node (lf 1564859) (lf 9150566955237920948296) (lf 1564859) (lf 1564859)) (node (lf 68725718556701) (lf 7305793435686459179020) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056383) (lf 891820485607211076) (lf 2056383) (lf 2056383)))) (node (node (node (lf 7158066364012550996100) (lf 3211591) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884478223274941366282) (lf 119858042454056) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6241787917) (lf 1004406082002976804) (lf 6241787917) (lf 6241787917)) (node (lf 16040911047) (lf 8117504222524730900500) (lf 16040911047) (lf 16040911047))) (node (node (lf 5301985295) (lf 3473785) (lf 5301985295) (lf 5301985295)) (node (lf 7583637521) (lf 113261375242286) (lf 7583637521) (lf 7583637521)) (node (lf 102158438020456222074355730) (lf 1004413779926663224) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577896691) (lf 945846087607533604) (lf 16577896691) (lf 16577896691))) (node (node (lf 6107144219) (lf 14631329882) (lf 6107144219) (lf 6107144219)) (node (lf 16711622825) (lf 136351925076026) (lf 16711622825) (lf 16711622825)) (node (lf 1108007568553853078) (lf 120959097733212) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389615675) (lf 990889781804892210) (lf 8389615675) (lf 8389615675))) (node (node (lf 8191210140627507527822) (lf 963886874261880848) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1026937276696404162) (lf 8855419057754612645974) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1135028616763703452) (lf 8117477196528920117260) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 17249050849) (lf 9002956971651933814852) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13221666949) (lf 3162451) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 8265096200508301541416) (lf 1417261) (lf 1417261)) (node (lf 114912858300559) (lf 1099000915631702052) (lf 114912858300559) (lf 114912858300559)) (node (lf 15369576617) (lf 6936741473815424745508) (lf 15369576617) (lf 15369576617))) (node (node (lf 10403094675) (lf 89620666875920) (lf 10403094675) (lf 10403094675)) (node (lf 33538930286643) (lf 12482723892) (lf 33538930286643) (lf 33538930286643)) (node (lf 51133264076883) (lf 105015977639996) (lf 51133264076883) (lf 51133264076883)) (node (lf 112434676557187077582389332) (lf 882796793678037030) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 85837127537679366701088780) (lf 1117015865977405536) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 138001260109995) (lf 136353267253326) (lf 138001260109995) (lf 138001260109995)) (node (lf 67626072629275) (lf 7453223273088327909388) (lf 67626072629275) (lf 67626072629275)) (node (lf 68726792364093) (lf 909828285704781880) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 88253503491431971867082756) (lf 109961632350236) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 118210990497927) (lf 1004403881369075724) (lf 118210990497927) (lf 118210990497927)) (node (lf 141302345474257) (lf 6567779561946705330196) (lf 141302345474257) (lf 141302345474257)) (node (lf 3375389) (lf 9002956974950468698186) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1646725) (lf 3473755) (lf 1646725) (lf 1646725)) (node (lf 59926403915789) (lf 113261241024556) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750412361) (lf 860290894329774122) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040943787) (lf 7305739405685070168100) (lf 16040943787) (lf 16040943787))) (node (node (lf 10182981059645083369476) (lf 981874339434151964) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 33538661720085) (lf 954876376337989684) (lf 33538661720085) (lf 33538661720085)) (node (lf 64327672045637) (lf 1004423676336767044) (lf 64327672045637) (lf 64327672045637)) (node (lf 1135043461982748884) (lf 891806191956049962) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 103914386137229) (lf 1008900880973791248) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723570745373) (lf 138553095848026) (lf 68723570745373) (lf 68723570745373)) (node (lf 6510321755) (lf 7305712370893166362636) (lf 6510321755) (lf 6510321755)) (node (lf 1139548161054572732) (lf 882808886963765308) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 88859811084653856798556166) (lf 9298140883638609985564) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490512069) (lf 860278798225293332) (lf 13490512069) (lf 13490512069)) (node (lf 1876163) (lf 7231925398996240449556) (lf 1876163) (lf 1876163)) (node (lf 3211559) (lf 1098993765584666706) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 1204357) (lf 1204357)) (node (lf 11342766245) (lf 981877083783725096) (lf 11342766245) (lf 11342766245)) (node (lf 7315529803) (lf 990896931314827284) (lf 7315529803) (lf 7315529803)) (node (lf 1876165) (lf 7748515297854340235284) (lf 1876165) (lf 1876165))) (node (node (lf 3020038157) (lf 3441009) (lf 3020038157) (lf 3020038157)) (node (lf 1071961176664260750) (lf 9150548925446248644652) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1080987069898670280) (lf 945860937054306354) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16040714415) (lf 9002893903664964468772) (lf 16040714415) (lf 16040714415))) (node (node (lf 14429905047) (lf 13087719478) (lf 14429905047) (lf 14429905047)) (node (lf 9076653869361651826838) (lf 119858981978166) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098999269653250196) (lf 114362027802704) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 13872496543863466033208) (lf 891810588660383794) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1319063) (lf 16107044880) (lf 1319063) (lf 1319063)) (node (lf 581699) (lf 9298276015816687157320) (lf 581699) (lf 581699)) (node (lf 123709890977949) (lf 882782498684698636) (lf 123709890977949) (lf 123709890977949)) (node (lf 1958111) (lf 909834882774548548) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4630618117) (lf 3375433) (lf 4630618117) (lf 4630618117)) (node (lf 129204361732267) (lf 138549740404776) (lf 129204361732267) (lf 129204361732267)) (node (lf 7315431437) (lf 1004411579561197604) (lf 7315431437) (lf 7315431437)) (node (lf 15503777959) (lf 8117513229723985657876) (lf 15503777959) (lf 15503777959))) (node (node (lf 13892706439) (lf 3375485) (lf 13892706439) (lf 13892706439)) (node (lf 92484965266054652776169490) (lf 123156980039726) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 133605361361107) (lf 105015709204536) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577880275) (lf 1098968476817227812) (lf 16577880275) (lf 16577880275))) (node (node (lf 12550643867) (lf 16107724912) (lf 12550643867) (lf 12550643867)) (node (lf 67623924949035) (lf 116561655005256) (lf 67623924949035) (lf 67623924949035)) (node (lf 66526426882133) (lf 7231790286609372577804) (lf 66526426882133) (lf 66526426882133)) (node (lf 16980599003) (lf 846777890921480248) (lf 16980599003) (lf 16980599003))) (node (node (lf 1319069) (lf 1080987063388209168) (lf 1319069) (lf 1319069)) (node (lf 1026937276495052932) (lf 9298167937122211463254) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 778327) (lf 936825694213242892) (lf 778327) (lf 778327)) (node (lf 1157563659344281824) (lf 990899677409542212) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 1171591) (lf 3424597) (lf 1171591) (lf 1171591)) (node (lf 7315234859) (lf 8855446054063609479208) (lf 7315234859) (lf 7315234859)) (node (lf 131405532717255) (lf 1004406082137194534) (lf 131405532717255) (lf 131405532717255)) (node (lf 16711753897) (lf 765702102512386084) (lf 16711753897) (lf 16711753897))) (node (node (lf 14161207443) (lf 113260637044752) (lf 14161207443) (lf 14161207443)) (node (lf 33538661834789) (lf 13825065012) (lf 33538661834789) (lf 33538661834789)) (node (lf 51132995625029) (lf 1098983325056270396) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104933028083) (lf 91266713583654) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 85837127663781805736230924) (lf 11274616848) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 9224227824150620029098) (lf 123159530176596) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 121510733439179) (lf 9002749775282748817420) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792886373586534460) (lf 936849883469054008) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 88255274414894044026257412) (lf 119857237147676) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8486466154191170060422) (lf 909832137485139980) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1153045214564941984) (lf 7305649324896429572116) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3490077) (lf 990902975944425546) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2885787659) (lf 3375457) (lf 2885787659) (lf 2885787659)) (node (lf 103915460059277) (lf 123156845821996) (lf 103915460059277) (lf 103915460059277)) (node (lf 53331750412305) (lf 1004417077522071594) (lf 53331750412305) (lf 53331750412305)) (node (lf 1126030764498567338) (lf 828752498637864996) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 14295408787) (lf 11275624488) (lf 14295408787) (lf 14295408787)) (node (lf 93091568025198314593337364) (lf 963886874261880884) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726248130400632900) (lf 1099000917779185732) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986667575) (lf 7231952437086679138354) (lf 7986667575) (lf 7986667575))) (node (node (lf 6936696433977169445004) (lf 963865983540641808) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 139100906021037) (lf 136355548954736) (lf 139100906021037) (lf 139100906021037)) (node (lf 51133398294557) (lf 7231952416195958210572) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056879) (lf 7674755365147364638780) (lf 1056879) (lf 1056879))) (node (node (lf 127005338443943) (lf 7379472340983537303592) (lf 127005338443943) (lf 127005338443943)) (node (lf 14027399365) (lf 1004400583371014164) (lf 14027399365) (lf 14027399365)) (node (lf 1892547) (lf 7748434233061047418900) (lf 1892547) (lf 1892547)) (node (lf 3326251) (lf 1098999263142838360) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1204359) (lf 3277117) (lf 1204359) (lf 1204359)) (node (lf 12416524453) (lf 100066832859176) (lf 12416524453) (lf 12416524453)) (node (lf 5033730061) (lf 860278799299035172) (lf 5033730061) (lf 5033730061)) (node (lf 15369543845) (lf 9002893894868871446548) (lf 15369543845) (lf 15369543845))) (node (node (lf 85771370446980) (lf 3195253) (lf 85771370446980) (lf 85771370446980)) (node (lf 3154485265) (lf 837765192095268910) (lf 3154485265) (lf 3154485265)) (node (lf 1080987069898670280) (lf 990896933328093234) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 13577380161132323242064) (lf 9002902910864219226148) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1319061) (lf 13087752250) (lf 1319061) (lf 1319061)) (node (lf 66524279136309) (lf 138550679928886) (lf 66524279136309) (lf 66524279136309)) (node (lf 103367511432038939215151126) (lf 1099000918584492112) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775554745) (lf 9002920932959310135346) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1269911) (lf 954873077803057168) (lf 1269911) (lf 1269911)) (node (lf 1630403) (lf 8855401038958056620110) (lf 1630403) (lf 1630403)) (node (lf 139103322218709) (lf 7453376395475658784780) (lf 139103322218709) (lf 139103322218709)) (node (lf 8658067577) (lf 7748569367438147846212) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1155205) (lf 3391821) (lf 1155205) (lf 1155205)) (node (lf 102816082649227) (lf 8265042157312772997160) (lf 102816082649227) (lf 102816082649227)) (node (lf 1695823) (lf 945860936114782244) (lf 1695823) (lf 1695823)) (node (lf 16711999689) (lf 81371108933652) (lf 16711999689) (lf 16711999689))) (node (node (lf 5435957261) (lf 3506557) (lf 5435957261) (lf 5435957261)) (node (lf 133603213631667) (lf 8265069182209072152622) (lf 133603213631667) (lf 133603213631667)) (node (lf 120410953375891) (lf 1098983324787834936) (lf 120410953375891) (lf 120410953375891)) (node (lf 16309182643) (lf 6789203551122010554406) (lf 16309182643) (lf 16309182643))) (node (node (lf 12550627467) (lf 16913031292) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124558541550665754) (lf 131954818023496) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332287332425) (lf 666609717912698892) (lf 53332287332425) (lf 53332287332425)) (node (lf 16846250203) (lf 7674728341350577111096) (lf 16846250203) (lf 16846250203))) (node (node (lf 319523) (lf 92369446043676) (lf 319523) (lf 319523)) (node (lf 43435608825863) (lf 9298276029010826690656) (lf 43435608825863) (lf 43435608825863)) (node (lf 1827031) (lf 945832893468000268) (lf 1827031) (lf 1827031)) (node (lf 3285391) (lf 108858899628102) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208351879) (lf 3424599) (lf 11208351879) (lf 11208351879)) (node (lf 59926403964941) (lf 819749693805723692) (lf 59926403964941) (lf 59926403964941)) (node (lf 8781650092566125297806) (lf 936853736994242598) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1117019166727536808) (lf 7231925407792333471780) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 7748434236364146507923) (lf 131952334995472) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64324987412517) (lf 15033172020) (lf 64324987412517) (lf 64324987412517)) (node (lf 46734814781461) (lf 1004413780731969604) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104933028053) (lf 7453313361573549899818) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 103914386186381) (lf 1008898681950502928) (lf 103914386186381) (lf 103914386186381)) (node (lf 1548349) (lf 119861129461846) (lf 1548349) (lf 1548349)) (node (lf 121510733373595) (lf 747674509863337996) (lf 121510733373595) (lf 121510733373595)) (node (lf 141304224719069) (lf 990893079266000952) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1026915284316102818) (lf 138548935098396) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 48933166964805) (lf 105012756414476) (lf 48933166964805) (lf 48933166964805)) (node (lf 876645) (lf 9002749779680795328532) (lf 876645) (lf 876645)) (node (lf 3522847) (lf 990906273405534288) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10403029131) (lf 3490145) (lf 10403029131) (lf 10403029131)) (node (lf 95119165653132) (lf 7600959372857044434988) (lf 95119165653132) (lf 95119165653132)) (node (lf 5436416017) (lf 1099000916034355242) (lf 5436416017) (lf 5436416017)) (node (lf 110016824881924623630630956) (lf 7674692301558441803812) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 14295408773) (lf 900814494413422636) (lf 14295408773) (lf 14295408773)) (node (lf 93696104730989123407855654) (lf 981902372551442484) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134705007206611) (lf 108864469663814) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712130743) (lf 7674692309255023198258) (lf 16712130743) (lf 16712130743))) (node (node (lf 8117414155484147122316) (lf 117653515960336) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 138551150198956) (lf 7896161336625625464904) (lf 138551150198956) (lf 138551150198956)) (node (lf 6510321749) (lf 8117396131735627300876) (lf 6510321749) (lf 6510321749)) (node (lf 2105595) (lf 936852083834486844) (lf 2105595) (lf 2105595))) (node (node (lf 6715398561535624495238) (lf 783718697629237288) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1663051) (lf 1004406080929234964) (lf 1663051) (lf 1663051)) (node (lf 1925283) (lf 6936804515414115024916) (lf 1925283) (lf 1925283)) (lf 3309875))))) (node (node (node (node (node (lf 155653) (lf 3359031) (lf 155653) (lf 155653)) (node (lf 1384489) (lf 819747494782468136) (lf 1384489) (lf 1384489)) (node (lf 1053962173398212802) (lf 909832138022010900) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7852630117) (lf 9002839851673342902292) (lf 7852630117) (lf 7852630117))) (node (node (lf 11476885643) (lf 3309923) (lf 11476885643) (lf 11476885643)) (node (lf 3154468903) (lf 9150485875051465343020) (lf 3154468903) (lf 3154468903)) (node (lf 53331750363153) (lf 882810542271004722) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175194343) (lf 7305793448880598712356) (lf 16175194343) (lf 16175194343))) (node (node (lf 1237127) (lf 1116987276527599660) (lf 1237127) (lf 1237127)) (node (lf 101717107859607) (lf 1135039055815114804) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510330671253) (lf 111063492919370) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577650871) (lf 7674728338052042227762) (lf 16577650871) (lf 16577650871))) (node (node (lf 221207) (lf 12482723856) (lf 221207) (lf 221207)) (node (lf 516155) (lf 9150548940839411433544) (lf 516155) (lf 516155)) (node (lf 68725987057693) (lf 7674692288364302270476) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056439) (lf 7453376426261984362564) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1597579) (lf 3293509) (lf 1597579) (lf 1597579)) (node (lf 32438747504683) (lf 113260972589096) (lf 32438747504683) (lf 32438747504683)) (node (lf 7315529797) (lf 860288694903832612) (lf 7315529797) (lf 7315529797)) (node (lf 2023655) (lf 9002920916466635718676) (lf 2023655) (lf 2023655))) (node (node (lf 1171471) (lf 3408249) (lf 1171471) (lf 1171471)) (node (lf 3020234769) (lf 7822239238048180518958) (lf 3020234769) (lf 3020234769)) (node (lf 102157552558725185994768402) (lf 1004406083345154104) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7852679251) (lf 8117504231320823922724) (lf 7852679251) (lf 7852679251))) (node (node (lf 1269787) (lf 14228676692) (lf 1269787) (lf 1269787)) (node (lf 12416639145) (lf 117660227125306) (lf 12416639145) (lf 12416639145)) (node (lf 1108007568553951430) (lf 12818677848) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17249018041) (lf 9002956961756329164850) (lf 17249018041) (lf 17249018041))) (node (node (lf 1564823) (lf 1008919572671741968) (lf 1564823) (lf 1564823)) (node (lf 6778593349) (lf 9150548947436481200212) (lf 6778593349) (lf 6778593349)) (node (lf 1008927827197329564) (lf 7674755338759085572108) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 8657969249) (lf 945863679793578052) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 11074117765) (lf 3457359) (lf 11074117765) (lf 11074117765)) (node (lf 8633859947400709554314) (lf 8265069178910537269288) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100949364644900102929432590) (lf 105014367191076) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175112361) (lf 6936723459416915230756) (lf 16175112361) (lf 16175112361))) (node (node (lf 5570207763) (lf 3441023) (lf 5570207763) (lf 5570207763)) (node (lf 1089971177395601554) (lf 981884780365135924) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8929206032956583854226) (lf 1004411581171810364) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 66528306044981) (lf 9002839861568947552294) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 33537050976269) (lf 981902377450422358) (lf 33537050976269) (lf 33537050976269)) (node (lf 103916399583387) (lf 119860592590926) (lf 103916399583387) (lf 103916399583387)) (node (lf 12691900407449987481672) (lf 6936714439023520940044) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 68727329366109) (lf 9002893914660080746552) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1400995) (lf 10469408796) (lf 1400995) (lf 1400995)) (node (lf 98531217821735768159698950) (lf 860280996711710732) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 106390194929471084095537184) (lf 1098955282677694476) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3277077) (lf 8117504252211544850506) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1384583) (lf 3277145) (lf 1384583) (lf 1384583)) (node (lf 7315365933) (lf 7822239236948668891180) (lf 7315365933) (lf 7315365933)) (node (lf 6510223439) (lf 1098983323579875366) (lf 6510223439) (lf 6510223439)) (node (lf 7315742763) (lf 9002812838871671652388) (lf 7315742763) (lf 7315742763))) (node (node (lf 10182836931262867980292) (lf 927831143905607708) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 31339638464533) (lf 954873077803057204) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327403610181) (lf 107764958036036) (lf 64327403610181) (lf 64327403610181)) (node (lf 1135043461982863572) (lf 7674728333653995716650) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 103914654638221) (lf 900814488306286608) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723570860061) (lf 123159932829786) (lf 68723570860061) (lf 68723570860061)) (node (lf 9224371956382669815962) (lf 765688908372852748) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609606975676) (lf 7453367414664683094076) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 30239724216359) (lf 7896161312436369653788) (lf 30239724216359) (lf 30239724216359)) (node (lf 1477229061658452036) (lf 1098983321835044876) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 1892581) (lf 9002776801278559600660) (lf 1892581) (lf 1892581)) (node (lf 3309861) (lf 1098992666073202768) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522871) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825541157) (lf 927833887449972776) (lf 3825541157) (lf 3825541157)) (node (lf 8634058124478159274122) (lf 1004418175557320724) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7852564517) (lf 9002857866071852417044) (lf 7852564517) (lf 7852564517))) (node (node (lf 1155085) (lf 3309933) (lf 1155085) (lf 1155085)) (node (lf 131403384971407) (lf 8265096202707324796972) (lf 131403384971407) (lf 131403384971407)) (node (lf 132505178595529) (lf 909832140035276850) (lf 132505178595529) (lf 132505178595529)) (node (lf 16040943791) (lf 882795692824231972) (lf 16040943791) (lf 16040943791))) (node (node (lf 14429642899) (lf 1597492) (lf 14429642899) (lf 14429642899)) (node (lf 7010591510958326464662) (lf 113261912113206) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 990909030104334484) (lf 122609103372362) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 13872528070710259515480) (lf 882803390747803698) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 778263) (lf 14362001424) (lf 778263) (lf 778263)) (node (lf 1564855) (lf 8855446071655795523656) (lf 1564855) (lf 1564855)) (node (lf 8389369885) (lf 7453367388276404027404) (lf 8389369885) (lf 8389369885)) (node (lf 2023663) (lf 9002902928456405270596) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1089541) (lf 3260743) (lf 1089541) (lf 1089541)) (node (lf 90068884532266470469812234) (lf 123156577386536) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7315529741) (lf 882810541331480612) (lf 7315529741) (lf 7315529741)) (node (lf 16040911015) (lf 936830093601931284) (lf 16040911015) (lf 16040911015))) (node (node (lf 11745222795) (lf 3506553) (lf 11745222795) (lf 11745222795)) (node (lf 1466419) (lf 116559910174766) (lf 1466419) (lf 1466419)) (node (lf 120410953392339) (lf 936853738202202168) (lf 120410953392339) (lf 120410953392339)) (node (lf 16846332147) (lf 9002956954059747770404) (lf 16846332147) (lf 16846332147))) (node (node (lf 6107389979) (lf 15033720928) (lf 6107389979) (lf 6107389979)) (node (lf 136351858475176) (lf 138550948364346) (lf 136351858475176) (lf 136351858475176)) (node (lf 9076798001593970114710) (lf 122610311331932) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255135803) (lf 9003001997752602951730) (lf 8255135803) (lf 8255135803))) (node (node (lf 2214830097) (lf 1117009263874179088) (lf 2214830097) (lf 2214830097)) (node (lf 954873085387358340) (lf 9150566962934502342742) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1135030266232471708) (lf 909804097791148044) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 17249018097) (lf 990899676335767620) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13221798021) (lf 3277139) (lf 13221798021) (lf 13221798021)) (node (lf 3020251173) (lf 9150539916047970631720) (lf 3020251173) (lf 3020251173)) (node (lf 131405666967751) (lf 860280998456541222) (lf 131405666967751) (lf 131405666967751)) (node (lf 16712081609) (lf 7231889378995314442276) (lf 16712081609) (lf 16712081609))) (node (node (lf 12013707411) (lf 1335312) (lf 12013707411) (lf 12013707411)) (node (lf 31339638579237) (lf 954865381221548084) (lf 31339638579237) (lf 31339638579237)) (node (lf 48933972369477) (lf 122608163684412) (lf 48933972369477) (lf 48933972369477)) (node (lf 112434528969722038816768052) (lf 7674755353052736733222) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 85837127663781805736280084) (lf 783712100156669968) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 138001260109979) (lf 138552290541646) (lf 138001260109979) (lf 138001260109979)) (node (lf 104576584825608357357961290) (lf 7674584201973245181964) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 114852675792889672658419804) (lf 8117477220718175928376) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 88255274414894044227608610) (lf 113260167282716) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8486466157489772093634) (lf 860290892316508172) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 123709890896033) (lf 6789140490831622602772) (lf 123709890896033) (lf 123709890896033)) (node (lf 3391773) (lf 990902974870650954) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1646761) (lf 3490139) (lf 1646761) (lf 1646761)) (node (lf 59927477723149) (lf 116559775957036) (lf 59927477723149) (lf 59927477723149)) (node (lf 62127843434569) (lf 882810541734133802) (lf 62127843434569) (lf 62127843434569)) (node (lf 16846250187) (lf 7453313358275015016484) (lf 16846250187) (lf 16846250187))) (node (node (lf 83418980840616371454885892) (lf 1008913529384468508) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 64325524299813) (lf 963883575726948404) (lf 64325524299813) (lf 64325524299813)) (node (lf 51132995510293) (lf 107764958199876) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023543) (lf 936842188229836842) (lf 2023543) (lf 2023543))) (node (node (lf 121506572181645) (lf 1080958476085461008) (lf 121506572181645) (lf 121506572181645)) (node (lf 11658900734477227950124) (lf 131956428636256) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 68725987057755) (lf 7674647252368028483596) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153060609204125884) (lf 8117450201319434911804) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 88859811120682653817520134) (lf 9150593952646429409308) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14027399367) (lf 1004393986301149204) (lf 14027399367) (lf 14027399367)) (node (lf 1876131) (lf 7305712375291212873748) (lf 1876131) (lf 1876131)) (node (lf 3162411) (lf 9003002015344788996178) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1335429) (lf 3440955) (lf 1335429) (lf 1335429)) (node (lf 12416524455) (lf 1008898681950601256) (lf 12416524455) (lf 12416524455)) (node (lf 5436432397) (lf 105013293449236) (lf 5436432397) (lf 5436432397)) (node (lf 1876133) (lf 882786896731209748) (lf 1876133) (lf 1876133))) (node (node (lf 95118293049483) (lf 3457393) (lf 95118293049483) (lf 95118293049483)) (node (lf 1071961176664227982) (lf 8855446056262632734764) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 123159329751240) (lf 1004418177570586674) (lf 123159329751240) (lf 123159329751240)) (node (lf 8855513644349823500462) (lf 7674737337554715590692) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1237141) (lf 12482723875) (lf 1237141) (lf 1237141)) (node (lf 9076653868811560468630) (lf 123157516910646) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761367) (lf 122609505861712) (lf 1761367) (lf 1761367)) (node (lf 13872528070710259286072) (lf 9002902918560800620594) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1319055) (lf 16643981328) (lf 1319055) (lf 1319055)) (node (lf 614467) (lf 8265096221399022469198) (lf 614467) (lf 614467)) (node (lf 139103053766869) (lf 8117450174931155845132) (lf 139103053766869) (lf 139103053766869)) (node (lf 1958079) (lf 8117477227315245695044) (lf 1958079) (lf 1958079)))) (node (node (node (lf 2483200005) (lf 3424585) (lf 2483200005) (lf 2483200005)) (node (lf 102815948431499) (lf 7600959370658021179432) (lf 102815948431499) (lf 102815948431499)) (node (lf 7315628045) (lf 909832139095752740) (lf 7315628045) (lf 7315628045)) (node (lf 16712081639) (lf 945837292856688660) (lf 16712081639) (lf 16712081639))) (node (node (lf 13892968591) (lf 3391869) (lf 13892968591) (lf 13892968591)) (node (lf 92487031301390908245950482) (lf 131953073193006) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 120410819158163) (lf 122607895248952) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577880243) (lf 990882085223497764) (lf 16577880243) (lf 16577880243))) (node (node (lf 14698127515) (lf 16644333688) (lf 14698127515) (lf 14698127515)) (node (lf 67623924949019) (lf 117661166649416) (lf 67623924949019) (lf 67623924949019)) (node (lf 53332287348809) (lf 7453151215494289850380) (lf 53332287348809) (lf 53332287348809)) (node (lf 16980598971) (lf 9002857885863061717048) (lf 16980598971) (lf 16980598971))) (node (node (lf 15100813469) (lf 1117015860944044048) (lf 15100813469) (lf 15100813469)) (node (lf 1630279) (lf 9298276023513268551766) (lf 1630279) (lf 1630279)) (node (lf 778319) (lf 8117504218126684389388) (lf 778319) (lf 778319)) (node (lf 3162371) (lf 9003002007648207601732) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1237127) (lf 3490133) (lf 1237127) (lf 1237127)) (node (lf 24741897609229) (lf 9150593959243499175976) (lf 24741897609229) (lf 24741897609229)) (node (lf 113813078204559) (lf 882810541465698342) (lf 113813078204559) (lf 113813078204559)) (node (lf 1117024664420122824) (lf 765702103854563364) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 12013756563) (lf 119857706909712) (lf 12013756563) (lf 12013756563)) (node (lf 33538661834773) (lf 14227767348) (lf 33538661834773) (lf 33538661834773)) (node (lf 64327672045651) (lf 1099000917242314812) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905641320661) (lf 7231925411090868355114) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 86322065875085) (lf 900812289282998288) (lf 86322065875085) (lf 86322065875085)) (node (lf 9224227824150620029082) (lf 131955623329876) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138003542139091) (lf 6567788564747913576460) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067245789) (lf 936849884811231288) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 95119098552453) (lf 123155772080156) (lf 95119098552453) (lf 95119098552453)) (node (lf 8486466157489704943750) (lf 1004413776973873164) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9445746397716005126304) (lf 7674584206371291693076) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3522845) (lf 9003002010946742485066) (lf 3522845) (lf 3522845)))) (node (node (node (lf 5033271307) (lf 3408225) (lf 5033271307) (lf 5033271307)) (node (lf 103915460010125) (lf 131952938975276) (lf 103915460010125) (lf 103915460010125)) (node (lf 62127843434513) (lf 105014769680426) (lf 62127843434513) (lf 62127843434513)) (node (lf 8389533805) (lf 9002839860469435924516) (lf 8389533805) (lf 8389533805))) (node (node (lf 117108525670547) (lf 13087604776) (lf 117108525670547) (lf 117108525670547)) (node (lf 93091568025196665124454420) (lf 981901273039798324) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 102762089264516544363790356) (lf 909835989198389318) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16712130803) (lf 7674674294856513683506) (lf 16712130803) (lf 16712130803))) (node (node (lf 8117288054694580748428) (lf 426000) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 139100906021021) (lf 138554572243056) (lf 139100906021021) (lf 139100906021021)) (node (lf 8389369947) (lf 7453313345080875483148) (lf 8389369947) (lf 8389369947)) (node (lf 1007735) (lf 909830484728037436) (lf 1007735) (lf 1007735))) (node (node (lf 100616656707719) (lf 7600833269868454576168) (lf 100616656707719) (lf 100616656707719)) (node (lf 14027399365) (lf 860288693830090772) (lf 14027399365) (lf 14027399365)) (node (lf 1892515) (lf 801722103438393364) (lf 1892515) (lf 1892515)) (node (lf 3359023) (lf 134148204101720) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 1335431) (lf 1335431)) (node (lf 12416524453) (lf 102265856147496) (lf 12416524453) (lf 12416524453)) (node (lf 7315628107) (lf 1004393987374891044) (lf 7315628107) (lf 7315628107)) (node (lf 1892455) (lf 9002902902068126203924) (lf 1892455) (lf 1892455))) (node (node (lf 94567463469188) (lf 3277173) (lf 94567463469188) (lf 94567463469188)) (node (lf 7583686701) (lf 11677368366) (lf 7583686701) (lf 7583686701)) (node (lf 131956429430984) (lf 105015306715186) (lf 131956429430984) (lf 131956429430984)) (node (lf 16175194321) (lf 7674755351953225105444) (lf 16175194321) (lf 16175194321))) (node (node (lf 12416458901) (lf 13423108168) (lf 12416458901) (lf 12416458901)) (node (lf 66524279136297) (lf 8265105215404137693238) (lf 66524279136297) (lf 66524279136297)) (node (lf 103367511432038939215052822) (lf 115461539430482) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130745) (lf 936846584934170674) (lf 16712130745) (lf 16712130745))) (node (node (lf 1269903) (lf 963880277192015888) (lf 1269903) (lf 1269903)) (node (lf 1663171) (lf 8855446074954330406990) (lf 1663171) (lf 1663171)) (node (lf 123709890928797) (lf 7674737324360576057356) (lf 123709890928797) (lf 123709890928797)) (node (lf 8658067569) (lf 936856480538820676) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1220741) (lf 3457357) (lf 1220741) (lf 1220741)) (node (lf 129205167055019) (lf 9150485872852442087464) (lf 129205167055019) (lf 129205167055019)) (node (lf 44535523139655) (lf 1004418176631062564) (lf 44535523139655) (lf 44535523139655)) (node (lf 16711999657) (lf 1098959680724205588) (lf 16711999657) (lf 16711999657))) (node (node (lf 5436088337) (lf 3539325) (lf 5436088337) (lf 5436088337)) (node (lf 133602945163411) (lf 9150512897748741242926) (lf 133602945163411) (lf 133602945163411)) (node (lf 133605092909203) (lf 1099000916973879352) (lf 133605092909203) (lf 133605092909203)) (node (lf 9224480056519836713138) (lf 7231925408891845099558) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14698111115) (lf 927851485340483656) (lf 14698111115) (lf 14698111115)) (node (lf 94905178124558541550600218) (lf 136352864600136) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66526963769429) (lf 9002677717688710758412) (lf 66526963769429) (lf 66526963769429)) (node (lf 16846250171) (lf 7748515317645549535288) (lf 16846250171) (lf 16846250171))) (node (node (lf 352291) (lf 7379454319987958022172) (lf 352291) (lf 352291)) (node (lf 56630687948871) (lf 860268902083624972) (lf 56630687948871) (lf 56630687948871)) (node (lf 1827023) (lf 8117513225325939146764) (lf 1827023) (lf 1827023)) (node (lf 3293443) (lf 1098987168514900038) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355835527) (lf 3473751) (lf 13355835527) (lf 13355835527)) (node (lf 4094009381) (lf 11543150636) (lf 4094009381) (lf 4094009381)) (node (lf 8781650092566125265038) (lf 945860936248999974) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1117024664419893416) (lf 7305712384087305895972) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 1220629) (lf 138549404860432) (lf 1220629) (lf 1220629)) (node (lf 64324987412501) (lf 16107044916) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327135158293) (lf 936856487451033668) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905641205973) (lf 828755797172748330) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 121506572230797) (lf 1080956277062172688) (lf 121506572230797) (lf 121506572230797)) (node (lf 33539064504365) (lf 123159664394326) (lf 33539064504365) (lf 33539064504365)) (node (lf 120410684874907) (lf 747674511205515276) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304224719037) (lf 101162318233656) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8412490009117514285188) (lf 7822320292945868685340) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 48933703852103) (lf 990896930777956364) (lf 48933703852103) (lf 48933703852103)) (node (lf 876647) (lf 6789149498030877360148) (lf 876647) (lf 876647)) (node (lf 3178789) (lf 114356457766992) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11476770955) (lf 3514795) (lf 11476770955) (lf 11476770955)) (node (lf 103365704237196) (lf 7822320301741961707564) (lf 103365704237196) (lf 103365704237196)) (node (lf 7584096337) (lf 860288695843356722) (lf 7584096337) (lf 7584096337)) (node (lf 1957999) (lf 846766895805202468) (lf 1957999) (lf 1957999))) (node (node (lf 954848892909928580) (lf 900827139401121836) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 93696104730989123407855638) (lf 1008923970718318644) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510330785941) (lf 990900782491205702) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577880279) (lf 8117414167024857743410) (lf 16577880279) (lf 16577880279))) (node (node (lf 8117414157133615890572) (lf 123151745187856) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 138551150198940) (lf 8043735289215570313288) (lf 138551150198940) (lf 138551150198940)) (node (lf 68725987057749) (lf 828739304498331660) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105591) (lf 9002947960054632546364) (lf 2105591) (lf 2105591))) (node (node (lf 8486322024707362447522) (lf 6715398561528040243240) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 6107553867) (lf 882810540257738772) (lf 6107553867) (lf 6107553867)) (node (lf 1990851) (lf 7231952420594004721684) (lf 1990851) (lf 1990851)) (lf 3326259))))) (node (node (node (node (node (lf 286725) (lf 3408183) (lf 286725) (lf 286725)) (node (lf 2751782949) (lf 837761893560385576) (lf 2751782949) (lf 2751782949)) (node (lf 981897982089117834) (lf 936853735786283028) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7315693637) (lf 7231970434992514236436) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624369291) (lf 3342691) (lf 13624369291) (lf 13624369291)) (node (lf 91277957943849737030778894) (lf 8265069181109560524844) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62127843385361) (lf 1004410480989077554) (lf 62127843385361) (lf 62127843385361)) (node (lf 16175194319) (lf 7453367401470543560740) (lf 16175194319) (lf 16175194319))) (node (node (lf 1499287) (lf 11678277678) (lf 1499287) (lf 1499287)) (node (lf 135802102669479) (lf 102266795671606) (lf 135802102669479) (lf 135802102669479)) (node (lf 134705007206549) (lf 990902981514461258) (lf 134705007206549) (lf 134705007206549)) (node (lf 9150697582724241866934) (lf 7748515314347014651954) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 221199) (lf 13422362640) (lf 221199) (lf 221199)) (node (lf 516151) (lf 9298122893429356281928) (lf 516151) (lf 516151)) (node (lf 8389369941) (lf 846753701665669132) (lf 8389369941) (lf 8389369941)) (node (lf 2056431) (lf 7674737355146901635140) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1335443) (lf 3342661) (lf 1335443) (lf 1335443)) (node (lf 32438747488267) (lf 116559507521576) (lf 32438747488267) (lf 32438747488267)) (node (lf 5436383245) (lf 1004403882979688484) (lf 5436383245) (lf 5436383245)) (node (lf 1892551) (lf 7748569341049868779540) (lf 1892551) (lf 1892551))) (node (node (lf 3154255887) (lf 3424633) (lf 3154255887) (lf 3154255887)) (node (lf 7583670313) (lf 102266258800686) (lf 7583670313) (lf 7583670313)) (node (lf 102158438002440724053245970) (lf 882810542673657912) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7852679219) (lf 936838889694953508) (lf 7852679219) (lf 7852679219))) (node (node (lf 1946378259) (lf 14362632278) (lf 1946378259) (lf 1946378259)) (node (lf 136901614297257) (lf 123157785346106) (lf 136901614297257) (lf 136901614297257)) (node (lf 999917328870719638) (lf 134153237332056) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1153058410315284664) (lf 97863783350322) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1826967) (lf 1080977167783411728) (lf 1826967) (lf 1826967)) (node (lf 4899512325) (lf 9150593983432754987092) (lf 4899512325) (lf 4899512325)) (node (lf 9298167940976811344028) (lf 7748542315054057996300) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 17249050873) (lf 8117513256112264724548) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13221601413) (lf 3490127) (lf 13221601413) (lf 13221601413)) (node (lf 8633913990596238000266) (lf 7896161319033439420456) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912858300615) (lf 122606553235492) (lf 114912858300615) (lf 114912858300615)) (node (lf 16711983305) (lf 7674593222366639472676) (lf 16711983305) (lf 16711983305))) (node (node (lf 5570453523) (lf 3473791) (lf 5570453523) (lf 5570453523)) (node (lf 1089973376418857106) (lf 1008906378532012084) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8929206034056095482002) (lf 909832140706365500) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528305913909) (lf 7674728331454972461094) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 51131384569877) (lf 1008923977362178134) (lf 51131384569877) (lf 51131384569877)) (node (lf 138001394393259) (lf 123159127523406) (lf 138001394393259) (lf 138001394393259)) (node (lf 1794139) (lf 7231862344203410636812) (lf 1794139) (lf 1794139)) (node (lf 68727329366077) (lf 891813888537444408) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1466531) (lf 100066027552796) (lf 1466531) (lf 1466531)) (node (lf 118211393167559) (lf 860285394758287372) (lf 118211393167559) (lf 118211393167559)) (node (lf 106390194929471084095471648) (lf 990868891083964428) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3293461) (lf 936859780415881290) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1646727) (lf 3359067) (lf 1646727) (lf 1646727)) (node (lf 7315234829) (lf 102266124582956) (lf 7315234829) (lf 7315234829)) (node (lf 7583965263) (lf 1099000915765919782) (lf 7583965263) (lf 7583965263)) (node (lf 7181262891) (lf 6936804524210208047140) (lf 7181262891) (lf 7181262891))) (node (node (lf 10182981046450943836164) (lf 927848736091652124) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 64325255864357) (lf 963880277192015924) (lf 64325255864357) (lf 64325255864357)) (node (lf 48933972254741) (lf 122608700555332) (lf 48933972254741) (lf 48933972254741)) (node (lf 1117027414004498644) (lf 882798991359115306) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 121506840682637) (lf 927836086473162768) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723570810925) (lf 131956025983066) (lf 68723570810925) (lf 68723570810925)) (node (lf 1810525) (lf 765688909715030028) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345000124) (lf 7674728343549600366652) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 30239724199943) (lf 8265105201110486532124) (lf 30239724199943) (lf 30239724199943)) (node (lf 114912455614661) (lf 860277698713649172) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925349) (lf 6789203541226405904404) (lf 1925349) (lf 1925349)) (node (lf 3326245) (lf 990907372917162066) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1106053) (lf 3277113) (lf 1106053) (lf 1106053)) (node (lf 101716168335525) (lf 954855485616848936) (lf 101716168335525) (lf 101716168335525)) (node (lf 5436432453) (lf 105013293285396) (lf 5436432453) (lf 5436432453)) (node (lf 6778560549) (lf 7453367392674450538516) (lf 6778560549) (lf 6778560549))) (node (node (lf 24740957921293) (lf 3342701) (lf 24740957921293) (lf 24740957921293)) (node (lf 855780147877691534) (lf 9150539918246993887276) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 132506252353743) (lf 936853737799548978) (lf 132506252353743) (lf 132506252353743)) (node (lf 16040911055) (lf 8117450188125295378468) (lf 16040911055) (lf 16040911055))) (node (node (lf 12282159239) (lf 138546787147828) (lf 12282159239) (lf 12282159239)) (node (lf 9076653869361651925158) (lf 116560447045686) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098999269653364884) (lf 1098989372571549770) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 13872528070710259515448) (lf 9002893911361545863218) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 86441664369572614215221262) (lf 14630469648) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1564847) (lf 9150593976835685220424) (lf 1564847) (lf 1564847)) (node (lf 123709890978005) (lf 7674728317161321299980) (lf 123709890978005) (lf 123709890978005)) (node (lf 2023647) (lf 7674755369545411149892) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1409392645) (lf 3293511) (lf 1409392645) (lf 1409392645)) (node (lf 102816082665643) (lf 131952670539816) (lf 102816082665643) (lf 102816082665643)) (node (lf 7315628101) (lf 1004410480049553444) (lf 7315628101) (lf 7315628101)) (node (lf 16577781959) (lf 9002947938064399990804) (lf 16577781959) (lf 16577781959))) (node (node (lf 13892706443) (lf 3187075) (lf 13892706443) (lf 13892706443)) (node (lf 32439284441139) (lf 117659421818926) (lf 32439284441139) (lf 32439284441139)) (node (lf 133605092925651) (lf 1004417078461595704) (lf 133605092925651) (lf 133605092925651)) (node (lf 16443662547) (lf 990882084149723172) (lf 16443662547) (lf 16443662547))) (node (node (lf 10537361555) (lf 15033983072) (lf 10537361555) (lf 10537361555)) (node (lf 1531963) (lf 8855419042361449857082) (lf 1531963) (lf 1531963)) (node (lf 53332287348821) (lf 1098999268176199772) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980599027) (lf 1098976173398786098) (lf 16980599027) (lf 16980599027))) (node (node (lf 6509830173) (lf 1008923970718318608) (lf 6509830173) (lf 6509830173)) (node (lf 1026930679425286276) (lf 8855446079352376918102) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 794719) (lf 9002920912068589207564) (lf 794719) (lf 794719)) (node (lf 17249018081) (lf 107759388000324) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1105927) (lf 3293523) (lf 1105927) (lf 1105927)) (node (lf 4094009387) (lf 8265105207707556298792) (lf 4094009387) (lf 4094009387)) (node (lf 114912858267791) (lf 860285396503117862) (lf 114912858267791) (lf 114912858267791)) (node (lf 16712081577) (lf 7305676355290286866468) (lf 16712081577) (lf 16712081577))) (node (node (lf 14161191059) (lf 1597456) (lf 14161191059) (lf 14161191059)) (node (lf 31339638579221) (lf 1135009369000722484) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327403610195) (lf 990896933999181884) (lf 64327403610195) (lf 64327403610195)) (node (lf 112434676543674628493180980) (lf 936839987864404006) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 85837127663781805736280076) (lf 10469212176) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 138001260044443) (lf 117661971955796) (lf 138001260044443) (lf 138001260044443)) (node (lf 104576584825608357357961242) (lf 738667310608580620) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658288700) (lf 909828287046959160) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 88255274378863047984037892) (lf 116558702215196) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7896134315035445444742) (lf 882810539720867852) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1153045214564942032) (lf 6936714443421567451156) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3440925) (lf 111057922883658) (lf 3440925) (lf 3440925)))) (node (node (node (lf 109962438164612) (lf 3539291) (lf 109962438164612) (lf 109962438164612)) (node (lf 103915460059301) (lf 117659287601196) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535523123217) (lf 1004410480452206634) (lf 44535523123217) (lf 44535523123217)) (node (lf 16846250155) (lf 7674674287159932289060) (lf 16846250155) (lf 16846250155))) (node (node (lf 10182981059645553156100) (lf 1116982328255512604) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 64325524299797) (lf 1008919572671742004) (lf 64325524299797) (lf 64325524299797)) (node (lf 64327672045589) (lf 122608700719172) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121147479) (lf 93465736839210) (lf 8121147479) (lf 8121147479))) (node (node (lf 121508719730837) (lf 1135001672419213328) (lf 121508719730837) (lf 121508719730837)) (node (lf 95509714816837451367415836) (lf 136354475212896) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 53332555816989) (lf 801717706734059532) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056891) (lf 882808888305942588) (lf 1056891) (lf 1056891))) (node (node (lf 100617059377319) (lf 9298167905236374257692) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027399367) (lf 860280997248581652) (lf 14027399367) (lf 14027399367)) (node (lf 1925351) (lf 7453286327881157722132) (lf 1925351) (lf 1925351)) (node (lf 3195179) (lf 1098993765584830546) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1597573) (lf 3506491) (lf 1597573) (lf 1597573)) (node (lf 12416524455) (lf 1080956277062271016) (lf 12416524455) (lf 12416524455)) (node (lf 6241738821) (lf 1098983322371915796) (lf 6241738821) (lf 6241738821)) (node (lf 16443547845) (lf 8117450179329202356244) (lf 16443547845) (lf 16443547845))) (node (node (lf 95118293049477) (lf 3482023) (lf 95118293049477) (lf 95118293049477)) (node (lf 8781505959233624260750) (lf 9150593961442522431532) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131955422773448) (lf 105015306551346) (lf 131955422773448) (lf 131955422773448)) (node (lf 1974385) (lf 891802892078989348) (lf 1974385) (lf 1974385))) (node (node (lf 12416376981) (lf 12483584058) (lf 12416376981) (lf 12416376981)) (node (lf 1515577) (lf 131953610063926) (lf 1515577) (lf 1515577)) (node (lf 48934106587207) (lf 1004423677142073424) (lf 48934106587207) (lf 48934106587207)) (node (lf 13872528070710125068344) (lf 7748542335944778924082) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 1564833) (lf 16912449552) (lf 1564833) (lf 1564833)) (node (lf 680003) (lf 9150539936938691559502) (lf 680003) (lf 680003)) (node (lf 121510733455517) (lf 882782500026875916) (lf 121510733455517) (lf 121510733455517)) (node (lf 9445859000902036996286) (lf 909834884116725828) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4630683653) (lf 3457353) (lf 4630683653) (lf 4630683653)) (node (lf 129205167038635) (lf 7822320299542938452008) (lf 129205167038635) (lf 129205167038635)) (node (lf 12249052440094292082700) (lf 936853736860024868) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 16175128777) (lf 9002956945263654748180) (lf 16175128777) (lf 16175128777))) (node (node (lf 927837190347636870) (lf 3416479) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 92487031319405306755432466) (lf 136351119769646) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 133604958691475) (lf 105015709368376) (lf 133604958691475) (lf 133604958691475)) (node (lf 16846315731) (lf 9003001990056021557284) (lf 16846315731) (lf 16846315731))) (node (node (lf 12550627475) (lf 16644595832) (lf 12550627475) (lf 12550627475)) (node (lf 94902964506261946789871642) (lf 119860189937736) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 66526963769431) (lf 7674512144379207122956) (lf 66526963769431) (lf 66526963769431)) (node (lf 16846315739) (lf 7305793459875714990136) (lf 16846315739) (lf 16846315739))) (node (node (lf 1843361) (lf 1117024657037197328) (lf 1843361) (lf 1843361)) (node (lf 47834058006599) (lf 9298167939321234718810) (lf 47834058006599) (lf 47834058006599)) (node (lf 1843423) (lf 936825695555420172) (lf 1843423) (lf 1843423)) (node (lf 3187075) (lf 1098986069003436100) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1368199) (lf 3359063) (lf 1368199) (lf 1368199)) (node (lf 59926403964965) (lf 783720896652492844) (lf 59926403964965) (lf 59926403964965)) (node (lf 8781650092566125297862) (lf 1004410480183771174) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1117024664420122792) (lf 6789203550022498926628) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 14161240211) (lf 123156241842192) (lf 14161240211) (lf 14161240211)) (node (lf 64325524299827) (lf 14362001460) (lf 64325524299827) (lf 64325524299827)) (node (lf 51132995624981) (lf 1004411581708681284) (lf 51132995624981) (lf 51132995624981)) (node (lf 139104664576213) (lf 9002812842170206535722) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 103914386186389) (lf 927833887449874448) (lf 103914386186389) (lf 103914386186389)) (node (lf 9224227824150619963546) (lf 136353669906516) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 121510733439131) (lf 7231871351402665394188) (lf 121510733439131) (lf 121510733439131)) (node (lf 139105067245757) (lf 9002947957855609290808) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 125905692598437) (lf 131951865233436) (lf 125905692598437) (lf 125905692598437)) (node (lf 1646665) (lf 1004417075508805644) (lf 1646665) (lf 1646665)) (node (lf 1153045214564843680) (lf 7748371182666264117268) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3359007) (lf 1098989367538319434) (lf 3359007) (lf 3359007)))) (node (node (node (lf 5033517067) (lf 3440993) (lf 5033517067) (lf 5033517067)) (node (lf 846771849111306380) (lf 136350985551916) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6510223433) (lf 105014769844266) (lf 6510223433) (lf 6510223433)) (node (lf 68727060930605) (lf 7231970443788607258660) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10537312389) (lf 11544059948) (lf 10537312389) (lf 10537312389)) (node (lf 1499191) (lf 1008922871206674484) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400518164) (lf 936857586962661446) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16712130791) (lf 828760193877082162) (lf 16712130791) (lf 16712130791))) (node (node (lf 8117414157133615939732) (lf 109955995041808) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 139100905906333) (lf 138555109113976) (lf 139100905906333) (lf 139100905906333)) (node (lf 6241869853) (lf 7674674273965792755724) (lf 6241869853) (lf 6241869853)) (node (lf 1007727) (lf 8117477222917199183932) (lf 1007727) (lf 1007727))) (node (node (lf 100617059360903) (lf 7895981175048344272936) (lf 100617059360903) (lf 100617059360903)) (node (lf 1646789) (lf 1004403881905946644) (lf 1646789) (lf 1646789)) (node (lf 1990891) (lf 801722104780570644) (lf 1990891) (lf 1990891)) (node (lf 3408175) (lf 1098999263142969436) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1597575) (lf 3547567) (lf 1597575) (lf 1597575)) (node (lf 1384613) (lf 7379535391378320605224) (lf 1384613) (lf 1384613)) (node (lf 6241738765) (lf 860280998322323492) (lf 6241738765) (lf 6241738765)) (node (lf 7986798631) (lf 7674755343157132083220) (lf 7986798631) (lf 7986798631))) (node (node (lf 94568470126730) (lf 3309941) (lf 94568470126730) (lf 94568470126730)) (node (lf 3154452497) (lf 954858784151732270) (lf 3154452497) (lf 3154452497)) (node (lf 1728595) (lf 1098983324385181746) (lf 1728595) (lf 1728595)) (node (lf 17248952529) (lf 8117477209723059650596) (lf 17248952529) (lf 17248952529))) (node (node (lf 1515669) (lf 13423370312) (lf 1515669) (lf 1515669)) (node (lf 66524279119913) (lf 109963645616186) (lf 66524279119913) (lf 66524279119913)) (node (lf 135804116164807) (lf 1098993770618060882) (lf 135804116164807) (lf 135804116164807)) (node (lf 17249018101) (lf 8117504239017405317170) (lf 17249018101) (lf 17249018101))) (node (node (lf 1564827) (lf 1008916274136809488) (lf 1564827) (lf 1564827)) (node (lf 1728707) (lf 9150593980134220103758) (lf 1728707) (lf 1728707)) (node (lf 139103322218653) (lf 891789697939456012) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067553) (lf 8117504248913009967172) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1351813) (lf 3359055) (lf 1351813) (lf 1351813)) (node (lf 129205167022219) (lf 9298059825442386935848) (lf 129205167022219) (lf 129205167022219)) (node (lf 61028197556295) (lf 105014367027236) (lf 61028197556295) (lf 61028197556295)) (node (lf 15503794345) (lf 990873289130475540) (lf 15503794345) (lf 15503794345))) (node (node (lf 10035389081661512728588) (lf 3359103) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 133603213598867) (lf 837769590141796404) (lf 133603213598867) (lf 133603213598867)) (node (lf 8929206034056162730178) (lf 882810542942093372) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2007157) (lf 801732000385220646) (lf 2007157) (lf 2007157))) (node (node (lf 14698373275) (lf 981894680869027912) (lf 14698373275) (lf 14698373275)) (node (lf 103916399648939) (lf 138551887888456) (lf 103916399648939) (lf 103916399648939)) (node (lf 66526426865737) (lf 6125057699778824273932) (lf 66526426865737) (lf 66526426865737)) (node (lf 16846119099) (lf 882806687940509752) (lf 16846119099) (lf 16846119099))) (node (node (lf 417827) (lf 94568469331996) (lf 417827) (lf 417827)) (node (lf 47834057990151) (lf 860277698176778252) (lf 47834057990151) (lf 47834057990151)) (node (lf 1843297) (lf 9002956940865608237068) (lf 1843297) (lf 1843297)) (node (lf 3457297) (lf 1098987168515063878) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208417415) (lf 3490135) (lf 11208417415) (lf 11208417415)) (node (lf 3020201997) (lf 954857684640104492) (lf 3020201997) (lf 3020201997)) (node (lf 8781650092016033906830) (lf 105014501244966) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1117024664285675688) (lf 7674647265562168016932) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 29139004465171) (lf 837759151358033948) (lf 29139004465171) (lf 29139004465171)) (node (lf 33538930286629) (lf 16643981364) (lf 33538930286629) (lf 33538930286629)) (node (lf 51133264076869) (lf 1004417079266902084) (lf 51133264076869) (lf 51133264076869)) (node (lf 139104664461525) (lf 846770195682263082) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 121508719730843) (lf 1116985074618007568) (lf 121508719730843) (lf 121508719730843)) (node (lf 33539064504349) (lf 131955757547606) (lf 33539064504349) (lf 33539064504349)) (node (lf 8191345281055680184474) (lf 7231889365801174908940) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224522429) (lf 1098979471933505592) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1026913085091496068) (lf 7896107269240841109532) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 48933703852101) (lf 1004423672578670604) (lf 48933703852101) (lf 48933703852101)) (node (lf 942183) (lf 7231871355800711905300) (lf 942183) (lf 942183)) (node (lf 3195173) (lf 1098992666073038928) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13624254603) (lf 3539297) (lf 13624254603) (lf 13624254603)) (node (lf 846771849111306380) (lf 7896107278036934131756) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6510223377) (lf 1004403883919212594) (lf 6510223377) (lf 6510223377)) (node (lf 7584211023) (lf 8117414159328276348964) (lf 7584211023) (lf 7584211023))) (node (node (lf 1237015) (lf 954857689941966892) (lf 1237015) (lf 1237015)) (node (lf 93696104730988573316399126) (lf 1080981565829988404) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 117112149942421) (lf 108864469827654) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880247) (lf 9002857882564526833714) (lf 16577880247) (lf 16577880247))) (node (node (lf 270363) (lf 131948911951888) (lf 270363) (lf 270363)) (node (lf 1135011022429847708) (lf 8265096218100487585864) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 53332555767837) (lf 9002839847275296391180) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105583) (lf 1098981670956761148) (lf 2105583) (lf 2105583))) (node (node (lf 8486285992611741450374) (lf 6862972514117985091624) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 50033081278475) (lf 1004410478975811604) (lf 50033081278475) (lf 50033081278475)) (node (lf 1990819) (lf 7674674278363839266836) (lf 1990819) (lf 1990819)) (lf 3375413))))) (node (node (node (node (node (lf 90119) (lf 3424567) (lf 90119) (lf 90119)) (node (lf 31338833174565) (lf 11274715176) (lf 31338833174565) (lf 31338833174565)) (node (lf 1053955576127045770) (lf 1004417076045676564) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7315693605) (lf 7674692292762348781588) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624500363) (lf 3178861) (lf 13624500363) (lf 13624500363)) (node (lf 96218744414351) (lf 8855364991469339918380) (lf 96218744414351) (lf 96218744414351)) (node (lf 62128917192721) (lf 891817741525762098) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194287) (lf 7674728330355460833316) (lf 16175194287) (lf 16175194287))) (node (node (lf 1761431) (lf 13087653934) (lf 1761431) (lf 1761431)) (node (lf 135801968418983) (lf 7822257256844736544822) (lf 135801968418983) (lf 135801968418983)) (node (lf 134704470204565) (lf 1004423676739420234) (lf 134704470204565) (lf 134704470204565)) (node (lf 2039929) (lf 882803389405626418) (lf 2039929) (lf 2039929))) (node (node (lf 778267) (lf 13825064976) (lf 778267) (lf 778267)) (node (lf 516143) (lf 8265123239698251857992) (lf 516143) (lf 516143)) (node (lf 6241820701) (lf 846753703007846412) (lf 6241820701) (lf 6241820701)) (node (lf 2056415) (lf 8117459212916736180292) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1597587) (lf 3162439) (lf 1597587) (lf 1597587)) (node (lf 58827831894059) (lf 117659019165736) (lf 58827831894059) (lf 58827831894059)) (node (lf 7315628113) (lf 860290893927120932) (lf 7315628113) (lf 7315628113)) (node (lf 1892519) (lf 936830092259754004) (lf 1892519) (lf 1892519))) (node (node (lf 5301739535) (lf 3449251) (lf 5301739535) (lf 5301739535)) (node (lf 7583670289) (lf 109962840309806) (lf 7583670289) (lf 7583670289)) (node (lf 102158438020455122562727954) (lf 1004410481391730744) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7718199347) (lf 9002947946860493013028) (lf 7718199347) (lf 7718199347))) (node (node (lf 3959660571) (lf 14362894422) (lf 3959660571) (lf 3959660571)) (node (lf 16711622839) (lf 131953878499386) (lf 16711622839) (lf 16711622839)) (node (lf 1108007568553951382) (lf 134155384815704) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389615707) (lf 1098976173398622258) (lf 8389615707) (lf 8389615707))) (node (node (lf 1564815) (lf 1117005965339246608) (lf 1564815) (lf 1564815)) (node (lf 97926681115941660810297348) (lf 8265123247394833252438) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1135030266232520860) (lf 909804096448970764) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17249050865) (lf 945863681135755332) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 11074183301) (lf 3539279) (lf 11074183301) (lf 11074183301)) (node (lf 8633913991695749628042) (lf 8043735271623384268840) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 131405666967755) (lf 1098983323445657636) (lf 131405666967755) (lf 131405666967755)) (node (lf 16711983273) (lf 747687705345048612) (lf 16711983273) (lf 16711983273))) (node (node (lf 10134659219) (lf 3539327) (lf 10134659219) (lf 10134659219)) (node (lf 8929061901273685835922) (lf 1135007169977434164) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1744981) (lf 1004418178241675324) (lf 1744981) (lf 1744981)) (node (lf 68727329169461) (lf 882796792335859750) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 85835946946058649289785356) (lf 1008926176385433690) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 102816351084699) (lf 131955220676686) (lf 102816351084699) (lf 102816351084699)) (node (lf 51133398278219) (lf 7305649320498383061004) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329235005) (lf 7674755362948341383224) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1351717) (lf 102265050841116) (lf 1351717) (lf 1351717)) (node (lf 113812943986823) (lf 860288693293219852) (lf 113812943986823) (lf 113812943986823)) (node (lf 106390194929471083827036192) (lf 1098955282677858316) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3326229) (lf 9002947967751213940810) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1384581) (lf 3391835) (lf 1384581) (lf 1384581)) (node (lf 59927477723173) (lf 109962706092076) (lf 59927477723173) (lf 59927477723173)) (node (lf 5436465169) (lf 860285396771553322) (lf 5436465169) (lf 5436465169)) (node (lf 16040943819) (lf 7231952429390097743908) (lf 16040943819) (lf 16040943819))) (node (node (lf 10182981059645553156114) (lf 963877533110681628) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 64325255864341) (lf 1008916274136809524) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327403610133) (lf 990899682979577924) (lf 64327403610133) (lf 64327403610133)) (node (lf 1135041812513980628) (lf 882798992701292586) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 121508719763613) (lf 963864884028997648) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723570810909) (lf 136354072559706) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332555817045) (lf 6789203536828359393292) (lf 53332555817045) (lf 53332555817045)) (node (lf 1153060609606779068) (lf 7748515319844572790844) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 56628540203047) (lf 8265123215508996046876) (lf 56628540203047) (lf 56628540203047)) (node (lf 13490512069) (lf 1004392886789505044) (lf 13490512069) (lf 13490512069)) (node (lf 1990885) (lf 6936777493816350752788) (lf 1990885) (lf 1990885)) (node (lf 3162407) (lf 115455969394770) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 1138821) (lf 1138821)) (node (lf 11342766245) (lf 963862685005807656) (lf 11342766245) (lf 11342766245)) (node (lf 6241787979) (lf 122605479329812) (lf 6241787979) (lf 6241787979)) (node (lf 2007269) (lf 7674728321559367811092) (lf 2007269) (lf 2007269))) (node (node (lf 1946296333) (lf 3285391) (lf 1946296333) (lf 1946296333)) (node (lf 1071961176664260774) (lf 8265105209906579554348) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 132506252353737) (lf 1004417078058942514) (lf 132506252353737) (lf 132506252353737)) (node (lf 16040911023) (lf 882795694166409252) (lf 16040911023) (lf 16040911023))) (node (node (lf 14429642887) (lf 12215148598) (lf 14429642887) (lf 14429642887)) (node (lf 9076653869361651925142) (lf 117659958689846) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098995421161226388) (lf 1004418179583852624) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 113643749955258445950812216) (lf 7674737345251296985138) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1319067) (lf 15033171984) (lf 1319067) (lf 1319067)) (node (lf 565315) (lf 9298167929425630068808) (lf 565315) (lf 565315)) (node (lf 139103322218715) (lf 7748515293456293724172) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023615) (lf 7748542345840383574084) (lf 2023615) (lf 2023615)))) (node (node (node (lf 2483134469) (lf 3342663) (lf 2483134469) (lf 2483134469)) (node (lf 96218878664843) (lf 136350717116456) (lf 96218878664843) (lf 96218878664843)) (node (lf 6241689613) (lf 891817740586237988) (lf 6241689613) (lf 6241689613)) (node (lf 16577781927) (lf 945837291514511380) (lf 16577781927) (lf 16577781927))) (node (node (lf 11745222791) (lf 3219847) (lf 11745222791) (lf 11745222791)) (node (lf 63225878470707) (lf 119858445107246) (lf 63225878470707) (lf 63225878470707)) (node (lf 118211795902611) (lf 945860937456959544) (lf 118211795902611) (lf 118211795902611)) (node (lf 16443662515) (lf 90167201955876) (lf 16443662515) (lf 16443662515))) (node (node (lf 10537361547) (lf 16107462768) (lf 10537361547) (lf 10537361547)) (node (lf 33539064487979) (lf 113263120072776) (lf 33539064487979) (lf 33539064487979)) (node (lf 48934106603593) (lf 134153237332076) (lf 48934106603593) (lf 48934106603593)) (node (lf 16980599019) (lf 7674692312553558081592) (lf 16980599019) (lf 16980599019))) (node (node (lf 6509830161) (lf 1080981565829988368) (lf 6509830161) (lf 6509830161)) (node (lf 8412670170696942895236) (lf 9150593984532266614870) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 778331) (lf 7748569336651822268428) (lf 778331) (lf 778331)) (node (lf 17248952545) (lf 1098986069003272260) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4765048839) (lf 3342675) (lf 4765048839) (lf 4765048839)) (node (lf 3020251149) (lf 9150548923247225389096) (lf 3020251149) (lf 3020251149)) (node (lf 131405666967695) (lf 860288695038050342) (lf 131405666967695) (lf 131405666967695)) (node (lf 16174882985) (lf 7674611236765148987428) (lf 16174882985) (lf 16174882985))) (node (node (lf 12013723795) (lf 109962102112272) (lf 12013723795) (lf 12013723795)) (node (lf 64325255864371) (lf 13422362676) (lf 64325255864371) (lf 64325255864371)) (node (lf 48933972369429) (lf 105015977803836) (lf 48933972369429) (lf 48933972369429)) (node (lf 112434676557187076642734132) (lf 936839989206581286) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 85837127663780156267462668) (lf 92362466721808) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 7010609527555859234970) (lf 119860995244116) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 104576584825608357357895706) (lf 738667311950757900) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672121417788) (lf 9002920936257845018680) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 88255274414891845003001860) (lf 117658213859356) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486430125394151096454) (lf 1004410478438940684) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1013431976714698912) (lf 7231862348601457147924) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3473693) (lf 1098989367538155594) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1138699) (lf 3318163) (lf 1138699) (lf 1138699)) (node (lf 95119232770189) (lf 119858310889516) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192783) (lf 909832139498405930) (lf 62128917192783) (lf 62128917192783)) (node (lf 15772246187) (lf 828752497295687716) (lf 15772246187) (lf 15772246187))) (node (node (lf 10537312403) (lf 1134996726765027356) (lf 10537312403) (lf 10537312403)) (node (lf 64324987297813) (lf 1080977167783411764) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135043605) (lf 1098986074036666436) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147447) (lf 6936804531906789441586) (lf 8121147447) (lf 8121147447))) (node (node (lf 121508719730829) (lf 11677319184) (lf 121508719730829) (lf 121508719730829)) (node (lf 103916399599773) (lf 138553498501216) (lf 103916399599773) (lf 103916399599773)) (node (lf 6241869909) (lf 9002812825677532119052) (lf 6241869909) (lf 6241869909)) (node (lf 1056887) (lf 9002893916859104002108) (lf 1056887) (lf 1056887))) (node (node (lf 96218610196615) (lf 94569274638376) (lf 96218610196615) (lf 96218610196615)) (node (lf 1646791) (lf 860285395295158292) (lf 1646791) (lf 1646791)) (node (lf 1990887) (lf 7674647256766074994708) (lf 1990887) (lf 1990887)) (node (lf 3309867) (lf 120953527566424) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1138823) (lf 3522875) (lf 1138823) (lf 1138823)) (node (lf 1384615) (lf 1134999473396023336) (lf 1384615) (lf 1384615)) (node (lf 7315480645) (lf 1099000914557960212) (lf 7315480645) (lf 7315480645)) (node (lf 16443547813) (lf 882786898073387028) (lf 16443547813) (lf 16443547813))) (node (node (lf 774704907278172292) (lf 3178869) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3154485289) (lf 819750793317351470) (lf 3154485289) (lf 3154485289)) (node (lf 131956429430990) (lf 122607492595762) (lf 131956429430990) (lf 131956429430990)) (node (lf 7584194641) (lf 891802893421166628) (lf 7584194641) (lf 7584194641))) (node (node (lf 1515671) (lf 12482797626) (lf 1515671) (lf 1515671)) (node (lf 31339772813353) (lf 136351656640566) (lf 31339772813353) (lf 31339772813353)) (node (lf 103367511432038939215151174) (lf 122609506025552) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130805) (lf 8117477217419641045042) (lf 16712130805) (lf 16712130805))) (node (node (lf 1826977) (lf 927851479636181008) (lf 1826977) (lf 1826977)) (node (lf 1614019) (lf 8265105228598277226574) (lf 1614019) (lf 1614019)) (node (lf 139103053766813) (lf 9002893890470824935436) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105473) (lf 9002920942854914785348) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4630814725) (lf 3375437) (lf 4630814725) (lf 4630814725)) (node (lf 129204227498123) (lf 7896107275837910876200) (lf 129204227498123) (lf 129204227498123)) (node (lf 12249124504285802479628) (lf 1004417077119418404) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 16175128745) (lf 990873288056700948) (lf 16175128745) (lf 16175128745))) (node (node (lf 5435957263) (lf 3441021) (lf 5435957263) (lf 5435957263)) (node (lf 102816619585683) (lf 138550143057966) (lf 102816619585683) (lf 102816619585683)) (node (lf 133605361377491) (lf 122607895412792) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315699) (lf 1098968476817391652) (lf 16846315699) (lf 16846315699))) (node (node (lf 14698111123) (lf 16912769148) (lf 14698111123) (lf 14698111123)) (node (lf 94905178124558541550665770) (lf 123158724870216) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526426882121) (lf 666609716570521612) (lf 66526426882121) (lf 66526426882121)) (node (lf 16846315707) (lf 7453367412465659838520) (lf 16846315707) (lf 16846315707))) (node (node (lf 303139) (lf 756690502795198492) (lf 303139) (lf 303139)) (node (lf 56630151028807) (lf 9298276025712291807322) (lf 56630151028807) (lf 56630151028807)) (node (lf 1827035) (lf 9002947933666353479692) (lf 1827035) (lf 1827035)) (node (lf 3219847) (lf 936857580050448454) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1630343) (lf 3408215) (lf 1630343) (lf 1630343)) (node (lf 59927477723179) (lf 95669054717996) (lf 59927477723179) (lf 59927477723179)) (node (lf 8191291231262545068174) (lf 891817740720455718) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1080990369708572840) (lf 6936777502612443775012) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 14161436819) (lf 123158389325840) (lf 14161436819) (lf 14161436819)) (node (lf 29140480991253) (lf 14630469684) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135158341) (lf 909834889686761540) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104933028069) (lf 7231952432688632627242) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 121506572230805) (lf 981877083783626768) (lf 121506572230805) (lf 121506572230805)) (node (lf 9224227823600260169882) (lf 138552693194836) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 138003542139083) (lf 7674593209172499939340) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067049149) (lf 945857082723811384) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 774711505958748292) (lf 136349911810076) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 44535120453701) (lf 945860934504169484) (lf 44535120453701) (lf 44535120453701)) (node (lf 843877) (lf 738671708655091732) (lf 843877) (lf 843877)) (node (lf 3490079) (lf 945870278205522000) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9597722763) (lf 3473761) (lf 9597722763) (lf 9597722763)) (node (lf 103365704237220) (lf 138550008840236) (lf 103365704237220) (lf 103365704237220)) (node (lf 7583965257) (lf 1098983323848310826) (lf 7583965257) (lf 7583965257)) (node (lf 8389500973) (lf 7453331372673524531236) (lf 8389500973) (lf 8389500973))) (node (node (lf 14295474325) (lf 13087637548) (lf 14295474325) (lf 14295474325)) (node (lf 31339772796967) (lf 1135023662652096564) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510330785989) (lf 1004417079401119814) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712130775) (lf 9002839868166017318962) (lf 16712130775) (lf 16712130775))) (node (node (lf 8117414157133615939724) (lf 113254932578320) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 103916332482716) (lf 8265069196502723313736) (lf 103916332482716) (lf 103916332482716)) (node (lf 68725718605853) (lf 828739303156154380) (lf 68725718605853) (lf 68725718605853)) (node (lf 115457138689183988937637950) (lf 909830486070214716) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 127005875364007) (lf 9297933724652820332584) (lf 127005875364007) (lf 127005875364007)) (node (lf 1712329) (lf 860290892853379092) (lf 1712329) (lf 1712329)) (node (lf 1925315) (lf 9002812830075578630164) (lf 1925315) (lf 1925315)) (lf 3162419)))) (node (node (node (node (lf 1204363) (lf 3178821) (lf 1204363) (lf 1204363)) (node (lf 1515689) (lf 7822257249148155150376) (lf 1515689) (lf 1515689)) (node (lf 7315480589) (lf 860285396368900132) (lf 7315480589) (lf 7315480589)) (node (lf 6912794663) (lf 8117477200926966628372) (lf 6912794663) (lf 6912794663))) (node (node (lf 774704907278172292) (lf 3252619) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7583686697) (lf 1135002771930906670) (lf 7583686697) (lf 7583686697)) (node (lf 50033618231379) (lf 1099000916571226162) (lf 50033618231379) (lf 50033618231379)) (node (lf 140753663541456) (lf 909817291930681380) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 1515681) (lf 13825761358) (lf 1515681) (lf 1515681)) (node (lf 11511308765289750364200) (lf 113262180548666) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 135804116164759) (lf 1099000918718709842) (lf 135804116164759) (lf 135804116164759)) (node (lf 141303956283577) (lf 9002947954557074407474) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1826971) (lf 1080973869248479248) (lf 1826971) (lf 1826971)) (node (lf 1613893) (lf 9150666037728258162766) (lf 1613893) (lf 1613893)) (node (lf 139103053717661) (lf 891789699281633292) (lf 139103053717661) (lf 139103053717661)) (node (lf 8658034801) (lf 936856481880997956) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1613957) (lf 3408207) (lf 1613957) (lf 1613957)) (node (lf 6862972516324592599178) (lf 7822347321140702724136) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 100948774286038799349235726) (lf 122606553071652) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16712081637) (lf 9003001981259928535060) (lf 16712081637) (lf 16712081637))) (node (node (lf 1204243) (lf 3383707) (lf 1204243) (lf 1204243)) (node (lf 837769598262853778) (lf 12214255668) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8043744303020015894674) (lf 1004410481660166204) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 68727597867093) (lf 9002812839971183280166) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 8043618171440365453450) (lf 1008919577168183374) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 103916399648923) (lf 116562057658446) (lf 103916399648923) (lf 103916399648923)) (node (lf 66526963769417) (lf 6272631652368769122316) (lf 66526963769417) (lf 66526963769417)) (node (lf 9298289549712696230074) (lf 8117450199120411656248) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1351843) (lf 95667980976156) (lf 1351843) (lf 1351843)) (node (lf 98531217785703672605851654) (lf 1004392886252634124) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 106390194929471084095537232) (lf 990868890010189836) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3522833) (lf 7748569370736682729546) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355901063) (lf 3539287) (lf 13355901063) (lf 13355901063)) (node (lf 7315234853) (lf 1080958476085526572) (lf 7315234853) (lf 7315234853)) (node (lf 1712209) (lf 990896932522786854) (lf 1712209) (lf 1712209)) (node (lf 1925227) (lf 801730899531415588) (lf 1925227) (lf 1925227))) (node (node (lf 29139004465157) (lf 13087506460) (lf 29139004465157) (lf 29139004465157)) (node (lf 33538930286613) (lf 16912449588) (lf 33538930286613) (lf 33538930286613)) (node (lf 64327672078421) (lf 945863686705791044) (lf 64327672078421) (lf 64327672078421)) (node (lf 9298276040563618513108) (lf 9002857878166480322602) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 103914654638229) (lf 94561490010128) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723570860085) (lf 136353804124246) (lf 68723570860085) (lf 68723570860085)) (node (lf 9224371956933029675162) (lf 7305676342096147333132) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104664395965) (lf 990893080339775544) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1026915284114751620) (lf 8043681221830785957916) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12101460473106039095364) (lf 105012756578316) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 942187) (lf 747678907909849108) (lf 942187) (lf 942187)) (node (lf 3227941) (lf 990906274479308880) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11476787339) (lf 3162467) (lf 11476787339) (lf 11476787339)) (node (lf 103365704188044) (lf 8265042159511796252716) (lf 103365704188044) (lf 103365704188044)) (node (lf 7583965201) (lf 860290894866645042) (lf 7583965201) (lf 7583965201)) (node (lf 7449731119) (lf 846766897147379748) (lf 7449731119) (lf 7449731119))) (node (node (lf 5838921751) (lf 1008900885470511148) (lf 5838921751) (lf 5838921751)) (node (lf 101717107957927) (lf 1080987063388209204) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704470319253) (lf 1099000917913403462) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577781975) (lf 7305793456577180106802) (lf 16577781975) (lf 16577781975))) (node (node (lf 270359) (lf 138546787024912) (lf 270359) (lf 270359)) (node (lf 1135011022429847708) (lf 9150539933640156676168) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 8389402717) (lf 7231970430594467725324) (lf 8389402717) (lf 8389402717)) (node (lf 2105567) (lf 990895279363031100) (lf 2105567) (lf 2105567))) (node (node (lf 8486322021408760414342) (lf 95668786282536) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 129207314800843) (lf 891817739512496148) (lf 129207314800843) (lf 129207314800843)) (node (lf 8929278100447367282850) (lf 7748461254658811691028) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3424565))))))
set_option maxRecDepth 524288 in
private def p32596 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b4014512b8b5a1e84864870b225321d4452c8a71149449e2d681ad0afa170a892c6270ca936b620b84311b59448e70c8faf099e3ea2890ce3f1f6613647f5511f8ef61e0c3b0511d871e00d407490cf074d130635c84c0a23704bc0498170a2331e9c3b15117836a0482260c0d7098144563d3908721fe17fa889c39b0cde17fa888c5b5036a1ea42e8435387120d4a887c4c3097a042c294510d836a1742885c66300e2178411488850fe3206c3f8510980960ec2883c1b1033205d2882c0cd0985440e02a81fea20316dc2dc84bca1ff18bc3158794856706f415950fd85422ad287dc39d019a130287cc73306a5421e3d39086a1ef0e7426050f5820a0c42879c1c10c4e07ea1aac38906a943c61c4873306a943be0988176a1db19bc0438244a1d7167424d50e98f321b043a64293871a0a4a0efc1bf0c2e077a873c6630cca3e52872c28f21c71a3c34585fe8a8314542a045d5891e1ebc2ea50e1a1c2438c6c984171b89438e87090e3082a3652871c41b21c336ac6d4842d1b15437e0838526a1bb107420c8fb0a1b706ec03a822aa1b306fc13990d0a1af1b8c356850a904721bc41141dd8c32012c0ee50d5818600cc17784db20924142869c86f0f89075e02181d6a1a3010c0ef50cf904a1f1e40d87c6a19b17b42f7873ea03318c480c50cb81c2052a864c53b0b85431e3098e8ea18b1a9427380c101d20acc861c7f70f8143060ed87a50f2942fe38d87230f2942f603a8228a17708bc11884088fef22b43fb50b9837e011c0ee429f853e25ba85bd0b70c16181c7da50b79d1e180c74850b5a16a3e7c3048fe2a16b180c3028fa0a167035c26242fb870a0bea050c613014142c617f90189fb33e6c2168fd8a15f00a480e82bb061d42b67cd84311b6142ae03e8404a15316e480f8029025a06a23f9c8bf0fe5429e43990a5916a1f2a0edc72f0e5a17fa050c1bf03b5027604e800f014107f60e081fca14701f420350198382406284cd0a11f3e42647c650a1a142106420b8db4a1433f142188da2a13f19ac203840300421cd42ff509d8e62165c3b3509b8252153a84cc41f082e363222cc5bb0166116284bc07d0811425639a84b10abd424e2cb83750ed142468488f9f085e36d2848c42d08663632847cecf0862355a846cdb31fbe10c47ce487990f621e2845c72b02560ce2844c3890e76421e3408794a10b16d42cd85d0a10716dc1c4873d0f29420602483ac82f71ae406b82c282f305e40c7817aa0ff0b6c27780c101d50f0630f804f078141861fb806c9e631a1c34f47b98c02184c308860f1cde3d6c79e8f5d006e1ee479881b720af0bac13381d08f731ee4798d07f1e611ee63f087b91136183c7ae86111e7a3d6c3098e6f0c0217a42f2841720c210b47a48f5920ae102483285510d463d5a83fc6111e7a3d6c2188d77085a3d640b790610c223cf47ad84311aee41f601c8098a0f71ccc3ca50798f4e1d8282bc4ef09d2135c7008f591eae033482b50778f6a207a82bc5e90bce131c26b9056a0eb17a42f183ed079d41ce3a184ed0d9941c626380e8a0df06dc017826903a141b60a080ea8f8706c409040e590421ee43e180e4913f05a404b4889913e2222835c4311aed41a60ac8096a0cf058c04b506585d6418e3a286cca0c3105c2188f4900fa35da82fc16b20bb010404c505b882e3d2282cc70302220c3a82bcf570aa2130a82ac0c301d1414e08c81130351414630582ef03a1413e38181110a4d41361ca86a30186129a825c7e1111e1f0a824c7e10f721f0c07450478e2e1c743ca5045808a0eb2821c6850d3d41060c9819105261e2c188503f8d0e0a4a81ec803117e228281dc61303b140e603d8096a06f065c0c885270f2a12b433685fea06b16d42ea40c987360322181c627042a0c0c02e81fea06704540d440c98cde021c20340c78192031c0d450318fee22b444b44598d221162817c38d0d220a4a148c38d05211dae2dd869108b91da63b487790ed5404e0e29012a05716ec22c482da03606a2413c86f10591ed63da8826a05306fc0ee483b912a20ea3f5c3972051001645687ea80030014000866304513b8608381a88cc3198c3308ee090971ee442548298c2240aa3dbc7b7105140b630c90228fd322bc3f4502b872e0fc41d650298c2a141c1d8428d871a0a32813c7e9115e1fb2812c6130c2235123f3c8ad0fcd408e0df81dea04321dc3dec8950f79407e085810f0051407608681090051406e0818101005119de39881330abd10de33b8091086d406603081fe8dd3032c16146e38dd2179c3715017a02e2c5c18b8a2ea02f0c6418e8a189acb097c12e824b1ac9405675782651a99354675b82651aa1404e06586af0585404609781330811403e8078f4d08623cda807c41f08323d02806c4311ec5401e0c9819b02ed07360db81cc9def07042f782b904013bbe77b8eef200e3a041658efca0171e043bc823306a93bde77b82e105920b7473150098f021de40988352a00f0b3c1728e56a00b24c4800c8cd0542241a777ceef1def3bdc16a82eb1ca93bde73982d11ded3bbe7328eef05b23cca5c5d0012006267e5c5847d133d400e23a847908c2268a800c47708f611945bb4fff8f021dfc7fec05900ba06a27fdc04507613fe602080fa9fef132c26e8e309b7f36fc6e0842f1fdd36fe218842d1b7d) (ReplayFast.packedGroup 6 0x468614682930d160912412c7e51049467e2c785d0a33b1cac1fd854ea33702a422151998e7a158a092c1250295465e2b18561095616aa8cac533076a1bc48c9c0ff0a354646082830ea31f08b414848bb827a15823e9c7d3117535861348d60a31b358c1348eeca31704ac2a7430b856e0c2a8c4c24704f1461e02a81fca2af455c2e251858c4e07f28c1c1b30b3a174a8c0c1b3206945fe0998560a2fb18c41e8517b8e4e153a8bcc1b101ee05ca8bbc13d0e7a15828bac33b04420a428b9c59d22cd45c6853814ca2df0414090516d80fa027a8b5c14d214e17128b4c03d2245459e0d985d0a2cb43d403647bf8f7e21b28b1c687052145863488290a2bf015c036515d8c4e440a0ebc27303ad456e30883a88f9f1ef43e74821909620828acc89b1109455e3a79155913621ca89dc7f10fb144ae02391238c2640a288ac0f10241443e4408870a2171eec43850f580a2014c0d450e580161f5a86ec3c50a51435639388aca1931a1c14750c5901e0ce285ec0d70d720b1285dc03d205142be006801901f540de0e19036a13f070488a509b8376442a848c39d221d42361c590ae913f010444f50878a7644aa83fc38b21e941ce1c690e4a0cf06f486250659c5e448a828c7a1219141063019072918f182c83248c5a1224232461c5b52275230620f90dc917f1cbc843429f85520a7a45ac1b721a922ce33290bc915f0e6c85d48ad8b5e426a453c19520812256019905090f700e4833486f8736427a435c03520fd207601c9060856306f415841c9836e0722115c1bb045508a60dd82288b8b16b42e241eb837207aa0f4c1b903d10bf61c282fc85f30e1417c433787060cda142c3870509073e0db81ce839706dc0e541d1836e074215ac1bd056912961ca84a4877f0e441df43c387220f0a250c395094112a61ca84a889470e54251454f8b5e153a220c5b30881152e2d7854a8fab20743ea4817903a205a405c81d10151efe40e87be831b21ec0c6485390f6214a3e8c87b0fa1211643d8844903721ec43547e590361f923fdc81b0ff5002e437800a909b21bc4264893912a224a421c895108520d644a883490a3229c42847ff914e1ffa42cc8a710b120ce4538832913722d44594867916a219a41cc8b51071204645a8810910322fc44047bb917e1eea432c8bf10c9215645f8854907b22fc41e480f917e203a401c8bf1005223e447889a90c7223c4314819911e2062406c88f10192186457886090ff22b443f47b3915a1eca424c8ad10911dde4628776917b231c3bb488591821dda441c8c30eed220645e87768bc322042f0487f90fe17823ecc8850bc11f5e44185e0831b1f5c0c647d58fb206323ddc7d50319002e3dd800a8f671ecc00547cb835a16b42e28873116a1f2c093814b11661ca43a68871117e203c16d8338a0af06dc3019056a2a7012428183b0866b0e0c19a433987060ce219dc383067515362d7854c8a2f16c428b45198b62146228dc5b10a3510fe2d9843e888716cc22144a7872a129a2e1c5ad0b8516fe2d685be8b8316b42e04ff789ca3fda2eac5b50ba944362da910ca20707048814ffb872e3fea884c3972211437e2dc90dea227070c88950f9871243e2882c39d2209431e30890c6a16318c485850d1837e43420ebc1bf03ad436e33290daa1570e6c85550b38d7242ca84bc39b212d41be303906ea10b06cc842507580ae41d2845c383211540ee0df903aa1470e6c85143c187220f02840c397210141161cb9044a12b16dc84a503f871a40fa33bc5970ced0a3e1c6828e852b0e3414a41d9837e076222ec5bb08b908fe0e1823e8487070c1214241838609021d7c397075d0eb61cb83ac87570e5c1d543b1872e0ec21d4c3970751102e1cd840a880b0e6c20244038736100a374c1c50dd1115e2dd845688ab16ec22a445b8b76116a186c38b06190c461c5831086270e2c18944bd873a12f21abc38906ad0d461c48350869f0e241a741ff838207fa0fdc1c103f508060e08200848b070c12242bf838a0afa161c1c5058513161ce84c4897f0e7425f41f9838207e21e8c39907a114ae2dc852a8a5316e429445278b72149a185c38b06150c3e1c5830e858f071416342c1838a0b02162c1c50589091e0e1824687a70e641e943cf87320f3a1e5c39907950f361cc83cc880f0e6c203440987361022261c39d0985148e2dc85228a4b16e429245d18b6a17422b1c5b70ac5157e2db855e8abb16dc2ae45618b6e1582808c39b2021173e2da85ce8b9b16d42e645d38b6a174a8a0c399228144f6193913ca2030e7488050ed838643b28a8c617217107760df81dca09f16e4827417b838a05ea82cc38b20b120a602288288607070418147eb80921faa8a7c60f0dc1453602c81fc8f8b21bc3e280e8a297183c32a85ef0dc14526404885d90f62172403c8a7100d451e0988170a28b0e9c411889ca287030488e514180c218c41e9513f815e02ac01443a7871e0e9a89ec38b0df20414187513b8b321742805c139201544e615182a5132138be71784cd09ce138c7084e2f9c5e136c26b8e129c5f38bc2778fa289830e742604ddf9bba3b1c2778dde9bbb139c2718ddca26f136c7d2487d8f4214ec2be9127035a21f40a587d3903a1f4a2e3c5ad0b8d44d629d8531149944ce3138658a2631a0c34085fea25f0e2c082830aa25b)) (q (ReplayFast.packedGroup 6 0xc865f48c4d24d60c8410f8a5898c7183c3724c5b82d63fe2629c1710286270a627c07b047d0c8652c832118a6316c56e8c4f18c5499630a83a898c701ac8ad4c5d80662f02627cc4f0346065462e81210e12141c6314c5b83461e040ca878f0ca2456c09085070e490c860d181950242296410180370c1a073c3f0880d0fc6208c3ed884917d20c846264c578c4a0f42190cc4f0f021e3c62e832118c61c943848adc86432964031806700d631741908add0c1e499437285ef0d5a315c62d84cb074d499626384ff074e316c29b8c598d4e0314252432194b2313c10187070641315e62e81a30f1206743c783dd07b2316462b83d1079e149c22286ad019a441437380fb0b2e1582630c7810f1e1c925f4ca5904060e241c582c1057e05ec90886af017e316c5f48c6309b60bbc019860b178341240e74a5987120e2c9368c1917823134160817b242249943578c5b17d2296463182491169317e0e886cb1897223c3f04bc1a4da3064935927494b30e2c1c68c5f152e0e2455e926d183229641118c4b047e01ec6308269178149d61c58c5f157d49b6934926f189a07746298c5f18c644ac5f49275006a13bc93686a505661f143fc526f87120e2c16082bf0bce0044814526da4ca0b6c6265267807e0fd41d64c5fa4de45a460c8c5f18ba04745f4927724da182c9335277898e13942738c5318c6185401f83b0a4db317c08e8be924ea45a460c803324de1c1c93680e921a6227493b8c4d24f2318c35286caa4f3317c390926ea4ef0e241c582c10d421abc3658c62a4eb0e241c580bf01820afc6264c5fa4de1e043c78725189e45a460c820b24e249b43c081950c1e317c50990350ba20fdc2828a09075228341d08c52a4e71ab48824c5f98ba49b40d1878f18be283429c852d1412283c1f7852898bf49bc93680f70db214144db8a170b06317a938c1a3032a0482937d26d07162b741958c4f0636281a936d265189a49b460c926918c60b6c8958be8a4db4994626926b85960b5c627811d17d149a601e8617205149961c4838b24c9499e3908c62a4cb0b0415f92110bce1abc0088be92052318c1778c18a3bb12348ee526387061ca44405261959e0d7c58e4825904a073292ec5ef079e497292fc1c303820a3a92ec4bb0a5546ee35b91baa4b72c4c58484831301496637782ad06320be292bcdfd1eaa0bbc73652558d823d528fec029227e47f20e4c0330391494e04781ab029949460da81070ba21dec29451bf815246fa927c4311c2545562b587270f3a06b48da836722a9485e0d780a7242e171a42dc0a710b62154421887108861dc48b8524d827a1cf42af520d8f3a4832925c7ad0e4949262cd92478f5a459a878c37121e149163808312a4871e742b585c4a48315a41fd84631f8548fe3d6849520693ffe3be8fff052545c60d784830b8d35064038812976720444424baba03e14a25c8c1ad025215b48b885c28cbb06b432e4b8984ca097c6a04b859af6097473849dd9756277429a8b890ad62e424eec9dd0b062e125d5c53f0a662eac2b58bb2a02b405412f825d1b8148f6088852aa4771bb43875239825a05c27c9d0e111823e4c2188fd0a46f035406881a8a46b3f346e084191f5927a62bf85810ad227a26dfcdbf1f5548ce1f9915aa4630fdc32d4b2d8e521c9c5964b9d8366166c2e749b3973a26cc23189a6973b11f42338b9ca45f0e2409881a8972b04c41aa49ab972a11c44d5522d8d2202cc22d520581fe48128e5c3732395265e231847d08ea265a87cc13121f1474e35786e48ae304a42b890ca8cbb049c395856d067647fc0a6465b8cb6178c32e48af8262474a0f8c691024a02cc14988af03de07c41e8845c831b03fc378818d10120bea915c0af03ea0a4a078c0f101f200a2914c039012d489e2558526a433486409b82bea44b01f48f05223892a481e3489206a4430a3490fc1a1062548660bd9219058148763368244a43703dc0ba49eb8afe162c4f552198d6e157a90bc441242b210c43b5213855a422a905c0ff2415484606582bea41f0444294520d8b8645568aa874ca41716c41c186f1055a0bec40588bc9577029c0528abaa2af1e748ab5209a27e0a4a2aec39d07361572903c0b30525481637882faa40711648768124a22b018c033901b222a00a2900c6c701c238fa8d3d1a7108147fe3e888148f97160c3e551fd845e0a428fdc10721b947e640d8814a3ef07b4147828d0f16068418851618956413a092c0b322c1037606e8124a3eb04b40778174a3e71e243b351f18e7608d41aa51bd871246f28f7c03b21ea00a28f6cf7d1c1213bc7b451eb8c5a0f428f4c13d06a5479e2f285f50dc9475e11991d6a3cb219c43951e380f6478601c809aa3bf20941d351838f52460a8eec7af2069476e0d88170a3b31e9c79851d7856e00a28eac6130cb145ce3d49172a3a708b487851b1824e46c28e8c12d025e00a28e7c1070a5146c61b191b0a39b219c41f51cb826243c28e4c0f70241471e1d98442a38b1dec3c18766a3871bec3ca51c187f646fe33f8440a37b1cdc1a991bb8d661e528dcc66d048d46de35486e4a36b160c3ce85c4a36708b43bc877d06aa066c8c751b18e520cea770c5b91dc146be41a8876a35b03d40778028a35707b418881a1207d46a6033901aa34f216428d51a580c600a28d1c4ab21bd) (ReplayFast.packedGroup 6 0x43cc61ac41717bd079e19081b907120e340f347d984fe296a0f3c1e703ca1f643d9865f00de091a5f2c4e517b122261338bde86d71f143648be517f61b2464182d106420e241c6836b15e631aa1b5c0c100660b4419087890f024a4c9578cd719d6197c2f285f50726181c1028c1f0fb61f843f287f7101a22243a0876306d61c1c3908ca5063f0bdc18f4889864206e41c686e719de1a943a287d90566079c54f436b80660b443038267183e1f843ef881911120dac6359293255e335c32f85ed0cf2104434a8cdb07ee194a1b5c32f06d530ce00482b4985f13946394c1fa5620c825f2c38917ca30bc5f782d115960cbc60f4c2f85d22b4a5f2cbe5184f2fbc2728c9497cb2f9460f84e5184e105c6914c2798e64a4c6814c1f97da30769498c03082e304a5f2c2d111170c841c4838d15e51f163648c1f0f8a222c5f28c2705a630ac1908389071a227460e8af3865e2bca445c6c9111604746114af385062a623fdc2b50ff61f6244ed2931866105c62147c58d921f1461545478a8e2bca3e2cc1f1116308c44e8c390d4e2ef46508389188604745f287c518820dea3e2cbbd188618143a08cb9188e0b6c3e286cc913b2ef43c483890f0222745f2804102d203341bd80fb09fe13ec3b0489d977a328465a889d1972311c35282db185e30d265cc389197131060b7842d188132d65de838921a632d46238cb9a0da0dec0b78cb8a0db1d7c65ccc41085a310a65ac38905b621ac617814106ed30d630483890d9a1d041be816f188241046214c2f8d4a182401a838f177a0c840dc82711886307433187c52082310465a87d90c3e108c20b8c2f186a30cc222807d0aa2101265ac0c10f8f1f1c07447c5806a03043e2889c9943328461c84c707124a8c620816f06f61d7c62384ef17ca03347fc4ca1899630f2445cc1f11162ef45f28ca106420bdc1c4838b071a0b24613816906ee09c460e8283154132861908c6985ee2f061c58abe9117036c93846c9978241b463486c917791f5e13b809a8d9349ec61c8c2b07120e2c1c682bf24220b0405f801f17ca17bc35085f50bce1abc1238c47183a32843eb837b06f205bc3648c410e86310a3ebcc47187230ac5f2878907121e043a086c906ee05bc3b046c989b209246218663196a0e3c19081b9111622743eb86790d92187c21186950e0e30bc61a83eb0ca532d626c884d094e151420b9097186532861c485f5071a091c60e8c4717ca0c8461382ed05064afa634c32107120e2c1c692b525160afc160926f003e17d42f3824718d230545f18c7721b233441418ca1043232e2650c38d05be2a6a634c38907160afc16085e70bea0e3400f8247196a4a2c95a832119424af463490d925822f0a634d2b5251632d41c583890582179c2fa838d057e007c1238ca1257a1e243c08763258a4ab463452c586424b0614182e7257f0e3454d52bd86421e243c0838d17762fb486c876317ee0b8495c4ca1a4de4ad4650821b17e532861c4838b0582179c9378cb52516328295cc74505062a7a650d2b921b2328295cc219178d32863c487810ec64ab410c8ca0a55b0bb489dc74515bd32d69458d2f256a304c5ef92ad196a0b9c89d52b384de296289dc32107120e2c1c682c10bea4abc89d8c74a55b0864937529b8fce07a289dc2831535337e190838d19bd41b683686090c0633aa836c38907164ae43028c4d1a5d337e12692b297830aac5e0860d0c164a6a5e0d2b519be2f049608cdf256a2f045dd927b17ae00dc96592bc97834b1419092bf0e0e41b489d8205178144ee1c4838b05d20afc94592ab19a205bc9568d2e978349ec961913b006e2f02836c03707120e2c27782ef2596073c3f187e121a6223c36586a1058e02fc83692aaa57f49ec95f84d909de4a2c68e52bf806e4b2496592bf05de073c3f190d3259a050407652cf802e026a966c38907164aac15f52bfa59600dc89d8bc107120e2c17192bea597081419052c98716087c19552c782de0dea962c38907164b1416044a5874e208425252c5a4f630249458c1509ae0c841c685f5255e2fb42878283155549c618a9270a587139426c8d1aa27702fc89d52c1a5162f8a95fcc4d19714af617792bb039d337e95a8bcd19be2fea95dc4db0186412295bc2071781418e26d86a320c5337e155927b19be4adc12488b525730aac94d52b794b231ac12588b525354ad61c4838b2421089e0f3822710fd4ace1418a56a56308140e752af87120e3494b52ad885a34b2955c011003e0262954c26903994a9e14c8ab2a1e72f0c9498bd0864343cc190513b81860e241c5927b058e1abc68e50f387160e3410b90f28ccb199489d90daa54b34bc2748d28a547137461e52a185422aaa8a1c4ef22854a7e2fa86e0a53b477c0e7529b87120e2c6778c4d19054a661238276a52f01ec123529582de09da949c389071a4a463378087048d083610690b8a51f1ecc3ed81cea51b17b4203528b87120e2c6265003909620aa5bbc99720062ddc233899ca513005c04c528784ee027a942c44501914a0e02b83d0a50305043a0837c9ff718547fd527f8d5a1b7a93ec3f522b53fee2808ffaa4f70e241c580d70d720b1a93cc61124ef0fc493ac03f075949b63088ffaa4d7222433c4c198aa216a252cc389071a313a190c3211832087452c4c4d8d5e0b025f4c07d0131))) (q (q (ReplayFast.packedGroup 6 0x16ec5cb8bad08e626b261cc28303d130be2dc85b71831309e3569100983b05c42d14c19819a12fa609c39d2165304617781ce9813015c1e64c058e7a04f41aa4c0380c245f25ffc48b08b52fee2d6857b0d7e41445fbd1290e1d2fce3d3907a97df0c8c1884bed81821a9416d80e921860ad25ebc04f03d12f1e32b86590d0a42fa5e0c62705fd2eee408833895e718941e74acba0061282562c5ed03f92b0e3378408957b0dd413f4a9d953a0ad2551c5a10b5604cc2b14a63867a0b12427c5a10b460dcc16242ff85fe07fa1b5c36b03991f1e3e3884e940b412483749c1820e1492444c7032479208e2f285e3088a0f3c3eec017080d1f6601b81d08d9f08cc09c834e8c37031416882b5153a07422a3c01f013d03ae5e280eb059604745e342af840a0732075c60d006e0c8407584ff17ae1a9c062811d178e0bdc1038aca81d703ac5e581e517b60abc8798a6309ba2f621b5c7e90fb90abe5ed8789033a0fe42b0927317ae13442a341e5871205b43ec40eb911200dc30681d10fb600143fb80eb03ca30e419790db17a22f6426e84cb17b62f5c35682278aa244120f2c0370c1a22240e887db0fee03ac1c78227187103ae27f850517ae2f6c35380c5082a0ad419790f280eb1f14364807506d603ac15786cf03ca0b4416b8bf683cb1b3c3068037098e186c0f28bf68c371b3c3068037098e307c3f190d30c360304074461b86420e241c6861a8d9f183401b8bef18fe0ba460f87e321a6131c6018145193213e482a8c90855f183401b84c715460abc64e8c1f0fc61f848698823111e0e9c5e089c118fe2fbc2638a05028a0d8c64c86cf15be166464a8a998a7e2b62502cc0317dd27061908389071a2a640f18a050346065432ec21f02410abe263832107120e341578bf70c3730745798bec855f183401b81e58182412460f40eb86d601d426387c50d92186c0f280eb178a2eec1578be281d707945518359006e131c1c48bff0fc6434c075816f06f61d042cc859317f60c8432e82f7160e2fca32ec32107120e2c1c68abd13822a5c5628ac3050619725fdc60d17fe1f844478c9d18f61b3c3848c9481d71e241c4878118121d841bd8141182203aa0f2c60d006e2fec0f28c41184d07960f28c411811079601b8bff0fc6434c3ed800507120794601814106ee089463384c70642092464d8663050608a400480e89807131c0764bff8c1a00dc60f41e5818200dc0f24bfb898e0c845e28bbb178e030416b92b68c371f141b5860d006e01d426386c90c362f145dd80c105ae0abc5f1907120962fea157c6a505ae03043068037055e092464542af855e0c8230dc7c506d601d436482250c1a00dc1c784c7064206e40d1878f18322a8c6178bef17da304c60a82550cc61a940e887db0fc621fc411861b0c3e0e9c5ff8423082e0f546028c0300fa11142029227079530be60c8aa3044a131c617860d006e311c6438c8b960e0742643c225049631d2623c60d006e2c1c12f81d0985f2a8c3068037098e0c840dc8c671936327412a889525761f8c6488823074e10b421184171932323464585512156325422283d9190d2a8e5518bef05de327260ccc411832309e6138c1305ae326a613cc0905ae311a60cc60d006e2fec3f190d3181241c4608c0c1188e326a604cc11085a304a5fdc389071607440e7824904060de436c832a86d701d43e286c906d50abe10282ae86d7320c5fd82d700660dac60f860719d50dae6418bfb01820b5c01981e5898e412203ac7c506d601d40f28ce297cb007c04d4acb839e0acc54ec7f70fb507965e686c919062fec16b838d03ca2a741128ac198d60a0c19042af8066182c60481ce83cb2fec27384e119de3104673407586d61f14364807517762f943648bc503ca2f0c06082d70c1a00dc1c7832107120e2c1c68ac115962a7415781e3039e1f6c3f281e683cb030416b8be506420e241c5838d15822b2c0f28a9c80eb01d46138075183213ac6504c1980ea32d42728d2109de139416b8c2f0c1a00dc96581cf0fb60014692816f064206e41c4875f06fa092414188b309ca4b0c60c8d02996b30446208c1509c63032650c4dd181930be1128c2f17d901d6112807517da089463382d715a530261c487e30fc2434c44780eb25021b32112c27114b101d6112807517de32741778321071a0a0c54e422580ea0892583c0c1209108965518a6283cb08940f24aa385b20b5c60a4075981201d462084151821298e65c8389071a2b2c54e822314b901d603a8321071a105c64d82d7018232e45318a9d03cb183401b838f0372078c0f2928e94c70e241c5838d160e2a8c1118a62981330243068037071e322c60182d71a12095465a4c099812304c64d860d006e0b5c650824b03a132861c78ca09973183401b838f049232d2604c25519722fbc66287db109210b4608816f0ebe16a42a285511812129e06284a6998b183401b838b03a20734165820317e61c841954cb984aa183401b838f1882311c16b8cb583a2328611387da988f10b464c4c41871205bc3ecc75f06f5129e35384a686d71f14364836b18fe32f45fb8bcb006e183416b80c1183e1f8c8698ccf0fb203ac20b8141198a4a4c03e8039250d1f665fb84e51991089e19081b907120e2c1c68ac115962a74157822686d71f14364836b178a0b4444487d89873) (ReplayFast.packedGroup 6 0x47dc188830d067a0424162535da69e29d284dc8451155409e81381e8988f0a0c84d4967988e259a749c3d91d254d6e08b8528a0d301e48345359843e4d129a9c495235f06d481a5075876a39be8e78a6c9cd319243088e711cce1a5c73689f320ea39a41ec8e6e93e74be44b149f193e64d4c4f848a9a35e171a41ac83511514d5e1a1808323414d561a18244a6a70ed44fa5351a68a2fbc9a7c31914c14d360d6933ea697068480d934380f60a329a0c19302c640e681c828c9d3b0ed428d4893912622a2721c691092d2956395910e92bf2954150895e8ceb295c150896086d305bc04e42a58bca1e143be82a506d23a7413182510c2609847328e490c1e01ec3b18e8104860a2472182090cea28b432393408ceb0a9c33a89949d3b0a9474e8a72a67f14fc801d0030b8d3a763be87850c1e1d8c3398a7683db07b45f743698c1e0da24fbc44701910da63c2877d0ec60da44fb4e8d8dde1c4a742ce9d1d1a106c7424e9d882e10b474e4369843e098c53982630ce60da24fbc61313ed4ce609e8562a64b0fbc723c05715e5350e1518a2c93ef18444fb4a8788e22a1a4fbc5e51a8525b689485c686d327dc154896c854b1e143be93430c1e1d8c15286131ce23adc17083690c8e4c947388eb714ea1c247574369a686183c15286131ce24ce41268e5306d2391c104933ea67339c499c8eb6a64b4c949a4c2a712e50a9610f87850efa1d8c9a19347264a0a9c1528950a68f4d14539489391261a629a2c9ef055225829a1c6131cfd4d065b98b710d822b6a99fca2d267b0a9c4a8533b95360d9455b533985c2296a99bca5b265f29941af8a769cef360420b8d7e9a933524742841f1a89352621884171a9139d6211842b1a89350e73a8431082e108c6a18e77265e39e299ac4191b0d3f567da8fd50832371a999c07b01354cc606782c2a65f111c851514385b6450a996c057079d4c965b9836515b50986992826304c2353a992cd4304ca39fa83ac44b20e90da62f285e32649028651883691371011e02380a0a64b0a240fe8017048547f60418242940b04b406c461b8d4e186a332c02f14090e4e1c98664a203497c8fe418d8b62063284dc259213542468809090a11b17ec84643c98df60f22075c6c901d5418e176906297f71e645fd485b88da216a90bc471242d48062c492008f970d7c3e5506785b6419a979c0d325e54b6e0d692daa55300bc9544bf387122fca7ffc0af1ffd470605491c0a33b04ac8ce52fd84b24c92086c10d25f9309e2638c2697df04145f74bff8d0a2ffa457c371115d46d60d691b4a6571ea446148b3837622ca44ac1b711294c3601e930ca4e713fc93946778b6e19da994c379070204c41ab53278c324362992c0712647198c11453218aa2102298fc04702da03ea1e4c5fd0bf6407c01483c90a514c7606380faa41f1c0c907531b8c42188c3ca431f840e0b2c18f52678c22499a98cc61120892fee29d8bfaa61f165498753178dde0bea98ac07b00ee0a42989c5c526234854221530f89564c2a986c21d01414c2e099855ea61306cc2e753078f161e1435d9130a60b06640c88172a4bb0064085925c8817199c20553038c520f3a980c05b03514bfe23a847908ee26c297ec1f306214bee5a2846d166d4be61538a66a5ef4bdc16b82ef1e3d4bde71682d91bdd37ae6f582d905ae386a6f5cdeb05de3c4a97ac21d22d103ae0758bcca5e7067c0ce92f1a3760b1296dc56d0b853dd629a92da9ed73dac21684171ee93dae7b5841b1ec54bbe2d685b1175d4bb615682f0a5d719bc043859708114ba67148ea305de3f82973c6890bfd4b9605384730cfa110a971c0850ab21022970c07b04894b7e3be87850ec145d6091819b22e9309e26784e709ca33c46138ce0a48706bc2389242a5bb06b40a652db8f4248ea96cc59f02e54b5e17782db18414b5628a8c58a5a7030c0608c92a5a3291429a8a48a59b1ab426252cb914a1c3a964c06b17054b1635786e0a58721544504b918f422e42640d2c318420ba464052c385ae0b4c614420f841e01b24f2c57713c94b062379154a0a316e42dd9050a57f0dcc3b252bd819603ea95dd04b256131461748c50935716d42dd89ab17494ade01c807b0131312e62581ce85ff015417f52b1806603a2957c16b0b454ab60d281972547036c090529d806e4a72947c07b04854a062dc85bb181149c693882cb05ba3202938cca305a231f2937c2c306ad2ede2b48bb6a47b13e461351098c3244228becb2705422a9265cc16d0b6a16dc2828cb8a1e70bdc62a4c2f89f630ba828cc1b228230c2824c5b50b6e14048249050a1a316d42dd8492a18742ec61650b3823a32ea83dc5b90b7631948a08cfea0e31abc837c0cb058941b610c90ba8fb318343ec4a638d5e298a82ac5b70b7642aa828cffb0b6a065c0cf85b70fd63072824c75f0b410efe027861f077d400e894871299df083c5f74c8b84e6322a671c16f0ec5336e2fa84c4998b16dc2dd80870cde102a65cc75f0b4932d635782c499431dc42e24c8b8c2e4342620c5b90b6e304a5d6c5b90b762eb46208b9908e226ba5cbc471135126b62da85b90b762e5c4d6846313412e5e23e85b50b7216ec2338b96990f44a42df4c7b86ea1d9a5d9c72b1766484a633c17f0b8d311e1538a6c988316e42dd846f090e26825d6c5b50b72)) (q (ReplayFast.packedGroup 6 0x2bfa9dcc78b273134de37880ff0f0a1e2c42c88071a6d4ede1768eb0a76b0b6c72f454d8e5604ac2a653b3a7622a542998a90a76314fc29b8a8e90ab215429b852f15192156544853d15211c4e42a88a10e254ebe236924f814e3d1269bc519240a127415586ba8f7f21d44528e8c895b12b486f476f8f7e02f238ace39249e34da388c7150ede1c429d6c75f0dc54eae2568522a75306d42ea53a7a74a06d42ea9383954e0a644c25369a7064da29d2c98f05322ac29d1c08f1b214e6e29b8f44a6a3170433d878b10ea21c4428883d233647041d983b516ce2d7c2c98597020e14ac5aa89d7093a0e8407084f2a5ef1e749cd507588d22a9a14bc3b320e907a60f4868726a2080c97b82969cb7041c72d53a190f221142df9127237e159c4a683f9270226329cfc0b503514e5e36087a1272d4e760d6894c97ef1e84362857917ed4d460f486870c864d42418c8a5106122de45b90c5914a1c320bec8b102fa43129cdc57f0b7d4e66083932d0a514d363d0934ca72f4e542df496592ca11a44b1539590ea21cc452889b0e1e1dcc8745039a07217029c9cb2f23822cd29c8c49d0ac54e3e2198d90821714a40858522a71b01fc121538ba33a47368e691c0a70b158c0cc852aa707097c9c2536ba7064daa9c4c0a91e8b03fc7a252cb8dde4b2a3e9c74d0fa6052a9c3c6c715b94e16775824b1d49283636086bf14193d161da86f11e894e0e125825f1dd92fde5fb85be9acb1bbc99f424f9aca093a987c5830af615ac4a68989261e26329c0c59722fd228e451870ea6ff25942318968a6fb1bbc931537ba04217129b7c7a10b8d0cde1418336a6a74bdc9a8829792c20a5c4b7535192a24bde97b82a3053a295a97bc9ef053227fa94dc111062536ce2c0808f1b6549ae69f91a0a453125c8474bb3870a2eca8d3c1290fa9429e24390a6a25b15b498950a788de2592847d2f71d4e374c16d8e5ca073429c96e500f8f3a15ec2e14fbd8efa4d4a7a2d1a7088537ae3d080a726c137463608f7a8ceb409433a410b8216130a6cdc3a10b0e364a451c89b1145321e3d185c694f31cac90548b39bd63742448cabf16262c3458786c50af2321c91d48878b1e1582418c6c50e1d06260c484428d33409433a8a7283d317ac0f444858f261e443c58313068e06a2235c0d303510dae8078d7b1ae2105c6b942a5850622ca14dc36b17ad07a657f806b054a2bfc235829b0d2240940f4429b854a11ac14d825f04ba178c3088d95090a12546da4485a65a367c1eb93768773044418843b7888620f4418429b854a2bfc23581e994e607a46b2902505121a4403582a7130e0a6c12e825f040618042f19377265a29e43f387db0c1e184410f8dc71b2a35ec1728037039d07a603586750d2229a414082030c02178c4f98485265a1a64308821f0c8e085c53a81e925521f6c3f383b7110e12548478ec4876f19d43488485092a10c47c241e98cea1a4424289f314d20a043c5889107720edc6cd81e90fce1f6c0e581cd26a200dc6b84d9b892a355a448c6750d22121424a8d9a8d33178c33a8691265a12144f982030c0219ec3c5860f043e191c10b8a750f3e1a6444888331e8a3ef43f387db039607349a8802f1af53ef633a8691090a27cc5348281110e12547674f459e8a3ef438483e094f3356c4438d9e911b4a6c3ed488787720edc0f4487b89061e849b04485890a29e42398962905b0dcc3b3446b95fe01ac23547dfa4d61f7a000c887111a00143f28001039911ae81c90250d2212542f482a515fe40e4235902504b6097c1258063225a1a449bb9367105911ae81c90250d224ddc152824b04be096c57f85e9054e261c2358063225a1254416c0390f261e447bc8eeb00f60a2c43d882ca07329cc57f867513e61a4424a9038a25b00e403c912d245140e633a8691090a00e4045877d042e191c53a879f2072258453480a726c240d45385361835e14fc2e39021a04202f25ebc61f17ad40e60c981b120711216242846b12c94d2e0d8809ca68f14c41e0533d81a64d8254ec6a5153944e603d922882a321948ce414f829e05f40a850c78d8246d4894870c9cd3049c43ec0e110f9396e1d9852895ff350c9a347cb8f3a1f2a577c4fb18b525f6577897d08e22bfa152ce69054a44e430990250d2219247239377267a396c1eb849521c9396e72d90c6a683260418c8972854b0a947349139007217a43c98791204a085c9ab934126964dba9bcc2a713114a9e1538992a04b4a9c153829b12dd3a6602e81fe9363045c0d4424f9362093a72dc2652049374674c8dd105b6396a9bbcb39054e26129bac07d01354dce85e83129d3f4dcc7474d4f9d1e353c20c8e9ea6e709946a2533d9a8e099474b51399cd2350e6a1913926794dc627c8526a6df06a4055809a9ceb39d474784251a9d439675282651a953ace06090e49d0b3a1474f8e8f082a3aca9b6c06103f94dae75782511ca14d0e1b491670139093e729824f1a9d34fe0559342936309941288d3e934b269423189b0a6d33a941288e4ea6cf4d9c23089a4a6cf11b45a353658d822fdc2e353638dde2fea9abc19b26ae0a329b0c33f05894d7e3ff87cca54f4a9c4c84d439a8644e44ad535d8e52482a9acc7990d821c3a734ce6914e54d1618181a89cd3184c15293590bce1e2c9a28647042e39a452d867526ba) (q (ReplayFast.packedGroup 6 0x25bc5508aa9155a11b4053939a90631a1c2de93a70d0a19ec14c89871302262c054853708c23d123fac68702fa07a43c58dd126be20c45f7832304464e94035868712de1a145548471014e1e84340868303d219ec4b28aa7155a14fc8b883b52621088e34086830f1646449de82ab03c21a143c987850f2219ec14c8987119a02a484f82b912e6260c1ad8223050a1fd4408908b066a263409386771299485625b852a906305f40f4921500d61a1c9d28aa70a7e1e8434386850cf625bc54d8aa1249e45c418c86ef224e21d44188aaaa42b05f40f48299131e25cc4c0806b0dde0c643d08685130e1e1433d89850a7e11a447f898b224e48525fbc53b17ed48564c486c5274222ac3874dd18d0e05f49af869b1ba141d618c89809ba34f6c34086830d0e1a140be81e90f1648548c893c71dbe241c2ff86af05720de40358ab726762a6c83a8dd09dbf1a04341868702fa07a414c8995119a25cc2ff83650d821abc15c91fd06f2260c1118edea42b1a1c0be81e9272e01ac90a8a9b06322a829cbc68502fa0a644c78995130e25cc4c0836506324e5a9edc323062a05f40f493db0c9e485634393a5242a1a1433d8aa7224e14fc92753db86460c54342817d0532263c4ca898712e626041b29397a72e193c4c253978f0a19ec29f846911fe4e5c987898aa49f25bc5548aa1249e41d6558907515514f5e5688acf11fe2b52927d24f155948564b78ab71542485455553d18ad62aba9dcc53f27994ec628585110d5a1b829cad3bd0a1d4e26496846312414ce61ce839b12524ce448c535f956a0a644c9534f876614aa52ac5ad14aa4b6a965d10f0b8d488636087a1272948560d79362a3fb19a412051a1802e02bc8d04147824e1b1407092ed26be051a766c25f04ba34e2724c25d1b3d2e261288e48970b2e245c24a658b7e1c3c2b293d08d1f16543474351838607040e2922082fb05f49ed864d06a125963c5810d20b2044498193bd0a5523ee75082051d9919d634d903485e311a41da91fd0b8d0a5e310865682fb29d40be8675052e07a43be867b11f606d481a845f14e61a142ea912714ce29b429b82f1052e23ec0da867502fa1df446185d114e6175453381e9224e29b429b9085137a29dc9a981050646048452d83810a0a1b041b38f7c91f705f40f4878b27b61a043418a6511f6449c34282970cf629c45338a6d0f42259490a47138e2627ca90aca5714d225841da8f4f23fb48548cd496589062592893c6830d0a1e2c2568107277e14a4898801b079d2996035835091ff02a42348f4491f723ec29f93b1095a23fa47dca7f11f623e429a85ff095a29f20beca7502fa06d49ed85d514ca29ac29e8a6694cb0a5c0be81b527b6175453386850cf63bdc532867b052e4f6c342835102fa06d42ea8a6714d6296c3628ef7224e07a43c5919124ea474c1d08faea24f0c8c5324ef7836a1754341868527712996534896108da0bc652b8a6914da4e24530417d94ea29ac0be853b14e105f65388a5b05e24f6c53586830d0a1a0414b81e90f163bdc18a934f278e464452b88f714d20aac9de85ff057229940be867714de159c8ce8463239905f653286c514ee4cbc2bd872921d205f49064ef786a24f6c53582f103d21b143428a691dee2984377846317ed3d3e0d784710b8d3bde47a86830d0223dc2ff86850f160414191830f277a1abc15c91fd0cee100c9eb8f4e86a30a5c9a942f1a7b629ac14b81e927ba296c34186810f0a1e2c1788315269e46449e3810d11ee26f45f785ff06a23bdc43e812714c90bc617889bd0d8a1e84965912685e31a0c34087850f160414191830f278e0aac4de86c50f420384893887511ee1ffc2ff835105e14f7652d93dd27c226f2965c875259629829f0c6c50f424f0c89353df914a1c429eec31d13dd4f6e33a8a72a2b345643a653d98bde17d434953ab8b66467439593aaa7af29a41fd8a6ea7ab158c0648356a7a712dc33b435186b20d741a88a64a3fb0de49978f3286a30ae41a891fd06a54f4635e92de8fa716243e953cd8f324f329e7c5c3241a21d43b988a50e15224e3cf86c10ce6224c3865259855a21d44388807101e49641418334a79b06b49dd53cb824e0d7486553c98daa1d829e3c1c1038a0c329e1d1290e214eee1b393baa78342f482753bb8b061b049cad3950b854eae4338884a66b188432a530b8c42194a33ac695052e19d2973c3c527554b9634692e6a0d71af428745498efa1e2c2a44e3388da3d1214bc2970d0e29ca69bcf77266a3db2643ce330996385a347c4b126150a5e14b877d036a40d434886870d1e12524f9c0ff1d39259e7ad906b1e791a3e03593ba88df229469b86bd24750a5e538846f27761a2c34781e90efa1e2c9e082970a7214fc5358a750a930ca43698724852f1a4453487a308de1e2c4b0917110e220f414b92e488df29c49dd846f0ca227ca237d3c327761a443c58a7514d207b4530846f0a6a259a237c6ef070a11bc3d185ad0f0a19ec4b08a6d035e029c90b80ff190e0fe443a887110b222043dd85190246152424e856314dd4f169df85fea7871e8c345868f0d2207a433d878b14d24f0423784ad239e437c53583b3096e258453781af014e159c98953c191ea23dc2ff53bf873a0e6429153bd838a0e7435c85fe920314cc7a248ff91fe24042ff53bb8d0e) (ReplayFast.packedGroup 6 0x2a9c9d78aa0932f50bc55f44818902087c31090fd0ca6508c83a87b88e23120410f862101164d04321869b0d0a1c444cb8b9106322c24585925b1bd62c4a5c8c68501161e143be867b0f162b4456c8a9b1216242455f80a70f4211c489886ef27ae3d3c893810710ea21c456988a5107a1c2c22186bd0d7e0ecc56f852b22321d8425b835902de2e424cbc68503d21e143be867b15ba2aec5b69429132e06bc8938b3b16922ad45aa8d6520420dd43b3857926a140865aa81af0116275c2be8ff9a04217026b2c1af01162dd43ce90211e9d1c463428ff901761a146b2867b0f164e5c893810727be24ac5a2892d16a244c405386c51eaa471c3884d6595a22b645678abf0f4211c40d78d649ff31a1434081e90f0a1df433d878b15ba24cc49a8b6d285244c44cb81af224e49747a98b3b16922ad49fb8ff906ea428c3b38f4708364d427fccb5515ba3fe44eb80e11bf94fde5aa8add0dc650ac5ba5341a1fa508ca1a907586322c56a198b1489031df424081b50cea495410f930a8903495410f84810c861a6c83a5255a682264a83ac6850d0241148518b771e8e3d4c20b8f38890343f44b9907521fa50948968973130a4fdc0f487850efa126c92a876306ea25344c88981035a12046b25255a25a261487e8991132a120492a40bba5f6496c05d942ca8571b1c7aa53af95524ebc5564edb96322adc5a5942b16c127564ea82a1137d3b665b982a1156d3b5e76c8ed7082e3b6aa1ad41b0f72194aa19c2a1154150c63ce9312a7bf06bc3d0942d0b8e2c3455f88750d8a4f7a99fc1af267d4e5e9cb81af0f4250b45848b0b15420bc4587503d8dde2d045a59205207a4d62a17ca9b159e2b44a158ad4a38f22ac3568845238e14aaa16c6ef0f424cfc7468b2f115621e47a7533f8f42120c99f542b815238caa14cabb274e2d242368b3aa84f063c2e954258f3e2642a11cadb05422a6a9eed3dd2835508624491aea7bb43f49ee9421282b505459c54218efa1e2c29b8b5d036a473c2259034a83343f43be878b27ba261429b81b5206a112c8e7898aa5cf2d744c5512da25a263a5aecaad05422d72896d41916d52d1e33d878b0a6a14ec3d081af28420a8405289d5125e2d4c5ae92e721be473c5a384ab076611c48968b64a84306bc33d878b155a437c8e783b3078a2acc55489bf1556121c05384ab262615b4557541fa836190ca0f9421166e508429e853716a2449c5ad54218a7e14ec9f191271661266e29a853f0a76266c8938998a83f506c5b6941d967614e42998b55224e2d7aa0dd0fd283650745b5853f167150761508ab10a7e2a9aa0dc98f0a7e261287ec99321fa2dc2a0cc2a115614b9e3c592e725c9505e7cd8fdb082e3f02a0ac2a1154d504e0668508a80742f4838850a8e93004c010809886db1d241b653eb8f164fac18794032261358e6ac82831ac54a260069288a8234aac16253c98f0a1df49e453858f0a1e2c9c2540f824e40e2a06c79916dd11ae3c98791019e11aaa05c7850efa0dd43b387630b3e1b92a04c36f04f531ee3c2877d0b3a31eaa03c7850efa1d8c3b385990dc93dce187821306252ede04193fa915322a41f049eb976e27aa5dcc0370066384a1e4c78b277e149c89884bb079127ae4f58bb8976f27ac5db4f6995922b5c4e1838314a936166c28f7308323da2a02c6731fe9500e01382c4a12b425484b54018832385a4b2c7850efa1d8c4b286e4a7e7475c9f993faa7ff1abc161530b8f724c2a9feced105063bb29fdc669048d4fe62b6857d16f54fde307930aa7eb003c0e99188a7e7007c16253f18c520f2a349c5e30d254fbe70e8e2b082e383a9f6c7850efa1b543b153eb821a42325d5d3bf17554fa648589350d8224e29f3c27904fe0dbc12353958d5e4e529f2c1c3037e09e24b2c7850efa164c3b348319062259429b853116614f8e29f853516654f864938911123a2484483853711fd4f763c987850f221df498d930b0d2717943494b9195b22b5c5c889c29e8b2cc45a68b0d1e8a2cfa9edc6dd25bd16fe3d086850f0a1df433d878b22321d9c35e86e50d5a159429585bf076621d443888a5107a1c3c3778aa123362c2a9cbcab116b62d140549396a74f2cec5af8b491e8a2c5a9d0c667080d4e6e093818ca72f2cdc5a28f451625319e37683b50886210441e885910e2319c74e535b9612062458541e982fa07a49ad86871a854d6e0f49352a67701e403b81a8a62311f42318954a49f003400780b49dbf256423489548a37016c1e741898dda0ed40c4851a9ba3294c2998a4e94cb4cb49ad4713810606a20f4c17d03d240943c581ed1ba20a9c953898100d60a9c4b983190dde1e7c8128691130e4ddc532898b0a6e1c4a6e8c17d03d240943c581ed16e22c540358991204a1a445a380a70cf64ddc532846d27362d72532c78b0fea473a4b2cb3b0a5e2d52418cb5f166614f45a647f58c524cb2111c7a11012200c43c88a114c907a60be878b0d0e1fd49af8ef710622fbc19181e90d021a0c3c58105061e4ef415593c70d0e16f40be93a70d0a1e143be867b0446241c4b78aa9155a17fc23680a70dda14dc1da82b90d5e110c54d8aa5108220fc1ad885910223a748458183155e0ce43948ab70b1e19dc1bb876484471e2c082830f278e05f40f482231dbd20c677b86870b7a4e9c342867b1062))))) (q (q (q (ReplayFast.packedGroup 6 0x43f4a12897303d219ec4ca837b0e5209ec4058107020a4b9c92a920b1629045605b900503d212049f2840b022a1a4e1b8827f04f6074c0ea823312ca501a205c78b0646400a08ad0fd12e6265405b9255162a1bbc08a89908447018c05a418d889e40d208ac1b50efa19ec81a845f112502de3be90fd090207a43c2912d0f420454a1181af08161a4c05b81b106ea1d8c3b3827b08fa1af42b2880b0b8a041c082887525ce2c5445283191ee902de0f4848121fa04542058693284644b43d090050f1627548be812706ba21f495080b7064604148c8810d25820aac0d793e5044219a419a93f5102a4fcc43c93c90aca46c205bc11503d2120487e912d08161a4c8be942313aa0d74093887d25420e0c0d793e5162a1bbc18c82ad1026075455780fd020e4c5c9738535031a02dc1114813881643f408a942303d21204349912d162a19ec8be89d506ba16b43d086ef1766049c43e92a1176e0b041568319035e09e41108813066a359c40a80b910f2449c2e34aaf8cf616b43d0917d0dde2ecc802878b176e4b941568319070606bc55782a1014a2d745b24aaf95522abc0538b5d831a489c5ae4bb78cf61e2ca0c84ad16ca29e49734813a8460ab487e83190f2608843348247176e0cd403f8813100e48145ae811f1dc122f60ea82788d2744b4a1187a10b5a19ec3c58ed90d2606c48be835f0e520ce458a8817820a4b04405c7930f2219a41238bb700fe06a219cc3830dde0c6415688bd1016205c0c1d31703060ce2349ced928460dec13d917d13b208848b5440b8efa0454a11900521fa07a424093e50f261e143c8878b11621a4c1b8827f04f6074c0ea8669046641d44b285ff081643fc18c8bef162925963c2877d0ec61abc1a981352349102e0f4877d0f0a1d9c3b193e525ca1b944b2840b0a020daa83ac1e909024f9480288b10d260dc410c827e91631e143c8878b036204c41b78b9502e20d4c11980f501de46b480d9371245d1a4e08a900503d212043c586931162400e0829191021a4b045a3c2b927ca0cf49f981d304fd22c687e912d284606bc58a8319224e400a349c78b21fa44b408a9423035e401418a90030a6a506c5ae91fb0d262d1a08ac77d225a12040f487930f0a1e448eb88b1132a41d40d883750ece09fc13d859f25d619a41238bb7221201fc88d81a9020a045492a836aa0eb25342c081e909024f9487e89731306253483a835d024e21f44c4939d0cf61e2c92c8bef2322043498793cf842209e29e0c5930ec14c3e85e82ab130625cc1ae812710fa26243d0900527ca1e143c582210cd24a445db833527ea158c40a93f3131a21e425692db0a6a4b9a92cc99112de25cc87e87a10b5a495458a86ef24b22ecc2e2898d0d2e164c7af507592de260c4a6835d024e21f44c4939d07061e842d690050cf60c541918b150dde0ab45d9898d0b2650649ed92e5130e02a40c6898b020e41d2960ccef04f122c64c18973225a43f4240878b25820d7c394930f116243a42b2857b0ad626244c6813322f14c3e4b98983261e1e842d6867b0f16498c37686ef13162c549e09190a61f1ca41af87a10b5a1e1433d831506462c54377920b24c6262c458930f21d1475e4b9912d200a07a424093e50f261e143c8878b23ae265496081b102620dbc5ca817106a608cc07a80ef203646b40d4937180b202c45f793d905854b0687e86c1225a1e849ce894d0b060d9c9e790fd225a264436085350a76506c4c58989020e47ec9138987258226328ebc77d21fa1e8480281e909024f943c2878b06e21d8c3b3827f04f61af42b281d303aa08cc80d937128164e742e18875114a50d4a199191021a475aa19d0fd24aa50caa1ac315064650ce38786ef1629502e3c2877d06e21d8c87c86af28154dc629a853b13164dc44c452dd835e46c623e85c4a2d744b44ea858322fa46c4093881510f21f448da80b925b943860d7916a9f9f1afc29d857b24193e4e6e1841f1f9d23068708f93118210cc2178f94a85f16448b3446992ee11a44ba542d8c9e2dda8b5c08f0b0245aaa15d3e50d061a043c2837127ee44648f485fea833164c9e453ed83d212043c293f7223209ec4b28bb70d5a158a8f4c77d0f0a1d9c9f686af23d2168a9fbc1d504fd426e1da8537213648ea235c2bf003e11aa9efc3fb1b454f563c58526a137426c8cd50c78b060d9c8da8873113643a43b9879d218d1efe3d087bf1e9d4d860479360a70b19ec221844107660fe49c241eb809e07aa76dc13d27a92eee5dd8804962b2c544c04b61967a2d8429b8eda88d70afc00c846a93b30d741af89d8932f2b3c4cb853715a94f5e2c8917ea7770d7c5944ab9814e029455c45cd891e17325cdc467173529e618c879f05422abc53c8aa4a75f05bc8b3537d85d238b2950d2a116a54d4656f831916314d0655f937d159149765ab84ad16c1496e5508b0b23822c421e4c1070791471e9ce87a1132a25349dd8972a24f01aca0d50758cf61e2c4a689891306489c1ae8bb3131940861af8b26a0071e844ea93bb1db11f3e3e780bc9bd71e843768535200511ae05a846a890301ac2404d65878a483a633c98508c2261a388c0d7098519d64c9898512de261c4c7898b015211a43d08c6689031e2c240821717dd12063be8481283e06d481a869b27ba5062240c77d0e2206d433a84809723) (ReplayFast.packedGroup 6 0x4ac4eb8b6707930dd484e4339931e264c92a8115017602dc342848103d225cca1689810dde260c4b783870d0a261c46687a127ca19ec321913117ee26249e485930aca4eac4c64115817602dc0f4848127ca0dc49fb827f04f6074c1198115125a1bc208ac481016e0ce40f480bb06e209fc3be93e527ee502c0e9827b04660f243c29119022a1e843b3856525ba21c441e84ad0ffa21d445286830d021e2c33a82fd23d21b923fec31912221bc64b291308ceb1e141b891190d7a3dd4493942a895b1a1433d878b12162b4454d840b226211c48cd86ad269d0f2605d81e906e2120405b93f7281624d4a15433983d202ec24080b706e24fdca0588cd28550cde1fc818d8276158a05dc1e9090202ec0c6821d07910bf625693c484472c8c1118b0e831b063405b8685090207a43c5832d05fa0c8c8c8810d030e0e7449a904f125a1e1433d85ad0f42249c49093391272241c376872724860e1c887418785724f940c342fd831a02ec05b8685066e0bf45b78ad916261bbc18c8339156216943428b450d82503433d878b0a520ecc8cd90c510810ce617e818d016e1a1419c85a58c9e4bea19cc2fd156202dc3428b4516b62b6419b8b1306322dbc360940d0cf6426c0358b3685fb0cdc0c680bb016e12040f4833908fa06bc3d086850cf61e2c17e86f10ffa0c645508b0b014a19d42d289c48ffb1a1437881af0f4219ec3c587fd014e19d486389c526c62734913852913a20ecc2b594308ffb1a1458586ef0d2614fc0358b2e8de306bc3d0867b0f162b4405386750b4a270a17ec5130d0a4f943c58b1926a224e45a587bf0a76497417e46758f0a19ec3c581b106de43bc09883530aca05ec9a7931286730cdc0c680b70672102c23e81af0cea2c3c37783190d2601ac9f146938f424d9233ac6c1035e1e84342867b0a6a0ea42e3831910ea21c442c883d00d64d6a205c1af0f4216b434287850cf62b5455f8ad1031614d437680ff070a029c1fc8f4f10ea21c41fd88590f762b5c28c812327210ce6342867b06710cde0c680bb016e1a140f4867b0f162db423e8b7516922aec0d7879d066e4f540bd840b06de275c2d2c5831cb64c4a205c0bb03d202dc5ba93d515ba24d4341868109024f943c987850f221e2c9fb827f06a617fc0e9818f033604c409e84ad0d5a275c98e85a524022d5219bc18d016e1a1455d8b6d08fa19ec3278643283a4e9a108c06b167506363c5833717de07a424080bb031a08441e4c27f04f20dec0d8880a866f063433d8993132a263c4c1897313021e642d6822386be088a0c6c0b70d061a040f4848127ca1e2c0c6832317de464415c8337067a4f3a19bd3f7119a17fa0c6c993017602dc342848103d249540c6898f285a25cc4ca93d502f60cdc1b790c712990cde9f2878527ee09fc1a986cf03a604c48e383c913350bf63219130831b49544c980b70d0a26544c7897313161b0429a8f75115621e4a1692f6830f2d1c45e9130817702dc342867b01fa041c0828187031a0bf419b80bb06324d445898b0516162c3c3cc85ad035e0e0c39484710a6a1bb496540bb816e041c0828187031a19ec07e80bb05f90ea63d0853512da3dd205dc6850cf6193ca0f80bb272d0ce60358b60866f19ec56c85ad0f4206bc56f934115a22b5443884710a6a171a17ecb6d16ea2b749dd92ef0f3a2ca455a8b5f162e0e0c39482ad0de2220c442880710220cdc17e418d820e063405b42238e520ce20c6c6850cf6193ca0f867483172b645688ad50a6a485a0c3c67b03d202dc3428481043a041408393e504f208cc3278067203624d49f0892c822b09fc0e98105020206649f2827b06a608cc16185fb203502de3be80b703d2061c63d81b511860454240818b101609e40e9818d036a1e4c3c8877d206a0484035931d089e12520c6c1e9016e06d4240818b022a202c10c8278822b0454a1190fd020a2c5418c811700d64f74985418b816e061c0f4900509024f9434941878efa0454a1180b7036a40140f4848127ca3b640c388b10316202c13d8279036a459c0b682190241062e3be90fd0cf6041c08292e7162a50bc2d8879914f240845968339164d061e87e811528463b6436080b7036a12040f4818703160dec13f827b1016041c08292e7162a0c640c686e3044506361c286ed0b621b043cc81b50efa19ec2e885650b1a29e4596915883170454a11818721fa3b643609005090207a42058b150632062c371818d04f2075410c8d7d1ec201ac1d484311e85063608a942321fa2c5418c80b703d212049f282330ffa0634136822384323cca0c6c233036a1df43c9879104fe0d0c0d4818d04451ff680291a883171df405b81b5200a07a424093e5206a17442c6818b04f2074c17d87d104321e4c3c89115024204e40359053015a12523e8c1990342022480d42fb8cce111c201418b816e06d480281e909024f94119911504321df480280b7036a07a424093e50466445481a87930f2209fc1a181170352113c11141879db20d9c4ea4115816e06d424081e90cf61e2c4b9811513060bec63d899506be1ca440b90fd284a25cc92a8b15055a0ce40c5818717764c5a17dc77d022a260c05b81b5090207a43c5894d1026230c4c48587102e25cc07090fd0d8a0d740939255162a1bbc97682ad10021ff43e88803219605fc17d48139306)) (q (ReplayFast.packedGroup 6 0x2cfc0a3c1ab011e0d740a341158f321b0408a85b30446061c29b8b1d26ba2c220c3c6ed0b661e6491d88ab114221749318b1d13e62c1208acb1f16164d745a0410d8d0a49544c18973130e26044c58985055a1bbc07f8537240a452474e40dd817606d405b8685090207a43c987910f1603741918105232204340c38023016a06a41a3833f04f503760c580b70176193c77b86850cf6037c08a8b61132e06342338115016e1a1405d8ef70c9e062c06f867b16c2265c0c680a70b661b043cc86830796037418c8b0915422c3c1da83870dda14dc2218841108621643bb85170e4e1274588924d0b1a1b8c7dd40dd822a1df405b868501763bdc327818b01be06d433d8b61132e063405385b30d821e6410888310ba242142b2858d01ba2c3c4e78b590dde22dc1b387270e99037629b8aa71612272459a9393070e03fc06e42118efa02dc34280bb1dee193c0c580df022a19ec5b08997031a1b0424081e917220844842836f0dc609fc10c8f5c84230e1c05385b30d821e643c2867b04222c3c4e786ef116e0d9c38788ab114221144298881237e1c9c1fc8b59027a22ec2b185650b1a12743a88f45082e13c2108c387014e16cc3cc87850cf61bb484d923b1612272445588a101fe06ac42e884511021eec28c91bf0e4e048c24e83f90ac62cd20c6c6c10f321e1433d8aa916162d0459783870dde0c6407f85b10a6e40f438782ab1156228442e88810a321c9c24e8edb1685045606f818b017602dc92a8114831702ec0f4848127ca0dc49fb827f04f6501c0e982330bf6259208ac64f1dee1a144ca8973130e26044c589850dde03fc29b8e9d25864d6206fc0b70176193c77b81b50d0a1df433d8b49132650a455d84670ba216cc3be867b156a2c5c5af8b3b10620e1c07f83b5210a163422189d716ce037642381ab234d02ee05b86850d0207a424093e50efa1e143c580bb022a0c8c0829191021a0aac17893f5096e42f417e833304224fac00f8cb522321d841ac80dd15722c945a289d303161f242d280de8317049c2b2925281bf1e1433d880f107a422c220833716c503763be878506461e2c8c893e5020a1a049fa810d04224fac00f8cb50ec2159488c8359058a1a145f790bd209e12dc15581e10f42062c96e887510e221cc3ff90a508fa20f440787f30f4206bc350806f0cf6037484580df031a14d429d8b5928322d320c6c67b101e422c3c2921707f20a140c689d0850b06bc047940e81bf272c5a193cb28322cfa06ec249138e2c8c4898aa5122e2c7c06e80a5050a46fc8cd822121b60ef41dd82790fde0e4c0e3800b0d86037c17942118bd208420c5c7a1217a1a049fa878b021a1a149f287850cf6242c56a818b042214d437683f927d606347b4433385fa1e2c08a8bef016e0414191919105e207a424080bb096e1a049fa810d0efa1e4c3c28791126a2db423e89d70422427c35791190ec20d6459484ad066601aca0e43338aca06bc047903885fb263c4c980b7022a04143c58bef0646464417890bd209e07a424080bb096e1a049fa810d0f261e143c8867b0f4225bc466898312e625344c583870422427c093835d0a6a1bb443e8a55131250644c642f1822a1e2c08280bb090207a41b88cef04fd08469f285e703aa4fcc13c4115816e1a1419c82f10b4a0ce41788b1315b2045405b8685017608440f484810c864f944969131164a0ab45a2831915721a0c340878b06662d6c08382fd16a21b142058b63096e274c0d5846e896f06c41ba857c88df0d7484591ff0ae1102e9e984b713a64e141ae80e110821ffc976433386720bc45898ad9022a02dc34280bb042207a4240864327ca24b48988b25055a2ac45a283190f0a48144048845237e0fe48e08b6328324e049f68b5113a60d640d5808f028d0bc619c847d03d212049f280b7022a0ce4108864308161e840d786850d061a0433d878b06660c644888aa116162c1489882f1161e041c17e8b0d0a76171c438883d10ca466c1d9852b093a12dc58885670a990bc605b8aa10d0a2c2c3d081af0cf614d4178806b16110cce0f4848127ca02dc08a83390422190c05d840b0f4206bc34286830d0219ec3c58333020e0bf4237853b277e149c2948aab167e44c425b83b3014a2d3c2b4931288df1a142df835906ea11bc5828b0d1cd22712237c7a1035e171c43a88a50dde1c3c36287bf167d0cce3d086850cf60ccc29a853b161e249c5918b41169a0e143779131279250642b293ab16b10cce3d081af0d0a171c43a8871107a19d41c380a506662444898925b28322242199c7a1035e171c43a88710b5a1a1423780ff06661eea237c7bf16810cce403867b0dde4c5c4408333123211bc5914675920e2ab4550846f88de44c2205c7a1035e16b434286830d0219ec3c5890b15922afc5688a9b081644c41c186ef08e2041c17e8ad30a76171c438883d1102466c39583b3242a2b5a2bec80b04f5084619c8115017602dc342877d03d22db423e8b49157616b40d78b29162e0e0c256857d16be03fc3ea885f232a08422becb17156a2ca456e80b70d0a2d2449a86830d0207a424093e50f0a1e2c083864322620bf45aa86750f9215f49e589d70a4e0dd435691188afb1e143be85650afa1d9c1ba89d68ceb1e1433d878b101e20f48cd83b30a5612dc3568b6722320d6490944ad824e) (ReplayFast.packedGroup 6 0x231421284211b892f7601d931d02ae414a5c6cb8d1c723eb426c8fe6971b321c27284cf1f4d0d2e082838b0f2a0c4c1a592f28097012c5c648a197ba16d42dd88a118970fdc24948a18b7622842db8c4b2156341a625c40d1a2922864508bdda4ce33a2450cbdd086234aa2edc60b18960cca2ecc0710baf176c2ec85d7111b409c11445db839a200c3ed85db000a08a2401c88d0399060e18c82ad0dde1ca43cc86c10306228438641839006203c0c14f458b8602cc0304eed826606cc2c8817490af219c42b46d38db61b4c2ff4eeb809203ea09dc03b01f504de09d8136972300e45c84edb8bea1b9a755c133036205ca74ec2170cb53a6e3bd90de960f07240198b069cd30dec2d5924c9cb704f439e83529ca3183c3734a5192b211fc5284e4f8c1e1b7a725ca550d5a1aa40d185269c7b06d48ee43c58efa1dec1e24137826e00a2719c7ab0c9a1e5444987349c6318949414dd18a4a148c0d0878b08b535f63d491ae9ae720043ca4d678336158a6b0c7310ac5357609e91988d871ea42c794270d851cd639a87390bfd3516342902a996701241d74cb18c461bec2ff4c7b8f4e1a7a5f4c551264217d425e4045808a2fa262fc04320512fde2c8930897cb092404e4bc782d62eca5ddc4fb22092ede27d8226904320841d34bb380722fa25c8c07d0051218e431882a971b18641d64b8380ee01f48154b81807e0fd410f806c96ff033401446a78dee437a159c6a705650abe30682ae96cf012c8164b658f5a44325b1c48708e62bb2107c03d00aa083a5a4c38b0df21e52561c087158501860308b4896c306d42e74b5d8c7e18cc2ff4b5980222f925a5c0130042026a100cffd04012d065a082ef05b237a25a4c631079d2d1e37f852896870d1490e4b419b9e0b6c72c4ad18d0e40fc568828e965b17b42f28658965346ec160433b8e5604ac8ce91f906752c8e3058c5e963f4d1481f4b199c7a385c20a8e20962f005c05581ff207d2c4635f9386961f09c404e4b0b8252494a582c6b50d621e5256bc6fb0f2a1ad42954ad581560a42568c0ab04892aee57986250a36018481f4ab98d0e2abe98a91e094f3189c0ff4a558d561aa43ca4a338e424eb24f9c73306ad275e3d58f3093ab32cc65881a88deb1bd437985fe93a704140da86f9227a0c9c090907124952026381880893a30c9c83f43c5878a43740d0845a83db1be40f649cf8c7219140ed49cd8f4a1d824e5c6f70a5122f645e8a2c938b4a844c4499b8732015c03390a8932f0f2c9f889658c5a1e524b1d31b0ca5245e9308b3c922750544c248c3a84625ca45ec9ff0542254245dc0f501de0e3489f81a9025e46b245bd25f005244fc02a82929163070414a48938026006c03648918a224b34285405b80b60f32443c033039e038e82580e2910b17bc3294883a6ee258c97c8a80910329ac9bc8b5290bf29d49538b7090b34d2456d485380da014402b845a908f0f4402d902a908301241d548178cd6100a40ac59f0ed1204e31a864103b52026088920f209e170c9b948078f0a1de434f48018c7e18cc0ed47ff820a0c4a3fec6370c86076a3fdc1b501db1eb481a40e7807e01b2001c0ed0006039a3f9c62507de195a3dfc18508811eee06180c11e091d464dc8a3106c6286a388c4ef08dd1c3e30190628de31e84a0646c38e62221a347c1b5118519d630392a88c571cd434746218e624e021dcc7030771170e318936c8b7f0dcc87c4517832a40da0dec1bd0ff50be62dd8bc685e7145c17c8b8d0a5a2e0a178c2f105e5112e22593028b6310ac2088d728a33426428c8423085610446c545a58b4a16b62d68423085635c22d6cd7508623ce22d2cf531e8210946bd457d8f42170a2b8c4111e6d0be628b853b05f1145e5be8b7f0a6a2de225bc4b70a2e36d41298ea48acf159c13482591c95159e6ae82551a89153633384028a8f094c23745198a32104c2128f948a3336542068daa895b419471784e5099638d2228c62908a24cb21fcc05507f10d1e25683471bb112b626b84ef1ba90a1614284ac8a2f12dc77544f18c42184c32b44b7896e09546b044b79a9609647274285850a394412c8d4c895b3bb46e082531d5d120621584111b4d11be3ec860d006e477a235c4cb1d55110e18d8a608817030c26c911c87f318ac0fe43939d4a105c74d434789b23aaa19cc6a50d990cde008854686671a8c36642fd9466118c51c42f98a622e02179ca3b147214d451b42f19ba214dc29f8a4c850b09548c6422384463eb47da84cd1f4d088e11184cb09c63fb2111cff309ae3f9a108c6b90e21063630290b68317439412f8db504ba43920c3cd7b08263d320bfd237097d051e71884d71c29045637782f8821b035c28740df845a04c41b7835481bb489c2d340bb896216aa05bc48103d21e2c05d81b501ba205c0f480b70d02120406e93f50176193c77b81b50d0a4f943be867b08d6190c06f810d132e045418c8b09160a24445508b0b161e11b41da8537014a1bb42218841107e21648528e9d0a2e03f40bf849d10164c1c13d814718f6230c4e28b0d0b0e4f2a0a3c6e3210a0dea08ac6830d0a0f2c0da877d0cf604545b08c7b118620c41d78b91070e02940c3818b161e2c8c4e781471699062e0c58b09161a27141da83a1011e36220c5ce33163a272415681ab2735061e58f8b0b1396))) (q (q (ReplayFast.packedGroup 6 0x13c2f08f05044e28062f785e70ca5178677f83910d4617823dbc27d24ce10c420f8f0115863b4c33184331e1220ac2d1816d0b4210ac78182fb0372094464289f71e0a0e5450087950ea6205c7868439088a180c3518eff0c3e013c2f0cf070bc214543db83c2940320ac3c187630c1e46da13ec4330862499c784882b0b4605b42d087a504fa1e0c38b876284fb10c4933841f1e0210cc7848c8504a220ac2158f0305f616843d2839b0f2a19ac204802104fa126a4fbcb05044d275628a8f0693a3155c40b49c78ab2055c2d1490d82fa27dc13c482b886210ac9338f0308663c2420f8f01098e141427d8f0d1e0a3c1c30186a3121a3bfc28a882b1d76270e10b8055109700ec036482b8c3e0e5420f843124ce3c0441584390192311c769482b883e10c49338f010c3e013c1e1882f10561fc4425833109423b4c2a28ac290df499c218841f1e0210ac781890d1dfe094464280c910de3b4c12c85d70cb2195c34e869b0f2a2d2485f86f722ba3bc475d828f04120a0c50045d780e2080c10b821d1d7639640278283005e175a486c4451c8d222e3f8833090ff140c4204823904611141d6800d001e4a341e74857888a0f3a40cc2ef0cc91fae356855109851c3e30786111e1919e616c82eb05de379a30ec61d05ae0ba477e461d9c160b446fb46198df227420a6c12706c6053213ec7a50d3635ca112c5e51db5079e0078039007a46220a2ca31055226520a1c41508363eb204fd0d70dc100060008d211a4605145ec809f04a220a42138d10800305145ec8143199205bc00041bd8a024eb20a2cd23028a30f41908389071a081433a87db000a0cc430c8c72828b348c0a18cc9013e0944190932716ce07741368bd9040631cc14192fd0fda1fa45eb8cf90856012c1f28d1080030e240a18cc906f61d7c6928d230c060ddc1248741013e0944190822504e631cc61e8663040a0a0c00086790d2e20a4688414382860d643c487810ece05140f38359013e09441c4838d1ff62f64691826b14b606f413e8619a522107c68141bd813e09440f38501221105160f381bd181a0b4c9458c948287079c0de8c0d06b2027c1288389032a06740a28ffb17b205c40a1836c828b06f46068359071206540ce8d2102ea05141b6c9c313b2271a0f3c1bd181a0e241c5838d1a4a0bb41b68c3d0066182c30c8c1f0fb61f843f2888f1a461d143878acd121a2b1c54f8d1b24f6325406086a5065e079a30cc3590f121e043b1436d9a4a0d643c487810ec606f460682ed06420e341b692b31a464ae4639436d837a30341ac8195033a314c5ec41bd813e09441b68c3d0c32454c1c4838b2422325430e8d2505aa0d643c48781037a348230ec09f0fd609421b6c09f04a21fac1b641e783ce31ca1b6cd2507120e2c9088c9505a20d643c487811a461d8c89d41bd8e8e1d9456f409f9a460e241c5809f1a4a06f46268c94837b027c69281a3034e06540ce81bd18e618741b68c3d0c2e010c6458cc910320b24814821913a92066645888b19910db630e808b037a31cc302839f038e00dc12a807510ae07443f0881910fe05040b4816b19923484197836c90ff06f430e808b073e071c03a8041013e349420b842d1a06348403e81e5250d215e30e808b073e071c03a81a3034e06540ce82cb023a275230ec43117b1129e002833185064bf20dec389071a06f2159c38906f5027e04f84d71a3613bc60680cd09d23484263843118b62f6204fc389071a027c63981bda522105c681409f813e10c420b842d17b2340c5e38d20813f10c460686630c0a0e7c1c7832117b201d43648043192a1a9406082db082e10b404f8d031a3606f43e0889710d61c3c0a08cc904e645b20dec1b90fee212443f82b3056a129c62c861f0c3a0cc48c588572325027e16d80c10d4a010c3318605071e0c840dc8423082e10b46888d031a4201f42a88405088a33e430f887f037a1f04197886b19920504139809e9a2b17bc2f386588e5716e48e142c7a3760b1a0c0c3fb0e5604ac8ce8d1510d206044218440866b049c19a4dbd8a224c842874d2b8c2a0ec25bfc03b16fd34562e291e50a9d341e23e90e08e27178c2f786e683070d7c0c1423f847e01fc3894ce999d2371c6cb84231b6d33ae21484271b29031606282b299d333a421284311fc533a67da842b1f4132f631d86470bfd03ae0758bbc990f108c6434ca582da09fa641c1c716823c3416b8e188217456c1d883e90bce042a635c42508623a92615c4cb09c636f25e6cf3d1eae13647004481a15a10ac2118d908827104c2408fc1083e36c2209cfdb1b82104c7e64ac18bda179432a4a978bc60f4252bc5ed0bca194a458c1c3116127f690785c3077127ee1c687af0d0e1e522b3c5671dce3a3c1298d9484a333a452b8ac107120e341288a97043e27ec4fe4a979856295c67586c919062b04190838b071a329417b82cb152d27ee52b8ceb0d92320c560838b071a27ec15689f884a333a467586c919062f3452b8ac118d609441c4838d04e6087465e832f13f933ae52b82510116339e97a827899af11149924a5799d60e241c6929119ae339c52b4ce98642081497a8c2a99cf0944137808b19d601d41c683892522335c20d8ce702d64ada128cceb071209448768a5919ae295e20f8bcc84a333ac6358ac104a20e3452b4c87873e) (ReplayFast.packedGroup 6 0x2d04312879525060e2412880750d4e286c93d8a19140e0ab42188c9a92af28bc4ab935293ff2c14261495787de255c68d8a2b12a2288423e87a113fe26e405293609a4b4a444604d23965a079a68dc3ef117a06d46914957917a015c1f7806d007a00ec01c81b11a0609fc1ac8375146234940b9813312ae34463d7916692af34444ac89570ad6346a688ca2b1a2235062b58a289a4b22f41f785651a3628ac0d88d238c4a34868ee932c9a372544688c1af14361ca45108a070a7e1b049064d0386de451a50ec62d0e064a0a4ddd05302e51f2e4dd87cb143933e67cd8fdd09de389a454c53f115133261b78343232e169a64ac43108323422645c62d0dee4a0a5a0c66d068a091a3fac6850fe9111e5a0844695b74cec9cf48258c1a2092387c70f15b5320e71d8dd705b237ca639c2a3145d2a1e3bc86ba92d725ac5438a92987b481c9d08c3c98b3179494f4c538aae035c8274c47882e3d1a61ec0c9051d30ce3d69180983f3a2c75484d91bad1f9617184e50fc9303601c837b04fd2f6636886d70bfd209601b8825074d2d9e736825f1ea51fbe7a887ef1e792bce5798a2e968b06c445d812095e72dc41548992959b064c0904acba3da2b2c70284e31c152b2e27284e71edd2b1e28c8ac5a40e032255fc2a914492ace1b38b2a953f14ec2968a4e93ef0dec13d49e39c32137c70a49d5985636e426b8dc2938f0864934494188ce25024e1d1450d9926a62158d54932f15442d3499195560a744c4490d8b56169c445c5510a1d21be00f80b4905f119c5a243c38bea0f0a40cc98f0a6a262a14fc29f10322aca415c92f0552232a40cc29d13211fc62338a428fdf108c7ad42b58d4a0ad23f6c40d082e3f6a3f5c687016d1fa613f807b04ed08ae1978c3304551f96306929c8e1f1c3c50347bb8dee149a3dbc31b157d1c8e0d7936e8e1f0aa44b945e1820a3a622ebc35904b609822abc703253513c61f9806c888f320c74843c3846241ca132c35f055a484c6a092048017002c218842b24ce0fdc781420189f21faa0dcc1a9023e0c3a087c409044e2b12005d2670862107c780842b1e06002c75d84331e12043c0dc86270116099410b8201002e021c0fe82910d3613c448642018862499c0058ebb00aa0802184c66b0aae1022100c43124ce002c75d841f1e02085c31381fd03fe0804113427d8c7e1bd2113cac3024a1012100c43124ce107c78084331e1210ac781810f00163aec0dc86271bd2094464285510aae15643dd8f050402111c113849b0d3a2d2432c86130e1e396426d8818844f189c1288c850b92172c3ca81a90612085c74c42018ab2155c31380c92742125424982910d3a172c1008795061206a20dccde903420164224849115e6154477f8f05092616342c88f070a4a145426789e3011e26a2005d2670862043c6f4802d08563c0c2198f09083e3c040dc8227010211242488407019215442f68ed30f763c1428d8071072a3bfc027800b0fde0cc2113c43124ce07841138eff009e09f42eb8ed3083e3c042198f090cde021c9908f051586155c97184390c3e40bc948824306a609b472c82050cea1f6c3da89d50785175e218842b24ce3c0c20f8f0104fa111c21c82271dfe013c30f83910372043c6f4802d04a232142198f0900e2178434e83310fde209c00583c3017e1eec28985510bad178603884310856499c781841f1e0209f42238439044e3bfc027861f072206e40878de9005a094464284331e120cc414187ef0fda209c00587e9078602fc3dd8bd70a2615441018209098a196c77887231609175e58284c484fb10c421592671e06089c77f827d083e3c040648ed300e2096402783910372043c6f4802d04a232142198f0906620a0c2eb87ef0fda196c00587e90f762f5c2a8820905f6205c85f8ef084fb499c218841f1e0203247698071009e0e440dc810f1bd200b42158f0304a232142198f090d360cc414187ef0fda002c3f487bb17ae154410182090806205c77890bf1659089e933843108563c0c1288c8508663c2420f8f01088a2bcc00b805f080a15640d485cb0bc1043e218926708563c0c20f8f011386089c087827d1dfe11145798017080912460408449080909f69338431044e3aec219843124ce3c242158f0304a23214783841f1e0220ac2e4810f05f627dc782851515863b4c13e84030bda124213ec04f0c3e10e41e1888b105d043e933843108563c0c2198f090b96172420f8f010aa2155c2ac810f089209f2087c43124ce3214128931b1e0a3c1c20f8f01021e3bfc28a827d0102101c248c5e510dd09f61288c8520a5043e98d899715e6146c08781a8844f499c2188ebb08563c0c1288c8508663c2420f8f01044e15142a885571e0a124413e90471e1a1a8c78384cd092610e42228eff0c3e013c28a8acb078509f6218926708663c2420f8f011d76089c2a88f050aae20ac4e3842b1e060944642827d0bc210e4222844907fe100477f861f009e27541e1882f0fe21f943db865b12c6080c30986751cb11ede93384311d7610cc784841f1e0240fc1988ed32522090c1a9836f06e216aa2f0c4310856499c2498f0289231a6c223849084fb0944642869d092211248294227837220ac218842b24ce3c0c2198f09083e3c0456185a11da6198c13e87b70d3a1d642488f0d087211143018eff0c3e)) (q (ReplayFast.packedGroup 6 0x23342eb892108ce1dac2b280a7035e4dec3cbc5d70b7a0e5c1cd808b1896146221bc837107620f443b8ca1088105462eb892107f61dac2b288cd035e16f42338181014e0e5c1cd81510a32124c47385c510e221cc41e88650f2e20e4220919d11ee10dc3ba8919012224e44568dab11be098c1b98d8091cf1e8432589348f2f175c49083fb107a2194220919d0eea2464456822d2812237a0a8c8cd035e16f42eb892108ce06040118015013602640a88c4b1e611dae2de85d71242060401180150736239c249814b0132073c494856907f6192c49a8fcb0a6a1dac49341518ad2175c49087970ef2171406f887102a22462473c8cd08ce008c00a839b248224a40e788df013236ca3e9c1cf12511e8e1ce853f0a6624d435389268be3038436387d2830324c446682a711ee239c47985d7124219f423980a7072e0e6c2f8892d092e06bc3d18947030224e42bf8519115f022c9bd41818bae24841ce8677115e24a448c85690301251e3d188cd035e11cc05388df0b022516047937a8be301ac2f485f1092a1fec32946c3919a008c00a839b23061b0c46f80991252023c9ef48eb8b22073a473c93105522332472c6eb0dda473c49345d78d22175a42dc9190e4e35744944631876a4654299885a8baf0e641cd80b308b90df6107892306fa0ac631885d7056223941cb839d11ad23962fd85e90dcd23861cc839b0d0a117246bcfe51f56135c7f8476b87320e744e04631873a14e429e852f12921a9c4a242b18f4e175c8e287670f0a0ac41cb863111ae0e8423c8f9c8c63073c4a383d5072e0e641cd839d09260e8422e8fa50342127c29589448baf073c2bc856f128d1736342845486fb083c49188eb0af223ac158c539072e0e847d5420f92460e64688820f24a2239a107c20f11c21ebc0118397002a0e641cd81b50ba6123404c88e507420ed46c48f87083a3e0a107c7af0b99073e099855c8373233447b8299120d052e1cb839b118102e6059876a8143049c0d687a10a6a4b6c43a887110e6229440790a52116052c16682db24750186193916e80570fbc94080b9071a348c3fa8061039e00ac3d58795037236e2015c02b07de02e40e789571a461fd410780611a7a0e34940805700da00e401e80a10326047c0d8903f203206e482c87950f4e27bc158837d04c10ac619e8260839f18b450e932d0223406490340a192ae01844f783ef250202e41c68d230fea018402b806d007a00e401589571a7a04449929207016606e48ee8ee10f2a1e5c3d38a2114562544518853f22e221c440780a11436175c394917481430e3469e8ee100ae01b401e81070fea083c940922f0686028473d402b817200ac6dc411198e62572015c3ef02220ac40e7802b22bd0ac61f786310c021962088c06112ae27bc1f780b91a7a406418a8d230fea0e349408a1d00c206e43ca87a7041e497c08880dd00ae0e6412d825d04be0ac46c38b4506f90ac618a9059067a361a0e7cd2307de1fd405c838d2502406450e806103721e543d382f501ba255c5f6811d216227bc12f825d038e175c7668d871ada0b5c06081cf0fb61fdc158832d06f12fb61f7806101ba255c0e38b8513dd2d060d8922e92af0fbc69187f51b8602e41c692812032287403081b90f2a1eac3cb89fb01ba0ecc5a082a314ce29d453881af12ad2d06986899312c226144c7853f202906e680c8a1d0fea083c33681b8869b35246a741b98fea083c69e838d250206e2107d0c91e8a0a420dccf452032044468d824506920d340dc40dd8072457a030c0dd07de02e46e18f451a461fd468d918f00c2015c036820f007200ec01f827f1182043c2228eab23b20dea06ec0b91a460fbc6e18f452032287403087f5231e34f41c6805700da083c01c827f16821a7c81591d90f5e0374770855917d9037608881b101b92d06107805700da00e413f8f4522c608c469e9019022228743fa918f16820e349408d150d3a1e543ab8d550e7d37167aa8ea705ba3dea6e1c0b91b73481c9924d738a7e14e45aa4d558aa6149a69ecc03240e30225a0c7f5168202cc9924b41a07e463c5a090189a4702e41f7865b0c4a4c94941920701661a448ae8aff231e2d0268dc00f22bd33267488f4305c638625f6c011001e057409f4b418d4e42f489e4835906a0bac30e4835906a376416a8dc8906b0b4c1768e6281bb03742d543e1906a0f824abc4831151227620488c08173255c05c829e8a2f14fc57a40b992ae015c1f7806d007a00fc01d80390056170c312928316820ee428b8b2d0cb2183c9a9827f04f222740f3869d065a0cf466484c70172346c1028e731caa2fb46e54d1b9bb63b0c5f68eb88173082c10492551a7a02e47224cc9932233a42d282091bbd22761f7805700da00e401e935304f209fc312851725064c943fa803f0d3e11142468d23113a0dc466488c0913b00f401c827f04f20d14691451787de22745a086252506041c3fa805700da00f401d803900224a041cc8c8b0c7e1a9c3d58e3326a62c1426181210a2e09e25a0c3ef0fea227402b806d26a618949419325007a00e400785c3250209fc13c8b4105f242fc2f281e7067a155c195489d92ae015c1f7806d007a00fc01c832104a24d4c102889d04f1255e02b83ef00da00f401f803b0072003c2e1928112ae322c30c88bd26a61eac3fa827f04f2) (q (ReplayFast.packedGroup 6 0x127c49340158b4603fc49c85fb004e17a41cb801506ea05b4427890b2046111a0c0c0ff223224e20a8c4c70aca0e6c1ce86bd0ea61d7c27a856301b63072011c8cd025624b40d981af029615940a680ff12721e9c00e89070bf6009c0a88023125247041fd938b107e20f448c886710e21ccc1b885c50b821d8c3b687a1115a24d446f86d90b7e248c16186f90301008e07f8939036606bc2b2801d004e008c2fb839707360e746ae86770b26091c48c88df1246023c13d827906b21d7c98f84ad281d054600e81b88257052c07f8939087a04ac490414b8296053607f89390f4e233401180150132026c1ba814d1246167c3b3873312320e0c49681b301fe24e42cf839b0c4224a400e89070ad24e2c49088e10336064c90d414d873603fc49c862112520dd40a0808b003a241c052814d0b3a24b40d781b302a224840e785d7091624720e7c01d120e02941cd80ff12721884494814106ea05342ce892d035e06cc2b787a31ff105462b791c107f620fc41e843710ce21c421a85c50b82132c3b6854a829b15bc26380ff12721e9c00e8907041e0df43b3892d123a1ccc0d9861d1232122c9c5892081ff073c07f88cd003a241c0a68741054224c414e88f30c9a4fa207fc151125a03fc46f85650ad61f4a0e7c151125a23340d9c45f090e11c449885d7124105360a8892d0f3a03fc46f814d003a241c10689230366073c49488cd035e0a842e2893110e221cc41e889b0e9a0d64158891d238218742458920836708340a8892d0f3a05343a0839b073a23340d785c510e6226c3a681b30b410836466820d01fe237c21f8673126216544948151125a1e740a6801d120e0e641cd81af0b8a21c4439883d113647043a6892106b2238434284550336064c245891d0f4615740b885051f2515760a8892d003a241c3ce81af014a22ba21fc151125a1e7400e89070296022c46680a5035e4dea0c0c52d03010836106893102a210fc22f85d7271110fe0a8892d0afe0834498879d01fe237c0a6801d120e15740e789290c3a10fc4388873107a226c8e0874f12420d6424588e1123a066c0c9921b06f918761cd85d7248224822ebc399073617322aec74102a215742a285a101fe237c21f80f70bad10fe0a8892d0afe1e7421f85c48baf0544496857f0f3a05341cb839d10e6226c835874a8abb0544496857f029a0e6c1ce89291aba24642ae883922ad15760a8892d087f06bc46641b39aba20e448c415181fe237c4758929036610fc2cd89230aba10f449083fb0baa05422aec0ff11be10fc2cd89310ce6248c3a085fb0bd20e5c1ce86e7044510fe07f88df1a2224c433980ff11be23ac4948573003a0e6c7e883fb124210f4802414d87360e74394885a81ff03fc49681ad0f3a162c0a0874100460e5c00a839b073a233404c847d118217142d388731aba42940a6891881ff05040118397002a0e6c106893101fe026428c40ff803a241c21e89210152162c0a08023002a0e6c1ce845f119a02640d5808f087e0fec4948d5d01fe246221ec39907361a142468454841b0074800415192420e5c1cc839b073a054448e4181a77e249a07ec6790c39037e18281fe8123105c7e1401d803a1a1c0c0401d8bae248446685fb004e17a400a839b073a0604233801d125a03f448c8d5d12520fec21e843f011e024446f88f70366037c1b78131045a340c3c1834f051e09d4106902923560b0a21ec5d71242060400e892d01fa246421e839d0736357449483fb119a119c0118397002a0e6404d8099231e166c06f81a112461e0c2958927093e3e3c7df83a1091e247221fc39707320e6c6d18d991b16123c48e83d91b4d10f60a5838380460054688809881fb007449685d71242060407e83831272233423386c3087a237c3d79085041d10f6247891d0f5e23340118397002a050404780991b361a3c491438381fa007449688cd0bae24840c08023002a0e6c3948d1111be02640d5808f0b160d8c0a68da90f920fec40791750aba24a207ec01d125a23342eb892103020e5c1cc839b073a04ac49c80fd0356237c475859b275224a4491891d07f605461d08f83076a2704493412b919a119c0118397002a0e6c361859d0b1e166424788df013224a4491891d011e0fec1d08d8a81fb15942eb892108ce029c07e88df011e03fe3e7814c81fb15941c187af0bae248423380a70b660e641ce88eb12520fec8ce812b10d221b43ea884301fa10fc798848f123a14941da8926803b23342eb892108ce17ec2f4839707320e6c1ce81af0ed615940a889291aba24643b880ff12721e7439485c510e6429444d8797087a007449a814d11be165449186df0d7e1d2c20b8f8a829b023c0a6401d8302007400a864b0c9a01b23cbc76b0aca23342eb892108ce06bc07f89390f3a1714438839d073605444948d5d1232060405385b32862498c3cb8935106e249c1da864b123920e61af890a906f1bac9df47978732239207fc39d073605444948d5d12320e0c2db876b0aca23340d785d71242119c0c080a70b660e343d386770e62164c46f87951246023c09380ff126a1e849bd40ff96921bdc48889270a5a03fc88585c08ee30544494876b0aca23340d785d71242119c0538023002a0e6c1ce84370f2e10d441b87710f3a110449c883d0cee164c4388099124617042658da4906f) (ReplayFast.packedGroup 6 0x213c46581cf123e23d449585b30cfe0dbc1ba8915126e2424394879d0042243c0c1864d126500861a88387038a07042ab820d124a24cc29a86ed221e1c8a009c85115aa048c3de81bf0bd600842fc81c300261e8c04b854f091e101c1d6824f0c9a23e448188c1029a166429e88fc8a9f1ebc0df81c3096e05f434f437f839e232a091cad50245073e1a8829d11e1048e48481230bd617f4370864d0f79048e0e281bf0bd600842fc80130246423c24784070e920eb446081bf038a048c847848f0e920a640e785a90bb24f941bf41cf838a06fc84785cb002617ac1d685fd004a143c2c684c5020e197444941238f5e16d4012801b0be6004c07d81b527521d241e785d10aca163427d88c913820d44052801b0be60f3c06d8021050202d414c83590246238c40d81ce82470a641ac835111a647049c5883f214a219c44d8123161623ba091c3fb05320d640e281c30e4e0df42a790e911ba048c476838906ae40cc05e48d3838a06fc49e88e91286023c1da8d691a8e0b646d048c986a2232446888db11a647341be4ad5943a21449f287af275e0a6255fc2e515b928760df81c31696093c47a49fb95ca2b9c2968ae2896712cc079850a93e7017c98049e18c8a18e42ff49cf91c205ca4b2c90502e5258e043866f04852576204866b0ecd255e1628eee92933a0416d8e56928f02c40144945835e3f3a49cc35703520a1c8a645f18e5217c249ac095012619f2498c21b217124be31f861d0e6a04fa496c4fb21f524a61ba8178924f189c0e0860f0e3a411c52a866d0bfd18a63148964924712d435780d8802b00545a24921802a2f6248ec015241109f600a827c878700541e14919802a2dfa488c01519791b4e00a86d2921700545c84735802a1cd2483c015196104de00a8136916f005445b4905802a47423fec0150ff923fe00a89ce9003005440046f5802a1bd245dc0151175204e00a881291ef00545ae47d1802a1f42479c01525c923ae00a910091cf00548d640f1802a03c2472c01521c5238600a91ee91bf005488a48cd802a44c245cc01520e5225600a90c083b700540ed479b802a40723a5c015203519f600a901e8053005401445ff802a17fa21bc573086d0f1624483c5284110de33e86730f361c9c21b88b90e95153644a8d50844f0324113854d15a922f635a8553098922c600a90470cda1b4a457c25d04be365244ac25d04be371a2fdc6a50bf5216e363857b0e9917de2f3885a89bf137c2fb437d8ae60df218dc6ef063520d61ac883489e300fc278487788be321a438c5b91c9521b639893c0855f00dc15745638a66158a192c5fd064904ae01b812a904716d44fd455d80f615721f2c3e5104521a600a828106a244fa42dc5ef2729062629b8188864b1bf4846429986a20a64192485186a2232c150892e8f9f0c8c3e7484f86a20a6614c88ca90571ebc8d747718f5e4212192c77111e908360e281c1064a08323eac1330b2a45e22f8c1270be11ef600d80130f791f3e0e281c1225d1e4608389ca86a3232c41588f1120a497c3c58351121e24143e7884f0386070414681a124be1e143c8877d21921f541c685eb264a01ac48d89630c62272c492484f8faa247a3e7c7cf125520ee0e081c3219120ae48281c10386432441548398a76403a41bc9f306ed0b3672e8e6d059a374a40dc8d1011e238a407c46508fe23423eac0b30d2222c23e9c3ed0a511f3e48281c324be1f3c3a481bf0fa51f3e3be9167037e070c3e787d3849e4f940be47cf837e070c94a8b4a8f7f2e2473f47bda75201b23d1c74927c91e5e7c08e7d05b23bea3b8c1bf038609da2ecc13d0bb11db63b684cb099e37ea3b6cf571bfe139479d410b807e042a3b5c7a11d191d3e34893a08e7b189c10b91028d8701f482e468fa26a4b422bbcb8f13c215dc5c340e5806a039233cc2ef112a00cc07144ad806a030c072c0e5074d008e7179065095a008a33bc52f0299187600a87370e762d722fdc2d9164517de27184cd1f49132626f84dd09923ea21b1c36315bd17a60d681ab131d17660e281c30e7a0d5a2ebc1ad0b0211f44a2429f853e22f22e0c015034202b40588b7f024116765a98abf131115b630483a68ac719fc47f455d84e22d0a295c7850ec913d637c8310811b02346dd44f38e660dc488c449f9faa36b47cb841f1b2d10fe7b58f771eda10547bf443d9c5a135c707431b86364cfa1aec7a90d1d02861ae856d014110de422881b08ca0fec3df917a87fb0ff43d944359fee38542678fa4873b1324708439b836205c41ccc19902410e5e1ec8d9e870730ac6c784cd1b2d0df61fd90d485630c9c37c924a841f27546c8420d8df20c320f5c131069d073e0a781ab0f9d050e0a18f9083733eac7e584171fdd06ce17582e91c75053691a814d1f22107c6c841818b4e35741bd414d882e05320a8c02f0bb105362188da68297143c3af850a825718340e640ffa0ee0e9a05ec7830ef21c92013c61f03d5008e71d84d91fd100763c18762802b007480280ff1272007448388cd014a05340a58565025624b40d781b30046248447085d70916066c0c981a1123a1e8c2e088770f7a009c00a89230b3e237c04780bc804f0e6c1ce8d60802b03fc49c892d0f4615940d981af0b8221d442883a102a2131c1cc839d1252168c00a81710302036c3c184f30a56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ec08e80db181e03fc2dd884f0a2a4c9460040db833e03fc2dd80db085206f499292670a1e0e9c28a8cff05de30c21d3c0ff033e10a426782ab8b722d320dec0ff1a4e0bbc61f40ff837a03fc20788a10ebe04ec155837f138e30820dec3a7006603fc20788a10ebe32e409d923d055616ec390860f14660dfc0de86e1098e324c64b88c925a61a84306821f264a34543e783d509490e9e07f840f11421d7c65c813b05560dfc5f840ffa5ea03fc4498c3e81ff207c2a0840f11424bd41d388cb0a02131c2dd9325033e233c01982e9198e330c65f83d90782183407f48cf987630c46228c2d07b20f04302803501fd207e09d92f5074e320417f8c5118350e9e2a0840f1142232c2808505098e16ec992813b25ea067c1558be7181e30046058bf117fa0f6401b860d074e207c3da83c105fe2faa465c5410c1e04ec39092f50556474c640811d17e1224e2a0840f1142224c2828ccb05d2303a449c60f02761c8415591d3192d208620788a10a0233922a0d2f50a82312466982e90f0e305a2a0c82125ea30a4177854090434bd417582ed0f0e2f9a17fc2150c4e0bfa3c3c11d0275107610a8bc0833f103c450849d247a30bc427413b8276067c65d841d19460bac467441d8276067c65d82ab18fa103c45092f5184a0bbc5fa80cb02da107465385031dd5107609d8cb70f0e04ec65b85b70b7642ac20e478788622f2220ec4171951067e0d281970242183c09d82ab18fa1abc0e2840f11421e1c0d2819f0f1a32e480990710a0a0c441aa91d30dce189c490823b042e1b32155c13b05560b5416982d11042107446748219196305a20ec9c7023a2f9a155c2ab0276208416d841d194632044e38cd2883b2084956841d1041218e20790491141107697a82d701b60aac20788a1083a1d7c51987210c1e14043708c2d10c62efc10f8d1507ee109461b4863881e22843af85b50b6e05bc2d34821855604ec20788a10a82218c5fa92f5083a2f9c91e875f14661c843078c0f1816131c28086e117fa00dc30682ab0b76087c9928d1511260f5441048638276218c08e88cfa5ea3092465ccbb0bb23122410c82125a9218e16c840f114232e409d90b28a832fe409d811d194509ae54f8a5282774bd41358315034a065c307812104d604ec1018315081e22843c381a5033e1e34469850519724f1c18783110d5e474c83886270bfe1b3411d835484d7218c18a813b063a1e343bf840f11421c944688c2f040606942dc901716be0c440f0820b18761454828413b84d6218c20788a1119e31241708c2902da15048288c2f1876232c06583150efe16e43c688d10e4a1454384813b149e140c61683d92591233e1358863081e228461785410b720b9468f8c6520f6234428a8217144d232e46588cf193d09ae18a81a5032e4a8c2a083150f1a069446a83110c4e4f1c307830f0d5e17fc20788a1247a1e1c2dc819f11b230fc61d8be720a2141465c80cb20e214546148c5b06aa31145df823504d6085c4fa48d98b7216ec18a878d034a23541889141061e1abc20788a1032e0b7446c88db1ca2141409048db881e228491e85b90ebe332c6618cc70a2a289a46cc3150f1a069446a82170621235618a81a5032e234c09045418a820c540d281970241218e4318c4905ce2f9a431c2e305ca305a2a0c3150f1a06940f0831111a6234418a878d034a078418888d31196103c4508c2f11aa30ec6248c21099a0b8438480cb185205b42a0803b185a140c07d45418b764c9461883d90782218c2a048d5881e228417282dd193e334c065921102da0cf463c824b0276103c45084c70a0633c441283d507b24a0467f48d3862a103c4509013197249c461082c91851234669382e5187d031665381a50f1a0c3c642873d21e603121e9c5b90b760f4a467c2e51841232e16782cb18910f4e31283d29193321416b8bfc912f189c32b489398020b5c64443c18a2a0f02428c5b50b7625f2427c5b70b721074609842918150ce630582d90671206e66c8cc518d9203e2388b3e8fef14dc5d047cf992614546444723802e01b2214cd1f05de30ea20ec41d182e2f9c16c8bf0883b4b5c64f82d71891103e20785bb0b6e10a420192670e46342a207c5bb0b6e10a4201841b082a103c20e931919d9103e2dd85b70852100c20a841b081e0fc467647bd801a4b3a3d1c6a30d4a1d266708c41190910a6214841d081e20a43918d0b082a33b2391c42d08363362207c40f084e106c680440f9a16103c68b441d8e462f8420e8d0a8e4710cc20d8bd2885317942db85bb21561014391800f075a10a4213843307e22f52214c72317c210a41f88d168e471c8c6768433179d1c8e216842f17c11b3630c8627230d17f632185f9919a1a7a2f9c083023e26c22f5c5c3241d1766309893084571a9430187450cc61b3444b80050fee08aa2d9c0ad016203c22a7c60d006e135c4e1437f8c1e1c84962401392120dfc428864d00d624cc46587cf121e1bbc428854f002616cc71e892a8b674cfc48d454f90a207140e083150c9a44bc4878319126508361778de4839f1bdc3924123836245e407b83988027073c09180131282073c009820d039e004c2338479275224ea106c46708fa24fa0e7c8d102462364009846308c223549d488ce8247203c009402189561492009ca1d0f462144009829906a2) (ReplayFast.packedGroup 6 0x4aec0e44909a39e22c2481c2e305ce3ac247ec77b0f161a7a47cc3c30bfd13d608284f491eb43f49738537122523c617182e71d4d13d627a83110c46194a477c29d153523b63c485608c17182c0198c1091d34ff45eb40c5818a2b72471c6d301fd238604280810a8511a6234897a91bb0bbc70348db85de3df246cc40f058509a683f86190c46196212cc0190036005c319892e84ab096412a8d9f04a63ba212ac25504d2357a46ac29d1559234e1c4861d036d234685e917718250316062853f0a6e2bea467c1b70ec20aca465cc8305de0b5c79348c991920b8c1658dee919337f416b8ef2917f0b5c1718ef49177389c75082d71e3509666a38e9704b23932458d3b3150629f429a8a7e91430ff40144899827204d401448958e4a1bcc16148939dbe11b42418a428e7314848f545538082044c08c86030aa602640a983ba8213042406c46cd871604140d4468b864e1be43d287250c7219143288921071e1a2c36640fd81fa25246e643ff87fe1ce46b3845c910b0cf485e45538026180c02088e7013114763d4919e889714742a98555036e1fe4225486b836a218e083812090c321a414a405d80ba01640d4485180720924999456d89de21ac867856c909f334416c8c7e828f051c4278e3509d23842427c4d109a638620a3c1471c7d21360598bfe904f020c0d4471185de1c42410c28927f51aa636f88210d521aac34d869d036d208644286de903f1404919481ba02e281a016c02d12711fe601689f28f9f00b44934629805a18a22f9c02d0be51f0601689ce8f6700b445847a3805a2ca23cac02d15b51e3601689ba8f0f00b44ff477f805a2d0200ac02d002908fe016823e858f00b4163434b805a0d2a3a4c02d17b905fe016817e8d9700b456b46b1805a4bc2350c02d117519960168b1e8c0700b499d45bb805a2c122dcc02d14a916de01691648b6b00b45a44547805a4c722a1c02d20a5128e016931a887700b45f9440f805a46ea205c02d245d0ff6016923687a700b447043bd805a46f21ddc02d21e90e9e01688be872b00b487f4391805a42fa1c7c02d11290aae016904684d700b484441bb805a40ca063c02d018d06de0168794835300b40d441a584d6292a0cfc1b1260a048209dc29d131503fe37a872481b700b433488b080e717bc35883131ee6461a016c02d00e6108c2128be1081a4154685407380e6036c1fb8d1281b701cc8688d1280e7036c07f80730a2a343c07f802d07b2103c450923d185e310468c8c8f071e301a07fc5bb264a33dc06dc5bb07ee16d42494073833e00b41ec807301b60fdc603840b0c0a345a06dc02d07b2036c2dc8ae480e700b41ec813b00e6036c2dc82ab15ca047403583f7195a34043848cc520aa34648a880fe833f00b41ec80db0b722b940358979141e0aa43258afc832f015410b918481ff00b406d80ff186e2f542a38c708277036c2dc85bb15d503fe016839f081e22841d384cb247a343a039c0db0b7216dc1fd8af8805b499c672807301b61dfc2dc878d0b7600b41ea8c0919aa067c97a85330a7e30b456e872506520c9c507873d040a3152074c5ef0bce195a062cae70a6a2b92016c02d01b62b3a016c065005a0f4c66a402d81d201ac0628073074e33c43d180db005a150c43088990d96180430590c2805b00b403983a719e2036c3848ca7023a0fdc2878bfd19ba127421d874919b2030482a8ced179e199497a8c2c81d3031406d85b50b762bb2062c0c50c960fdc66e80db0b6a16ec231885116c625da062c5b50b760fdc66e89ad0a6a26ca016c073074e036c2dc85bb264a33540168cdd07ee0e4457885b50b7614cc1da8b9280e314cc5d1402d8b764c940168073074e33c43bf878d194e1c9438489aa805b01cc6788cd5074e031421d8cd919da180c82a8bcf198a31b40388663037616d42dc811d17fa00b40748b97174103a666a813b00e633c43d1851507760ef47598748818b036c2dd8ae880e7103c45081a50b6a065c2db886300e62f3c06281210a0a4aba062c86319ca04745fe8c27138e30b406d840f114248f467080c325621f044248033036e01cc5e7905519b20e542dc85bb264a183c3908cd50a2a4b542518c8523a62bac07f83fc80e7103c450923d10c63384062850517fa030c01684c700e60e5406d81a5032e048407489c70f8230b442481b70f6603fe0268821098e103c450923d10c633842dd932519aa4b5402780fe818b103c450923d10c6338406d81a50b6a16e43c685bb19ca1a845fe93250c1e335428a878723a60474062830f190a329c3fc873d104e213462a92d507820bdc29c8b1a8f0f218c672840f114248f467085bb264a335428a80db0b6a16e457d878715e214e44fd47878c960fdc5d68cdc8d43036c4318ce5184e16e420788a1247a33842dd932519aa1454578407380e601c440d454f8d46153a205c0db081e22842058d0f247a310468c838f191d150629d853115f5129657a853515e110a62f38654874f103c4508c27074e33c460b84cb185e347a1d3cc27081e228427184cd17fa30bc670439181b62b8a1c7c60922850aae06d8adc837b17bc372419f81b616d42dc85bb15da0ed457d413b871e0e4466a40dba5ea036a07fcc85083a315206dc13b01b603fc08e8c0e81ff06f406d819f01fe1e1c4278c17099a499c28782aa837b)) (q (ReplayFast.packedGroup 6 0x68456640a3871a01a408f88690cc9025e04b80a31a8507a60d083030525025e0518013049609249a9838d0d0e07a404b825d8c7e1eac319871b071e234c1bc4097935a092412580a326a607a404b824f0c961eac3198687071a097481f87cf0e4a1be4881425d83260684057884b0241025e3439315113e192c1c6873b012e15748b141e9814609249a989ad0026097480a81e927521efc2b08687207e02ac015806907ee0a9c5d541e9935a097480a824f03d2028c28d824926a60e341258b2d12760e5c29f82a30f5e06d481a848d0cca032455d80ab1686128c32c8611115e0d341ec825f1c9109760f480a304924d4c343838d0496216431a825d06064d2c347881d083a00e4403869f20d21e9c016837890b30924051935303d22cb439d9163207e4b84181877f17c91cee057854d807201b21cbc08326a907a64d682490496028c9a981e9170a146c80a83970e121534307913327521efc2b0c02b241e1cf228dcc7313250e5e124824b014626b49a981e9202a0e340099357207e064c0d080ab015e04840158919007627042db93a90f7d07a6343931503d1025e01c8096854f1dec34f40c1a43e40fa051c3970146085c90340a3854e26b405186510182158424a87fa854f0924125839701460ca410b8d3f03d300e458f40a3854e030412480a310be06d40f483970026092c28d821b042a0a4c42c81a1015602bc32e88e701e20e0444087a90d8a1744519854c8a370a9c06082490146217c0da8397261a40545c287090a9a183c035885f03d2004c44186530a7a189c44082930156237a153c0a3036a09240f483970026092c98a889f0cba019c3a540a3849207a41cb80c10146086c10a82930326068405580af0a36217c15380c10026092480a865d0a7603c4440451b872e09240f480a3042a0a4c05581a10326092c44f865c86171c0418940a3935a0e5c06080a3042e01ac903856081470304153824910be26b40f483970026022c10b803900d60a4c903828f1106295c0518499171621ec185925516cd0e5e81280c1843e092498680c1042e40fc05591e10c9e481c31b851b0342064c32681e90e56004c80a865d11be24644e0883084bb478c86440c1849219340f4864f01824c34127896327061cec3d7869f091a499c99288af069a097c12e839720291cee12480c1261a19343278b1320290cb633885fe8183092c124873b0d3a4d0c0608b0b0c9a4d7c3279383274a14fc9b540c18e761a74125824926861cec34e82490c9a07a452c824b189e0cf4196807b113e2c2c9af864f2706080c9d2853f17ca05bc1b98b7d01811cee326864f270609240f4869f0f5e4e943d3864304062c2c39d847526d11cee125935f27064e9429f824900f64a3c627889f0bea0cb419e8be502de1b84060455d8aba0e4205dc0bb0b4d1cde39d873713c118268999244831b1824306818d1d6d2dfe1ab873714a92df630785b90dc1030646580c096c727ec71f4b5d80fa11725a9c5b90b76143a5a5c4151f992d263c5877d0e492d1648c807507f92d0639b873b12212a763128b46938f0e240db88b784d622da305c78f034614a215ac671120d03064e382b51fe63abc792860b01822a7215ac25f1cbe3ac415a8eac9617092c32190d88d4b1e0c58542b581821a94820903105692ca674583d71d292c7e44f8096963733ec20a8cf296274e0c9af853f27492bee3368afa961719c43804b05819e236257dc34504812be659e8af1959e1b0459d47f98ff20f42347c00d20d201720d2c68f0349292e3ab8a4a95d71c040db4ae98f060d0418742a394560a8c4c74ae5871a0a3c148805915a92b6e02c81fe8e57005c39542db9ce6395416d8dca95af029c2eb4ad5872a07fa0d6c1ad0356256254fc4eb028d13be0a384ef224122de39b85fe8e57003445b46ff8e561bfc2ff4185830a175a48ac91516d91a4e37783190d252a6e78582d71c2d232e64188cb276a3ac253ec1af128a1dcc5fd4a558e7617fa529c0432665293e1fe90f694971d740db4a43a802388250ecd311a72105c69949ff89de13b47d549fb89ca139c2708fb293eb18a41e747018e021bf42ff49f385020d441c68239068621422b0c4991716062a09bc735026e15824e1c47b1385273e33581b6938f38e412f8dd6938711f44d242a7854e2daa457c8af1d3d26ee3d685d293671cac88947198e321c7c0db49b182f627023c6c1b10f190a9e153898e8497092c4d6c249261926ae903849292fb2c2418c8b3a92f7193434c47398ffa1d9a02fc05f0e7125e603f80b492ef2df49fc89da86170a4c48e81a100fe0c2c1224949819214624a1d0f71719037e31780de90a31d2c0d4479b8f4a1d8a130c1ff120a1e6c0d4424b84c2214412548b7803222da4a0c19b032605d23dfc7bf054628ac40cca2f0a6a289a3dfc819132509360b2815b0351092e125824d0f7d24fe4788dd284c3092c130493d930a096e23e8b368497096c12f824b1dba09744288d86927728841518984927306c477049379e660bbc6fc42bd857a17fa46ec8dd1ef5098e37a838e849b09341318e529267047c08b81a8926301ac9a945f380fe17ca173c2e71d0124be301809a925724140d449278336068406c492583b61d8206dc0db0da5025e00980970f871d2c3e1491f80c606c448dc90502e9245618c8b12921f) (ReplayFast.packedGroup 6 0x26ca600cf3f08363cda5c4c603013110ce7a08f3f086635c258fcb8914412a7654e85ff120e2c7a5fec5b91c9d291633782788ccb29143324bfb813201f411b867093f7010c89148478d0e24722a0c8471811129656e854109491fc698887f112b11f7e3ef81cc8ae327ec7a085711e7121fe43f85d08887110c4f74bf9883e3d1a5fac34d093e053455fc709157d2fce2828b510555293630883b08e7f19b439f4a4982d6027202fc05f08b91ece0e187b2948b2914526852f14912916299853914891fe631287f89427284c52d47b38f662dba252c4a515b92fc622d8bed816246125f5c4a30bfd2f9e3488be692a7254c23e8a3897cf02cc14a430d8e020c325f2c6690cda0aaa5cdc2eb1e5d2dbe38e8717071e16e47284b518d561d4c728462fa09e406429185250c5e3a6249bc9371cc91c7e27682c48ab7156c28644e1884a3db21b3cb3d06ce272221ac4e714390e767fb843509c20e7238cc71f0b721c6226ec4dd13c52c9659e8b370ad62cd21afcb2506be2dba4c4cef905ae381a46ec2eb26f9231646e8e7890ef231443b8988905f11fc5cd4463905e11f42318986905f20bc4c7498999d63ec42158d92901f26244078b508e331cfc38c4bdd97ba3a4241ac8351edd2f7674584cd1d1120d627184cd1ecd03f641a80fc97b339d45ec419183320642585c16702ba06a2521c51117ba143a3ecc2e90fb11a960b18159035113be3c586a489db033c58544d595fe40fc9a9414789de051c27684d4867f0cfc0ae837a916722cc4654a1d943a290c20f84311c19216613c885904fd2f8633384028f9f143c2888dbd0aa2336a069d3ff0d5e034c06787cf05812f762aa84c497b7199c2044a5d84f229725ecce8718d6352a5eac2a70d5e2322445c88b0a21273e9ec85b88ccf199c4e74a5194a211f423d895a95ab16d456a4859845a0dea086c0cb021912fe25f80229017115c22a922d0326068440540bb8176143a2fbc8590bee16725d2cb47058917ee5d28ddd0bf62f525d2c03717492f566a9800b1d792f4e30586fe95d70e2c5754bcfa45a25225e4cc3d17452f063d68496822304449164bbfa1ee008a571c23115c52eb609290ed0171195e2f685e50cad2eae154898e974b00bc0198d3097472b0c72d9290885317bc21444d189a23fa25d0c8f308b52c1691588ea95c707dc2ff4a538a22143c2c684c490b3131c42c48d39d1610c47574191832205c2345c7ab11a517c61c5868a84570b5411544d986be17c2256c4d90959216e3ce885a8b83064c2e04253a75234820a8c25302a11a860d886a093ff139c4ff46b983462c122b0c2170ac115b601a856c80e71ae403944b38b2a12ca48ed25f12390f0e2f283c2907720ec3fe45f78bea17da45cc0131171283e5718a0e8d1309bc52943ff8d120ffa157c097055d2e4e1f78e30872b07841ca499b8362266a454c7a1115105f604b817c96c70ba41758e02890312047d68dc1084a3f6a4fdc9fb0846311a4fdcf4d081a3d4a15ec029026b04d415e44dd89ba2d8a4f1cb9313f6278a5cbc1b122361f0a5c9cfab1f5e13b4709432d80260cb25c8c07f0106150a5b1c4e316c5109e7d68f9b084e3eaa5c7c99114492e369448278854f0a9c92b4b89930a0a745534b8780720264391c00f0e451a3e3478ea0946b1abc51a4b8585d60b547304b678de21e745ba46098c12196254fc279168e091a26ac4d5153e3ea25a3c279067a09fa594c371217a052a58fc5bb0a4d2c4e1b8824686ab105c7a542bd85320af41aa4b0b81a606a21edc3db16163a841658f1a96171c141658f1107ae3c1a1edc3db0d1e0b2c78183d91e1d0f6e38283dd07b60b2c77f4ae384120c82566cacd085a10bc5ef4acd9a5210c45ed47f78fee2e9255dc7ab0e49283e50783208273007c09c926e956728bc50c8a1b1462060c5034a95820e4722365c107239e1e3c365470d8f321b043864a91a5ea09fa547c3d919812a366b98b3b0a762cc2545c08b263201d215ec235057a0d4a1b1c363159127664ec8ab28cfb19f4293432d919a0cb2544c29910021c8488c44efa24213bc89b814680e314e429f807095071ff40db46ff8dfe06da53dc801072128de3d38766946b1ab406c48b391660f642234a13863a29d2507c205184502160428404940719042ff49f986821ac24d6c5b918c5220644089ad14fe14f454a49ad8a7214ec54148ed8f0a1d9a457cf791b0610c47b242b58f060ad2296c8af0a5a2a542988a8e8a5b23b42968a90915f2a344578a8a927f108c2158d7e906f20dc1c0493b80462972221c44314e923c63ef81d0913f4f6c44f41fb83c207ec1cac321072923b629d88af8a6a2a2244fd3c91199220653d8a8d0a7e2a2a2f5c5eb0aad21ee0ce88ec90b3130401140eb81d601d2425c2c326511b2e3658b470bfd0fe634383f890371bd446947cf871206a22aed0170ab90ff614c89210ec5031e06383fd0a1d1b7e2f185ef0dbd1efe76284171d951ede3a58029018e048239dc66d04811c1659483db07ba3a0a347ce931d0d16c62038518830f16c40c345778aee39da2b1ca0f140627e450985631415199651b8a350a5a28e22bbc41f2019157640d87b715b9147e28f850e8a37188c3824517962e090220ec9e90aed0c0e56e851715c50a9e49f88f105ca38b2151cc8b08b9097e38091908497))) (q (q (ReplayFast.packedGroup 6 0x4fc22bbc5771a6d158e3e58a08896b1d2c078812086af158c50440c5a1be0312169c19907020dec1ab81c304661d2a168c2d11cba0b4c73c44b1812e22c220ec41d13d6277429b8bb113ca2e9a1e6c1a101b2251a0ecc23504ed04364e383cc80e704741fb864b0c9e01cc3d3850f00261a7c79886350c821a040cb93bd141901ce039832b07de483a084c8ef12e501ce03983f70c820cac082850f0a2223f4403863526a604241c0837902ba059c2ca8c13005a0302084c1d9120e304c85e93bd04763012039c32b020a143c28883f7002623f440386350c822d8c3be84b100e64bd4034811f160a043406a87ff021200b4963827880e70fdc47e81050716143c00992f500ca01a40cb811f00e60fbc189933d021a42f45a38b7b0f2912c600983f70a1e0cac0828b630efa190447e93a90a2222848d9922b217a1ffc97a827f04ee2b8c25884b50b4d22861fb838b0a1e4bd413b83ef0c8218d4403806500d2047c45082bd0b992d8e320832b0d3e3cc403988cc927f420c1808e5a8ad726344c7856b1329138649f84e0968b047c08b8b3f80722e22595c069005113862708d868cfb10b420b8e1e895f007c257867c9363483c4d84b01812e29d257bc17d0d320e340db45698afe15a257acd4b1b6e0bbc69a456d9c523c747ce856d1fc1236659f88d8958b025c5354a5fa2c62b6c147490781fa1a32167c2a705ca0b3c8378e5c8a47241c2918bd2830b061468349f9853a2ad24f6c1a1002927a62658dd48ad315a45b449e78aea27a44f6857313cd02ee05d85aa92e304ec4b84109960a042457148ef91de281a25ac095012624140148109896a04224b5cb9101e115e62bc8af50b0a2c022bcc5790afe2bda4b4c63911c5249e14a892710c1206e15b8b72902f18fc40d45758b0215d21adc0c9102d095e3bc89688457095c1154253836a094a0fcc35b265d016602c81f892bb14149d643c380260f0a173c66905cd00960128b4484c30704130402d871200b215ac78b0569206e3d5881a8d53183c354470580fa2572347c7050d1d25a63c289f887fb1e941fe491b80ca246a374c2e10dd23bba1e3c3c716f511ce4b590a712d211cc5424365920a05da1adc35b06ca2caa4afc09712be297a235c4e308d524de50a8e5b17591c7e0be828f0d311a3604b8a5a890b2b144b142ed890a1c7a173c28b27190a86150898285c30bb434682e105ce3732170c2e105be3762176c93716c639cc1768dca973748e40348a0b80ca00a24dac59f1415269e4d38dc505c20b9473c49af8d7e2bca4d3cdc5173639b246dc497105e0a9a346c2e305ba0b9470544ed89da0afa0d9c68d03664edc6eb45758b1615d2346ce0911b639ea23fd02b08ae1a341e840e780aa039a232c46508fe119c5cf4465936a11944d349a1934211fc2338b98934326bc23289a096e7402c014456fa5fe15ba0a2c14516e507e614381f8987716cc22d4c3783de23aa506ca0d0655057e0af8155077530c601189c4976b11dc9b348a1802617cc4bc88a0975f01ac14f4b85a122008c2ce46b5871a0a7a291c6b50a450d061808341036d2dee4a3845a967f0e2415f4587845e161a25fc011007612fa59ccaeb0655277e28489df09892b6676c8994947b13e493f4a39832a174250bc907239d15d62ba8bb490174a4440542bd85324a4404382bc93bf504c288499f84a220943e2499d958a4a424c4d12d21fa14ec4e242d193120ba41688dee8f9728f43e58a3890df22e425a858790d20a322b7c99f08fe11ec4ce45478a8e2dec2ba89da8a8f15bc2c389de81f742bc2a3886f01f520d687e92e70a62271220ccd85083220d24e1ca211386261250ac125158602e2508c093012a00a2506c7010ffd270e1548b38905f270c41749d98336064c0b849b790d20a4237fd0df0f1e1bfa4a7c9b7011e253a4d2c38906c50db627d90de85a70b4c6e9436386c627641b6436386c60db24d1d01302f6142a417c82f134611944d24947815a251a505c0f7125114ae3be852a8fff1ffc19549d58a7a14bc5d7441993aa132c27184191f91256e75484d71d6105860b0815703511ade23b847912b5137e5a78aab16424e2c59f44d389c6132c68e44d1a4221ba435b8b94886f2b7450b8a151416284450684368993137c26484d109d2134a268c4c909a23eba1afc35f15b1235e353904f06551bfe08385270ef61bfa26fc8d709be3ecc2658fea8dff1e0c3c586fe8fef1fdc179479791ba1e5a018c0311a9523765c28eb505a23caa3fbc0710fed134e2698fa2918b231446e8ea705da374a509ca1313dd30be58585aa985b05940ad879498570e349a94b558d9a306a18ccad3161a0c645aa4c29884610447b14c27a0fe15724b6c1b50f5e174248ac91515b11c2e3d0896d0f421c2a612c1db0ec5308e04b8a6698431e9c39c4c1d8e0241fa60dc97d159d209e03f88268fbb11d423c8968879b032c35843cb87960f342f687dc8e73004c39c4c1782fa1a7a608c7fd20f1303e948827a8e7f0d2439f4c0b9cb61682604cf651ee2105c7bc4b5d80ee2d725e4c087179125660408408912711e423a8958884f109c21084231fdd0bf644982fc886710cc604842f08623d7a604cd7b085a35e2603c48b019130064de808f12c1205e5ca8c05102d0d566038c01085a0d52603cf411ebe10547a649b3a526) (ReplayFast.packedGroup 6 0x2c00443cb87de457a005c0071e3e10842068425125100266fb8009098e49f44888f0c801300240038f1f193a499c786840d084a3c646b78b93264a00ac229807d1766004c4cd4009a5ea398c0038f1f1e26025c4da8ebf040a241c1eb8824800f26d475f92f51cc6081479680070fb60abc33a8f0d105235ba003c9351e32002c97a8e631e5a181c4da8ebf040a025c00287e710922f5c78983e5250a11147868ed5006e198c97e82291ade001c00490ab07d6200c2a283cb0bba144c2548f230aa210b479549359e5a24d46b7841710523c32005cf2d001626d475f82831daa01ec79688291e1a47841388bc9082e3c624dad2671e1a28944da8d6e944b085c93380551e1a207478f84231e59281610b89e580aa1532005c00b1add26d62188f2c926b002c79649299ade3cac5e38f18923f086c891491b8aa22b0a488c4e51e4d241e9338f0c8fb313943ec904b000523fe3d38afe91130cac44490bd0aad23b63bd87fe80bb017453c48518862333a3b3c527053224d40c8472f899e307a37ec8e527f50f261f4845481e70dd40798769079205940b58093012a10f414c874b0cb903ce21e806b01e51b460778a0489b71d2c12640f38c1e10f41ba829901e61e9431d872103b61d9c62083c881e703cc26d89b513c9136e07984db0b3e279226dc375053203cc21e84db012a247a26dc0f713c912b63688910887b0f249338375087a12b42a983750792025421e80930532136c39087c289b70dd40799267079210f4256860f05322b0432d9335224a0e0c04a83750532246c0c98293053d12b6307808b120e05ac62f8074887b0dd400e80f3079202543b4815b02d6059437e865b07aa424c56090970852256c40a926722e648c41f78455105e424421e401d8ef6007221ed0b50282167453f843d095a136c7d046fd8f361bf43c485b68dfb0a6447f4317862e28921e4d2f515790e0e3ac87530b722faa1a5c095076103ce1ba82990f4e03cc40987672232167c1a58ffb221209fa1a5c7a706ea0a6407988130ece167c88c86410c9e192c1a591e70f4e0dd414c885115162ce21a5c0f30c82193c85d40f3a2e603cc24991d925ea0d2a079c0f306ea1bf4309821d0706317c4ec438386ea03cc34283830dfa1cbc30987a707921964596862508ba4bac84b827a8e5f184c32690ba8dfb0dd413f80f30706167c8ad86850f4e0dd404580750dfa2d2c88c47059cd6105c73846fd81e60e0c2cf915b011601d40b2815b01261a141ba82990e661cbc18486fd0352117449a87f88dfb02cc94c43838d0a1e9c1e4837505321da43b389290c1e076c382862512821172079c7a707920dd414c83830c1e2d8c47687670e722a2440081db0c4a311413f80950e0a117437e80f3128d31165449173092647641a5438386ea0a643b4911902d61ff41c14b6382d60dd413f8a89843a44aa37ec60f037a19621a5d267032e1e9c1ba88511512087c1958a8b071606c4082811d22362a5c0d4834b0f06471437e91190b3e318a545c85106ea0a643c9868711da256c34286810d0624841958105157a024c54b824c90a30dd414c8a8b0f261a1c476868504fe05940ad809501262a5c4284a8b8f4e0dd414c8c4518f609fc32787390ffa05ac545859f16c64462622c37505323114620827e988b1e9c1e4837505321da448391c50ece183c1d38801102644cc3918c1d081215741aa4c4182d630fe04a80930f851f7e30387de9633004c008801916b22592416c733105924962f685e523ce24921cbd2e1072d19f658c867d1c2a106c7064c359bda105c6f44c13807216da605c7610e5e1cb44884397872e05ca5eed0ab010a05ca1c1d12b04fd017e0d0805e841f0e0c1074bd380760482264c4c721ee13224f4c1130d410b86170868c899f133c27289e8899f3a242678dce97a305ec926921884bb004c12e4bcd891a410a2e7c5cf0ba21ebc24a4bb189261dc424a4bad914a1c325d3c36f231126a676289a91d9123fe47f879a97470aac5fe4b9f992a30d45e84b9184f21fa4119837a885f10bc6df488d8c3e22325b9cf9f1f1a106c7ce4091885a0242476c77d11d910be217938f1f592da67ec8fda96c71a6c5a5c2ab1359275600b800f20c110be217842d1b81215e31283eb10ad26de0be89b726a51afe35f93c3201d1fde0db83010f45034687b90fb01a20482179c64f0c9a20c2038c7f705e601c44ea41cd805e0732582c1c30e96091412188690efd2a1e5438b1e8427084c9034ae3802200640364a9780a202d2549cb5314a512ce2598a10950f0e845c743cd83360f32540d05d20be459a49bc45d126e2e8a0a4c1ab011e052223dc77b150d11de23b847a897312e42d44a7f9f323f5c20b8fbe875b2a5c1d6447b950211ec53f447788ea11dc549473f881e1cfc0db488b91162b0a446c283009e223255fc8e7024106ee0aa81ba941310a463149cfa296394438e89ce93d716fc605495b8efa1e143b1446b88d6256c5ee476d8eda2f323d4c7a90ec511ae2358bdc87a318a41e849e59402318a1c9c3931d0d0c5e5698317161906360c690b68f8f1f1c82649dd8c2a32ca2f1c31714c106f62f181bc92e734f450a49078f0247ca464c42d16950b3646482cc850b095414283d90acd23be0a6836b093e2afc1a648a18ab202123e5c5a713bd1e56601829517ce)) (q (ReplayFast.packedGroup 6 0xf6424c42f185aa06f40d281a30f1e0e3417882fd0002149c18f912d25ce14d487e431f8bb23182178c2d505e20bf60668aee85e30c840ce825101161f1415787e1111e1f6c424860d006e0a9404b82d502d61b240d282f105fa002c668861b065e31dc9498d2f082e343217ec60d006e135c41282fd05d6213a17ec6a306662c8c3a085a70002151429b84a085e3067404587c50d92069468e8c9105b20474648832118d232ba16ac2d502d206943c487930f021e3c46742d5834a0bc416a819d037a022c3648797071a230a178c38d037a1e040d287890eca44b42bf8ad885ab022c0ce86c9037a06943c48781071a0acc3b2912d15b2230c2bf8d2d19320b5466642b381160674364827308790a9608e8a0e83c31e0451c419d837a0e3414f806b0f02065443f81e1034a01041d5800103461e243c98781033a1e3c27e85030a4e1d842af80f7134a233c20e8ccc83c318443289044837b04743c98781037a1a7c00081a5008231841e589d507ee182c54082f12246283a0dec21d03c2080c3c987810082022c04b869f105209443e2812b0fb6026c524800500fa06f415241e18406087412487930f02022c34f882904a21f1409587db000a0784152856503790a9619082b3082e34a482f807b054a31d2159c3211a12341482f806f00f631bc141932283c31b0c949816904ed06f604587c504a204ac3f0888f034a1b242168d2f19364a9419c8747082a333c68481690d85069697a81a50e4201040de83cb0c16022c93387c504a200041c590130f26069c1c68a0f03c20acc22d82fd0c960a7a17ec38b071a0bf46558c8d05960d5a159c38908be0fdc33280f70db20acc3a88a8f0ac507863c081950ff617444ea905e834b00040de87810082022c0f083cb0c16283c0d2872315020bc20d2c1e1141e00043c0819507aa0fdc81a8c2b034a09241b041e18716404c19081e10f1e1ffa0dec31f0f121e043c781bd0c9a2bda0dec4c10002183c3c98781037a1b94035865310e20bca260c1950f0214142e881a30f1e13fc293831f098219343c487810f1e2bda260c00100d612c221eca59033a05a441b431f849201ac1cd82510116080c18f800106c20f6427f850503461e3c293843c89332e4c24d8cf4887b03dc5c98bb316350c7e08e8063002601ac1cd82510406092404587c502561f84406838b20261e4c0d38781032a1e3c21e85d109320c7c5c1845b1232130218fc00106421e3c99291cf00e20bcc18f4499832a1e042e8800100c6133c43d84cb24e6126499289c105e5133e00986c301de242a265c793034e1e3c43d845d24e6130686f8b92887b07940b592b704ed0c7e3838b8b191a0c7c655439b8a0e27721b0c4c70a0e267a14ad177237245fa121c9b1098108f60d8923e83f3004c0d080af01561b4459541eb8362004c5cd40b583f202d456f41398362004c0ba817900f204b401c8a0a816b1d0499b8361159101760d8806b0026017405a87210242068c034874b15fe0fbc1fb871d0e421914009843d012649a413c8be5045e021c4b48457139d02d602e81b100c21cf403480b5024204045a4806b123a0a7a05ac01300d2019448281b100d6045c35a81a880bb01ac02e80b3053d01760d8819b034e0eec034806b00c2092c5c083f70e4204e40d083ef1396247c02e80b51866004c57f870f0786278441785f7211d04e6055829e81b706c40098389026207ac03080db0efe048432e83bb0e3608f412186450e6e18e40348391052a21a401489470be64f6409c429595fe04d61b78134848706c409883890b6e00e46818afe847b004c325868b0d0a1a1c39180b481b707ac1c781010342036c0d88061022e1cf405e8b4907360dcc11e829510961bcc457423d83d6036c08b8b490362018439e838f0342004c11e800f00d2019c121881704764d4a121c6570526090a11ec1eb01b6045c05e839b071e2d240d081b100261d2c4f9823d102e1a621cdc117071e0e6c8f18b9481b707ac0d8872102420e3c03081a10c1e0e2400980d30b7e036c389817d16dd036e0f581b10e4204841c781310026036c319863b15fd036e307838901b62dfa205c4cf05c60b2c6f484cb1be10e3e0d8801306de340c88d80950e950d6e9bf846708fa2a120f5c11d01de04c41c481b100260d4c00b89e903d6065c30c41eb871204c42a181eb036203bc07a835300ee401c1b78013128e005c4f4835b239603dc1c780bd0c3a2d044e7438f82724ca435988ae86b706c41c4813101de0d4c0f5807b00fe1e321a9c01307a507ae1a981ea869f04c4268834e86a703d40778131036218643668869032d07ae0b680f701ea03bc09883890362004c1ad8947081624e43a5838f13d60d4c0f590090d9e50843c287f9126d0e3e0b6838920260b0c2688b490bde179c3598087071d0d6e009813102da22541c4835b1252404c16184d1169217bc2f386b3071f0e3c48848958f5618741a99013112924a6098801313d60d4c6198737092924460bd901305860d24359924b1545115669e922c85cf11541738456915f004c0be868b0d31061e0c38f5317f235d2270c4e1115d241e57184c28cc745cc92386e316223fc22eec02b0f21144e0c981a117a514260d08039125d12a61ae88b088431424840850c87cb025c6118b010a7e29c2005c00b120d0f5e0098c3a8017) (q (ReplayFast.packedGroup 6 0x1b64398872d13bd0db6000803f07e649dc91987230b6e179430a840925c6156a176c00105160bb2190c013172d0b9e000892e855f138c2728026812302447e284151fbd0a0e00087190dc50946916896305cd08ae342922d17e107ce2748026830f1a140f985cc82a3061c919836a81d71fa483e827e80eb1a1c721404d8c9e456a000d267000201341288389071a05446078b9e8003013412880eb000221445e54001811600041c2807481d705441288389071a2e7c94883851262001c1d082830d922f145ef8bc301d608ac5f14283871a0e245cf92910862337c63a41518116000497a80748293018c0338028809b0524128832107121e4c3c0838d25ea01d4045843106da4d4c34c82030d3e2e7c6219291055e31d43ed82830fce05445eb804d10ae33f21b6c075011609441c4838d06d90e161c6821d26a5052697a800104a20e241c681490d1a0db613c9291173d05260a492b5000209441b68431070a34bc16c8c42870b4ad464d436d978a2ef416c8be282930004128879302922b32075c0eb000201d21b3c94708ad0d9662f827a86c31a7434d8b7c8437086c8ea43578a6a15f2061c0c30f8d0ce655b8a31053a2652199c9e313fe13742758ff0847f3f1c7f1841f1b6d017e4b1823f0e7647f402f81b683b33084321838303b10cbe395806c863f16744d78144861f223c46342fd8102251c20342e981321fa404e42118b3e165c10841a787b2069a12dc2e90fb1070e0e186fc8123108c04841e5802212ba00dc01b04b505260f2814885930404368405f8f16017a12bc78904ad0ade5fd809c804b007c0124299898e12fa12dc00d078d07ce312854083b30a64612414f8c1e1eca0a4cbf312b904a60e38bd4821b1b644e640a58c860e241b884f30e7207641c14007821a2614567891303e6001c59b87af02922cf45e68b2f22e627240da835d0a3a2cc459a854701c204a2003cb3b154e26140528c230b7a1e8415b8b3d029e001c12d42b781e6096e2eb89c883e7244c58f87eb130a117c63d8b3d0292096a0a7c10d16762b3c584897d130a052459b81af0dde1e7449e857f0b8a2eb443a4149963e244c3268b3b0f32244c0a78b350ae61c9c2d787af154e0e1c8d78e3d08be2cbc33f91c107f620fc421886702921ddc2a58b090dda12748278b32829f2c7c489864d12261ebca178b3b0f321d0457c8913163e1fac4c28acf0f5e0d9c4e4858b011e06ac0da81d30dc62cc426c80e1163a053c0138389210604f43e686eb114a2f3407d870d249e2d520e9c58d2219043658f864d1225001e3a08af103a60d64003810d122d074e61181d30e522c741b7810d000d074e58f8b3b166e074c4c281af0afe48320e9d3e3061e2a32086d009056e0ae46118b1f002607cc0e9881a800f1d0459d8913163e1fac0098acf130a2cdc57c81af000e0bf41ac891702620ef42fe845f07522ccc38186430c6e271a003c985166e06bc3a08af9159e2cec4898b1f0fd6308c0098315063e2cc43718a8d0af620e4439889b000e2cd4086920d0ee6421a086c13303620e2c1ac891705be396c6028027056e08cc1a9400787161d04393885b06b2245c16f82c90d3e04c401380070c8618dc8f8870102190c7e0d88985035e2cec07b886316664f8c376847d0e150bf64c28b37035e1d0459d8b1f14fa2cc417e8b2524424f8c187c1b106462a5217ec985166e06bc59d8b1f1226004c31585fd08be0ea48b08b3283e72c7c0f9877b17dd074e04a81d317490bde5738ae108e225d20a4c3850f321bbc3bb4129814e04a41fd81490f9220f443284410eea22b2178c29903620d9216ac0f70f850ace0838b3e8483090412281e9104d0ac61fb8b2c854b2b8c46c41e18a4e149431683ce83ab06c44b241bf80720ca403641bd898e2efa0d2c27f162609e2027c07d002600e426d8bb2804f499c70c80271c5a108c7204027804e499c70c4027809e087c01383f71c76069470d8b9310d6126a0d2c04f043a376410b8de1055e1f6c3da802707b206920d3c51516f1013e01383f70056386c0df89c2804f0fdc72092671c32009c50284311a75009e72092671c32069c1fb869d0d3639049338e19037a386c6f080270c0a013c8b48dd8837f0f6471d404f8e46187c02780970026081401b812b10061f6c14082830f6a378c3378247102e38ec1ec8a3b268e2092013c61f009e025c60a8203043a087c31b86431bb2380c09584170fb6388c3f3802718720bdc6f1800b081e444a0dece4119ae069e20b8e22834b0fdc24d849508720efc6f0873d05623a720d1c46908da120c576419d83420c3c56d405b98062f9c02d8794832b154c000c08b071a1e3c3c98789034606940de819d0d920b540d387c5037e4acc159819503c22f1c17882a50ce213ec14f86bb00020c7c29381d50bfe18f447a42f194920782152c78907120e343d48ad9138a0d8c46186c719a107860f082d4832b065416a878102d617420d3c1a7038e0b543c081950ba205ac04e87e91501069e045819d0d9210f400082d5033a09440d28781032a17440d382fd09a5069e0ca878105aa174481a8249033a09440e382a502d206f43c981a70f1e0e3441283d5178e1254944845d138a0db462b42d58002022c0ce82f105661f141908205012e0b5412881bd034a068c3c782fd09a6149c41283d507ba) (ReplayFast.packedGroup 6 0x166c0bf804b22e61a643d782fa820308340cf8161001e01b40d883f102420404009802903c216442cd817f009645cc049826d0b920bee562817d12f6156c011426d90561a62106c19f02c2003c0d883f102420404009802900b6083403d931522c63ef2106c05b033e06c40b083f102420414136805b033e1644113800f002606c40b083f102421f440258948801f067c02d81b102c20fc409081050b22012c0078039080a083428c826d892a1cf481f420d833e05841f881b10242164401e806703c204142cd817f00964d4c5c7838f09da07c61b6810880b7067c2c881e11c7a016c0338973053d016e71e81b1033e05841f885910b3607840bf804b22e607c4619918108fe1df4561845b00b64a0c36f8c3083e3067c0b0806d03620fc40908101002600a471e8105033216442cd81e102fe012c8b982fb01b613b410691db06f2102c0f8826d138a0db4461440b8362067c0b083f102420404009802922e638f417d80db041a06648ed8ce706f10db63b6872f08160b2c45f8df285f7067c0d8816107e204840808013005238f417d820d812601ec10642fb9c7a3a740cf816107e206c4090804b0b22166c0f0817f0c1a008c082831906d638f4025819f02c20fc42c8859b03c206c40bf860d0046048408285c905f62b0c35c892713890586009800d002e040c0b087c2833f012c0d880130ba22d943bd836d033e003400b806300aa0eec3e1907f02a61574219419f8362173c1b6861b0ba21df43bc9173002618141f88121033e041408091070072242c014845d012601ec94185ef10950fc600980f502260fc230dc1b10026068402880ad157d0db60d8811d06da066c0b9821f0b790db65b28d110bee0db452b9010889b004c033806307e10db608b8b61036217443be85cf08ba1134033802a809706c48ad803f0c36166c5ce90850246173c3be8117089a012c03180b106da1172025c1b122b6166c30d92750c2a143401f8b9d0b9e048c08b844d24a21dc4924804b00260fc422480b311a2230c47a88ca889b004c226805707e1186e07b8840896b1d2c0d4426595a62d5c5a68b4f1642099458641e18b22166c00981b1020e21ac07780f5097201444a381e1177617bc37d9398875b2b745ba8b710b0a1b1ca024123802606c42cd8b9d210a03dc43181230ef21df409080390206040425a890b27ae22441f985cf075a2d72306c59b22e61b8a305c0e90de62aea302c10703622f4c1f846038fd61a7a2feca0905b71e9c2b142d985ae2c1a106c17d05221a62005c2db041a009c16b800a841b0b6410641ab937a06ac4b044258bfa10942188ece8bfb356c2118d568567066c45092e30bea2e82000c00105650906000824080bf000402f436180020d822fbc00112650d4e0008352809f000402745f3800223820afc00102bd175e0008c2c8b7f00044134509800214221c1c001070516f60008c1284bb000412e45bb80022e8a2dcc0010fed0f4600083d08b6f000454941bb800206ea2d7c0010e7d13b600084ec868300041a04587800225aa2bec001171115de0008c2e82c300040b040fb800203ea2b9c0011539158e00089ac8ab700045fe424d800209322a9c0010ff1053e000814e8a9700045f2454780022f6a063c001018d150e0008b0a8a830004527452780021a9228ec0010ccd14560008be08a0f000456a4503800229ea27fc0010f6d13ae0008a4a89d300045a944db80022df226cc00113e9135e00089388897000422542638002098a130c00104c1134e00086a889a3000431444cf80021f02265c0010f451306000878c897f00043c342c780020b1a25cc0010e9105fe000817e895f000435844a38002180a250c0010b75127600085b8893300042db447d80023b82220c0010a85103e00084a285f3000417c43fd8002103a1e9c00107a50eee00083ba874f00041d3439180020e42155c001055506de00081b6835300040d443378f56192c821833718ce11e42338b2e866f1eac821864b13ae19343fd8337264a065c3c8861907fa286414e8aa087fb0ff45538aad156218c455443fd87fa0a745118a2b0c6228821fec8d5144d0cde3fd87ab0d3e19ec821864b13ae26144b7898f130e02a499281970f2218644c5890113010ae601e832e83e713ac0f9426b85ca009a0f6c00100260ae413586190df2189c0f68801074e0ff215cc00104d6186489e83270df2004c15c80b508821abc65a8011003e189c728860f0e3a17fc16a8667066e499c2bb44698002085c57182c50d620fe40744441864e1be422042b9864e1be415c8441957607b215cd13d05721864009860f088223940cb44418002189c52a82aa887b00ec95e426ba27a1104357826b06f20ddc162906f0ebe10f2135c6f908821c7430c8627227a1abc009860f0bfe041419380db15d209ac1c085b50be2085c14b4441864e1be439287a50702036c1bc443d83622c620f6caff03da1a62030d13d064e1be43d68b6513a606d403087250572141472844398f0622da20fc0011689107650a849287b3003c1ec441580d612521f8c001036224aa1ecc01f0b0d0f3e00080670f6d0f1e0da88de877f30dc48e43bd854e313416643a98c220fc4899438d820a00521c5c973092507960f284b90a4d0e263d781d2870f00043d38a8283b3000431b80130f4e0e9c0ec4385821a))))) (q (q (q (ReplayFast.packedGroup 6 0x84410c811d008e45cc12687830f16447c47e85b90b3e059c10a864f2466124c903805f049e2b1453383a1088e1a32126c19106ea011c009817d048313ac6084191842204744ec8191089a011a108c21106e609041ba804716b20c8c15f4241848208441ba824d043204748b980970d321a3405984732451090610881590bed08463b4815b0bee0844079868c84231da40b2801d102a0864120811d008e45cc07e82110a121d9c0358071036509363d38047002630443fe8ce28433086402342418652011a060ca1314b607b42f189ee808f030408e80c101e6090404b895b003a011c47f81b70e5a1ccc8378eef14b5090607988ff01e603040b68761048203bc07a89b68483004c57d8b43002e27a2060c097018108fe8c8855c847b0a1c13041f5850e150c3b040c181e623fc0be8aff047a0dcc009917314e2258406090bd095e132c60b845f03ea07e640085b483eb06bc5098a751bd629b43178c52818303cc4f78aff2076296c0be9353047a0dcc11f81f509aa155c8648ad10182068487685e50bea447c37c86210c12167c25e81f883eb03cc11e8aff02fa296c47f903b13de4d4c11f801306e6305c22f896122e629c40d7862703ea09345098a75001637ac1828a6d074e06dc0d8824110260494532424d9002141a11fc5e300160974195423d8362256c11e823f13b20a440c8801d01e6451c2df8245074e2bfa11fc23d12b603cc557423d81e64d4a0f9c39b25b249920dcc4dd13c60ccc0f98e368287050c0dc420d8c1e12742ff41238dee048a0f5c71d1ca22d44207892082ff183c34e82ab081e196202bc44500ae05fa0f3c00f0935078624485910809073604b81cc809f2ecc027800f0892124a0eac4fd1965073610581cc83a30654435419f94560a74558417f892627442e484d882e305940ad83bb0bad05765ac809d285e12fa0a1c8c90285048e86f91cf036a1eb45b2844b0ff5042e21289a882030fdc24d40e5832a025419040df80d2019447387c280b3164c20e400f8362037ca1781330ef24f5c0728081001e03bc1a9400f801e4ea406f942f0f5a01643bc93d717ee12240728081080e45cc62c859107e614442ce814509ba161433140e581be04cc2c8942f0ef2157c9eb800f17ee12243d6805903621b3426b832b024603442fa90a30981037e0ae800f0362039408380df0a8617445b0877b0fa5037e00780e5078a040406f80810809040607281070df614a402c802a81bf03940838059020205741b7800f2752042c0b8886b00ca037c5ce859c82e303940ae81b101ee05c2085c0e502ba06c4263810b02e305b48828e9b0ba1042e00780e5020e0164080815d06de21ac03280df16c2042c0b840df8fa60fb406f86f7111105c60b7851881cb057400793a922e603942cd816d02de07840b8817f00d2074461991810efa07541d885e50bce12f44ac84130792067c11f84e7099a38920eac519004602045f441d1a466124424f8435029905fe0b89173001e4ea4072859b02ba05b40f081b102fe499c011417181ca166c0b840e5801e2d842448b6500b24ea48b980e5098e074421b81e70b0a07520f3cb03055225fa0eacadd22e6131c3718b110cc63fd4298867315f907468b984c70dc607440ea8145053e2bcc18f82270a623f4ca028ba907f62e620ead173098e1b8c7f886c5075907462c2814481cb04040ae8b65001e2d84244824922e60f540d88141002605c407b8bdd00ca01a41f981d50cfa142c9d8889104e6035c30080bf1d0a039407182d715363c2420d8f0082e3003c02c93a90b39057697a815c81c700cc07181d082bb05c40ca810102ba09da0f0c05d0dc5067e0f3846482bb003c08081710126004c04a83210e9604e4126859b00d63bb49d49173033e08b4145815d03c1079e29889a083c33bb41fb83ef24fa30cc8c084290ef62e120cfc00f00d64ea414f417184fe0402097c01310d208bc25a410b8b22166c00783f302161dec8c04101801e01649d48afe80b301ac007404ba3b604bc0f5400f82020164007811d033e16442cd804b22e602d41bc817102fa05720b8cacb158905761128282820301640078117023a067c2c8859b009606c406d81310efe14240b893ad023a087c68a890700462b1202cc15d007a06c4007819f020207842c8859b0096058456180591a2a241c46b805b9062053202cc19f0b22057401e8161158608842cd800f041a28cc08b854306b206c408e810103c2340c57182490aca012c8b9870700c21c6c15f805903ce38f43198a650532016c1a6814d093e08142fd41e78cae08f405981e6841b057401e81b1033e0404106415da5ea067c0d8810109320574106c27f03c300e40ad849882c34a5413c4101843e003e0cf81b10026003c0d080510c36048400a897902d605b413d81610362003c0d081210026014447385f3033e05b407a806d0b2207842cd8c1902d6186c025917302021b8c10680b50831083600780510362068409080f500da067c0b68013002a186c4bc8b95069e1e0c0cb8bee82c3067c2cd8ac48203193411e405b943e291c19d8a3e801f016c0d8819f02c20fc409081990b22166c0f0817f0096003c036820d0202476c136838f06da08f417d89c486db1594415864d08be4eb401184de85f74eb4011426d833e05841f881b1041a003c03681e10b22) (ReplayFast.packedGroup 6 0x874321864f0c6e21dc460842f0d3a335c09584210942444c10c412b90ee1a74217864d0fd6190c00982f3025617d4291412b885e230404b821d0c8619343278637222625b413c88808123025c10e86430c9a193c31b8013012206e428881430bfe25b4095821711020bcc08383b9024206c40e1822797660c641aa41c3948a23020a1c96d0bea14440098c110c9a1fac04b821d0c86193c31b806700c604ac44082f30dfe285c08384bb09424cb409080290d3a06c45c18b908257019c009814b02862ecc03e87c28123085c0bc86430c9a024403d809f20f902460bc80390c86193431b80132192027c94492ab176604dc0a1809110d6070a048c1430c9e0244003409f809a027a048c3a307420f7432687eb012e087432186370406004c33e8e8506aa024409582e30d3a0b6462e87e3041a02fc869867100061cd421c87fd0aea32d479484171e2d05e610e864d0c9e21dc0bc842f0d3a086613c910d07c9084e21684231d450846021809c83e7004c2ff86af04be07ca0fec6430c6e004c39a87fd0b4107d64b191130cde2a7c35d41f398364954241891483bf014429341db968e0b1a0ecc449152d052e32687eb24ce087c10e86430c6e004c240814d0e2a259c217869d03b213a42ff911304f2076c27c8c590d1a052c17182df1cf5076e481868c83b3499c240869d043e259c38a821d029a19343f581d9012e085c32186370026076c4818a5d222619bc1fe830d0631076e34e864d0fd6158a0ecd2670c9a131c3f581d909021a742b141d9a4ce087c10e814d0e2a259c011842f1206246c13c868c838b0b8c13541c391220bca0d4c09116e5069e24983ff0b45068e09280068323068c17b41798c6e183c43b88c10fd61a7424e911282eb48945d9899d02c1031e34d869d24ce19342cc858d091a172c1b080850a2a124420281a9018e17cc28f85b682d70b6c37140d78b7e0cb2067c9f9145d023657f829f045a09da044c0cf011a499c0ba89310ebe033c9339403067a268c36e86af011222e4183805e819f1abc63180cf0eaa05f415540cf8d5e0dc416280cf003e1d7c16090710eb61d540e280d70b6a017c2dc86e5124a0c1c30b816b034a229c09040d78d5e0dc416280cf003e0b043c580d70bca185c0b58279034a2084176811f0621035e3578371058202340e285f10dc902363ad875501ae1b5c04685b5021a05e40c8816b04f1064604681ed01ad05e606b808d03da035c36b86af011a1be41b882c50022033c6779028821b1abc19e8a63003e070a046c0d70dae1d7c3aa810d0d5e0b0c00883af189a0dc40ef875b003205ec99887bb07a20cf45e89013008644340b5842f073a29ac2b3828504aa069c4bb8999011a276a06bc0d70d5e1d7c0bc86e524ce268a0bcc0d70d5e0b0c00f875f17a2179430a816b1139035e30792670ebe1abc372817501ae05ac04b84a9085d05d61b890711651035e381805f241e413c85e875f0d5e035c0ba84c308a245da0bac6af0eb61d5490784d10e06017c0e286dd11e64cb20b9cb5b27c62d7a0b5c04302d60dc404e416b8d5e010ca084117872a07f2081c01311990226140835111c9011e1fb88fc8087010c02680f302fa2bfc47f869f008e0fdc0bf4047808e167c079804d11fe20b402186dd26a603dc009875503b605e43138088808f01340798043002605f457f88ff0bfa2004023409b902628da044d26b23420684350894080bf1d6c3aa81b6809b0224079804d022e06c40b5404d8112013402187550eb603cc0d8801300be06dc04d8527020601ec03e86710c460832081c103079d026e03b806701350136044804d02a603bc0d883530226128a026c04d1282441c2264089809a02240b94157836216fc58240898112055402180ef009a06c4009806b03e6133c2f988c0811303d4026806305e1017e079817c809b010c3a987590b3e03cc0be80478556158a021c0f3008602240218699008e0874026401d92b600740ec404d80be011c32681570b3e010c026868d16022b1432786c5000e0e8466441578086011c0098769223e4b7c120869881131a64023864d008602dc3d380470d3e017c8b9806b0226124c30d844c8087011c0218157011205d40b980ef01ea211c43481ef07e105d60ab8ab90111055e0d88043008e0dd4033852b23ea0efa044c04300be011c00992df01120a3c14881ef13d9022600980470086055c0448769036206441cb85ed0bca01ac32941578362010c009813123960dcc11c815702ea3ffc473419182aa03bc07a8869088105ae03382e682af1ccc95f40898f4a302a021c1f523b207d40ab8459011206442cf805f22e620bc0b591090a32010c5ac868910d2256c148416b934e1a320abc59725d6049411340898b2e011c0d88067042205ac0ab80ef06a60efc434812f0d22089c0444211808e017c0338191064107d6023819100d643ac41d91188323011c8b9819100d601d427587570eba165c8b98493024a481c50a89730a4207d20c8c75d02de0dcc1ba859f0b2e3cc490182270322442428c4191a2e605b41ba805f11b61a3202fd173023a08640c8837506e6017c1268213240608443ae8757105e1a340be85b9211d0846108811d02e6011a109c24d00be011c8b98213092d093602f819106ea1a620b9d305036205cc0cd844c80bf1e9c0c8837306ea)) (q (ReplayFast.packedGroup 6 0x4d4c4eb8c170f5e48b48e79267261a025c61189090d1e3d447db820b13e1054620a87fa8297063c1cc404784d2011c83f4143833e263a09bc20b05c60722095c8b3000d035e8a7860f0f4e17e2065c0cb11d503161da83b707bd029626385410045014e944805303bd0076001801c806715a41af401d8c96007424680c6803b192c34d863f0c6602943d5801309262d7401980b9003a1bcc062827c8067029434d864b09262d7400989fb0f5600e440e8ae320fa036c3a58051095e149c019845c819b1ef440e40c789261c8c007907c818b02e428e866b0892444c37c829103f502e622e80b917d902961f5864d01b9027e28b82448123248c3704009800e00242998172809b0224962401d836e1cd42a3400982e614dc5b64003843e000c32687eb0c86193c004801d0d3a0244250809f009a07545248bb70299013604f801d0122002400180a502961a7432687eb043a0da404e815d009a07f42dd82e0814b027c009864d0fd6007434e809109420024001864f014a124c2e08063029602745ac85950c0a1312052c69d210a02740a5409f8c9a1fac00e869d012212840048003012e027c05284f909ee025c052864d0c9e004c06288b114a6007c1e340c590d60f92052c64d0c9e220443582f2813f190c31b8013177603344968bb70e6a1554083811901ae0d4a048c01d0012000c04b821d0c8619343278091018a029409b809f210223bc06383e4813f027c05240c58122031409b812b24ce053209bc6430c9e41140ca850e825703142638091029600740048003012e0874321864f0406085c8408485031a259c02b812b1b2235346ac8d631b3a20941d2829a825704ac3ed81cd11a504ae00287e702563b444748fb8825710c477283311d8d031604880090006025c10e864f0406456c062814d042e1214562820f044611ac33a84310fb63b942538ec6818b193c8ad821d032a0da40d9893a8123007434e8009000619343f580970c9e18dc009881f041a02442698043013a02940a680430c9e03142498445034d031671e858f080a17cc0a540a58c9a193c31b888105e6094c4e04091803a193400180910b320d82048c0030a0a00743268009012202740268360812300240a5864d0c9e0f9200ec0090006193404b821d0c86193c31b88fd0c061e9c3d78091014a0314280801d0902437c458401d8a0a140430187af0f4e23f4912801c818b05e4052c64f0c9a190c10e80030012180c3d387af0122201c04b80a5013e456c4408aa3244a1202052c64d0c061ebc00480030c86193c52490810149027e933850e8123025c51e809109f613dc04f80a587ca120204fc36905c102468ad88810b421544a0b87dd14cd0026001864d0fd6190c0048c7b013e28f404f864d0012180c3d787eb18f6201c04881950c9e190c8228003043a0294062899711160582062c64f0c8641140ca80a50c6e004c06285a7017612ac2ff832d030e08d41388b7706c63022062c01302ca024c46f40a5802630fc2d5409f8c9a002430187af0fd631ec4038091032a193c32190450006004c04f850f154616ac03e80950f85027e32680090fd631ec048819500060874321864f0c6e027c0b5807d18b210242ca907c813f180c3d787eb18f623f4822801d8ae2316496281f3059a0314a0b40098122000c32687eb043a1a74004849d02a204dc3af80ea8013000c048812b013e1a740ca864f0c86411432687eb043a080c009850f004600243a08043070e029400e92ab095e09c427782b506320bcc005814317723d5c2ed8f5c8013000c048812b013e1a740ca864d0fd605442fa83fd0c9e190c8228097043a1934009850f0046085c18683190286008c28781670012070c45a8f151e0a105c79041c3986a37d20b3c6430c9a080c00982d904be1bfc18c82f31c0105460018091013e1a74321864d0fd6087431b80130bfe04dc95b82770ce210e41bd41438e0a399a09bc013188104ae0098c410c9a1fac34e809f0256004c31b8643094217fc95592b70ce21cd445e8bbb10d6169a095c4a10c86193431b80130ffa010c1968b0f0ec613e40b5409f8c9e013a048d267043a09fc001864d01221464477875f06c1024610e827f04f2000c009866f010e02440b3836f174e26740f78287079d024600986370c86087413c8ac30e6a000c48d866f2226027c048864d0fd6193c095869d136613a424e8aeb05e6008c18c8966825709e4337827f0902169463d837b121a2d1c11681f3059a001c54c8adc813f024410e827f04f2000c321864d0c6e085c4ae816d11de267456180870ab230f427983450882265c0fa81d911f902460018e3d043a09e4064827f0c9a193c048915b275a2fd40a84091800619343d786030b960874009859b0b322e4446f4003a4ce087c001403380fa2f243eb4003812e0874321864d0c9e18dc10180130d2a02440958217032a000c4f18511028617fc32f896d00660bcc1dc810706061ba41138163024100ce7098fab1d163eb40198fae800719343f5816b02560654321864d0006027c5d94003802618dc321812b032a142c35685ff098e00e4048864d0fd6025c10e82030cfa3a141aa82e3121e0b640e480bf0fc6434c001814125120adc09b877908721ff465a910d13ce3c220bcc64d0fd605aa019c0330e861f7a048c091032a04ae0bc864d0fd6) (q (ReplayFast.packedGroup 6 0x392022c4171e7900fe0a587b9029a3cf493b803f07623d445ce8f5b085610446bb80451e9105360a58f5b073e105c21687ef12ce3d247ac807d17660784027414b80261ee40a5927709363cf47ad8967082e3d2403e80df1765052e7a8856f105e1fbc00987b9007e0ec41f4814b02ba115c1b380ad029a4aaa0aec03f0026011403e82d4829b004c16a414b9aee3d442158f5a825b01f42b841118bda179405140d9a19a103a06ac40f0145032e13f805881931fc42e68a508173224c4a940a38cb2000c329408ba6661c7a02dd22d101500b683c88c10e622b0a012c01501564bd401286870e5623ac01c809f000601a468a8ba504f204740f4832b0c12183c01682870bee499c0158561037a290c59888b315a500b600186870e5602ac01288eb00d200540f492f50072027c68a8ba506561824307827924ce0474903855711da3cc424986870b6e032402d40258156000c00a809f00262b8c3208635004a0bfc05c88f8804b000c57183f7100e02ac3438c7b1e6200441e5884d002a047c2ea863507aa007c01292f50e56499c08e81e9013e004c476808b01aa00b41bd8141047a028c0b080730372203c2b6908f0af1022e00880d9059222641bd40258156000c00a811f0d0e1cac933811d03d2027c00980af065e23ac1fb86410c6a3cc4836827704fe08c404585ff0172009451a812d083d02e615d832a804b41b423d8a0d050e0092057c039007a09fa055c00300b1028e51a914e802b000c057869d014602bc3d3877b00061a1c00980ab0172189c00a922b23220e3406592f50496458c8c7822f046230340a540ab829a005600180af0d3a044405587a70f5e1dec04f868700261cac97a873d264a0a4c86483d9239e0684125822d0b0e2464252801501961b8c23d837b0dd10536057869d0ef61a1c915919120fe189c93380cb0496458c1178231029600e42d2414b8d0e48ac0018013065e0c9450140cb8076032a055c0af0d3a02ac060d2670fdd02ae057877b000602e40558097018102e604f8c2681571a1c39580af0ef6004c39e9191071a02e4055824b01e210f205cc6870e56004c39e838d015e4bd43d3918f06f603aa057c0030d0e3cc405783f7057102be79880030d0e02bc1fb803b065d02be0578f3124ce0534001809f0d0e27541fb814b1a2a2b8c125903f0e7a41643668d3d037a06d405c807111962b4a05cc7cf0172124a0a6cf310006027c343860f07ee44cc1258292815f02bc79880030d0e0fdc15240af8d0e3cc400183f7065e0414571803b0242064c4539163060e06dc1a484ae813f1a1c00987ab000618cc325863f013e02bc471814d0df216d4345866d22c64324234819c815f000c02c80130d0e0e4438d868b0a06027c4eb801d00061eac05789f70cda23dc1bd827f03ba44ac27440af8d0e0e4404f89d70c964924057866d024a2ec2057c6330c7e004c34383910e6a07a44eb864b0f5615cc1c5409f93ae007431f863300061eac343801302ba07a4281871b0e420e44345873502ca297c33688f7013e15cc2508167036205ac35085d9015e06ec13f416b862a499c011826482cf0dec5484165864e057631f87ab0d0e004c0a686f903f216d455d86ab0dcd053632580030d0e1cf419785130525048e69a8e0f086238aa066c3d91879029e0358058811f000c0bf405980b21cf405180a700b213540cd819303420cac1fb8bd3093101660be808f11fe4d4c06681f70026029c05183f7165a083468a83a900562b8c1978561007606f4562886d06ba01644ef40cd8146029c15884d503262bfc9a990c9240e028c053808f008623fc009817d15a21ccc21d8aeb0e0618443208c23013a025c2428493029a4cac42a40a7811e23fc57f9353002605f4021863f0c6620040fc826305562b943cd823b06ed023e0518aff26a6004c0be808f0f56029c56280cd0c66192c0f68a5f00561cac57191030b0e053c3c885b7135503360be935301461cac27840a7811e028c22f809714ee25840538a710f3a06bc2bd85c510ea20cc06681231846117c1d083e28247023c3258afe819b2bfc29c864b1845029e04b8961098e028c57f808f019a1eac247915b1846029c297910d001e29b409185a8814f025c053800f1379029e1d093a2811f028c57f8097011e131c53a815d14e2123c007809d22b6308c1d08c01014d057604b8a7514ee023c4b081af01820592053c53d1b21023e051809714ea023c05383f71845029e04b8961001e29c40d789ef0146117c454831b076629849078a6d018237aa047c09712c229dc56280a308be2bfc4de81ab02ba29c4246838914d229bc04780a70ede0df20aec0a308be025c4de8a77035629d43cc896115fe057461188a9076603049a68deb0dd639ba0aec09709162b5c53440a395fe025c0518c170f5e05741ad41658a761afa0aed353005648b2051caff26a6275c57f8c170f5e23fc40388fd02fa4d4c0ae81e92076004c04b802b24ce04744f7816514b6059c17f908f11760b4406b890906f24ca41a18a350145059e47e8529182e1ebc04b831311f60dfc48480730a590596195815d95fe4d4c009817d012e275c933815d0c6a05942218b1714be3d4c06f91390b5905960ae8aff0c824d4c4eb88fd182e23fc0be872b261a004c04b9191071a0e0452d92c5134d05760158aff11fa) (ReplayFast.packedGroup 6 0x91c34e869b127e16ba07ec10d000634548a792f501ba03f40018113804a042206ed2f5023202aa058d2f501561fa413f81130006029497a80ab0162037413f40b1a5ea02ac13f80a50006047c342845b0162153208fc10d004a4bd405280031a2a453c08f8b771189047e0c880c0814b000c195810507ee201c320863525ea02ac13b827f004a047c04a8033027201941f78171014a173208fd2f50156107c13f411984fe1fa4089c03320b9043697a80ab01ef010c075405d8066017207ac003003a002a03ac075016d03be6048c291eee10347b640db81b6010c074ca310afe28ac00780db9372036c2c58a3081b703a406d8a2a81d3159488840db8b0226e2025c0330095034629a923b22520d5a065c95103c625ba060c8c5021100ce01980cb0182032613b816904f100ce06580c101de03d40d88033025e054c0aa827e816b002c32d403381a203dc07a803302d229340648d248067032494880d10196030405a80f7001e036c0499297052a010c2f285f5044a0d2c837843f0066237408440db8182032c13f40d18196030407780f718b63292065c0b522550326060836f0192065413d40c9818204c407781b104660d4a060c059016b01ac05a801301de03040318a108183032407781b106a6032c06081b1034202d42df821d04e9032e0648440818305a40b680c101ee03d41d588768183000c0f340b58006003c24d80cb02da03bc07b8c5b008603d41d58003001e168427080b513d6301406d8a01022203040ab40cb819203dc07a83ab0006003c24d80cb02d221da065c1b1032a05da064c19b03321132005c3f7001502f6001822a8063192c018401b8032006a052c2bd12c500d601a9066813f183c1c1408f91aa25c203cc1c10bde07fc2fa86af04bd01be83e8217043e000c03c807b00de02741248203014a15c476b83550202023c2e581d1013e154c76090e7111a3cd204fd07d042e34fc10f800300f2004c1ea83a1007e15c41aa8101092a172c0e88553138a23d45ae86470a9223ca047c1a3092901de83e872307ea001604e907d0e460f5403b80790882092420f8bb32556027c047800508de02f42728e21081a0fdc71540bd9f9a0fdc3f64005813a2ecc20f907d00f201dc220809f00f601bc12492891e823b9c70b90e70056082c09b8f890fb622340028ec904520a048c2408f8492023a04fc41f20fa027c05e8722813f027483e807700f2110403d806f0492107c5d992892556071c064809f04ed032630381950a9a00ac10580cb03961f6c002881d01a21a5c064882b145903463308ee31f0a08a44468281032e1efa065c20b07aa105c21180cb0fca0fdc70e40cb87ee505a05ed07d014b0fdc096409f859607141718c350cfa02249ff8105222e15dc27c8180811f0f54015808f05960714171820b1c2e37d441289b10d5e131c4a1408f87ee15c2042c69b011d011e3288506808b06949118d7c806f1fec005c031033a00c4074865715c6499c009804516ca011c0f5800b023a00dc2ce400b802600c40748657008a2d9402381eb036a1c8c57180bd1692073c2da800b03360f4c125400b806203a40da80d10026195c5b281eb24ce12e40528b65036a12e457180e90586004c32b81eb25ea499c0058ad2808f01140da80310cae1c8c00981d3247e102402386db0e420a5c3f9816508b9011e02281d30062195c3918409036a48fc009804716921c940b282a2808f2b8c01880e9008a499c08e85dd14a50116018849a806f06f401181b90f22073c261811f0895002e223800b038a0d1c18b4031800600dc31f906d0e46499c009809f008a1a143408030808b1c6c31f80030c661eac1c889c72372067a01bd2f50156021401b800324ce18fc31987ab0026027c13c80450cd22d24466810d11c61ab40f88b8e808b09e431f8003008a011c04f803715c6499c31987ab029e06340ed8c8b02560422042d2f500a3000c0654037823a000c01b860b169218fc00987ab01fe02f401d806d22be044c4e5811907761c8c57192672172014407b81ab010a04f4436813f09e6016209ec7cb027a0dea042c7fb091a0e24042813f068619c20d5c00324ce047401b860b0c7e42e402880f70006057e075805880a300ec036805122be044c4e5811907762b8c85784b90262057c264895715a500de001803b00da04641dd872324ce18fc31987ab0e2e00dc2fa854b0a3a0e9c196825901ee089201bc6330f56004c106868500631a6c2d8402f806200dc0178d8c834f1eac5e0403180623a1a0cfc27900b106763d6849a83270fbc0b9418f884e2da20c6c14f0e49061e012819682ff01640bf832910bd05fe346818d030e05fa0c6c18d012e25840d78a73090e01641918a610d2614fc0358882830f01641918097030e063418a8043014e06ac44184770a7e171c43a88a50ed629820c6c09714e1061e3cf8a7282ff025c53b41798f32228c3a64173a45a0a7a0b5c60f0145059e13f84b082cb16cc125415d81120dfa0a6c6250145052e2f980f081830414998404f802616cc6a240278dc62c44013403f8f72030493b8f5b1e7a052c01f803926ea416a022c055112e00948c2403fa4ce259c7ad8f3d008a10b420b87ef1eb23d245d9804f007e301c0b0414b9eb635dc3dc842b12ce49dc7a840459eb603043dc9277008a3d244b38bb304e6)))) (q (q (ReplayFast.packedGroup 6 0x1fba03fc06518f501ae03287a70d3e004c319863f008601bc3d383d50d0201ac20f80fe80f742f43ff406f80de00c403283d50f4e1a7c34190430006028c10d861100f303f402c406f80ca004c3d383d50d3e23f4340868300d61c9434f8681100e410c00183d501aa184439185b080d724840b5406580ca0f54033c04300062e1a032c3d501ea019497a80150222000c39181a500b1019697a83d500ca49e40558279005a0f5403280ab09e603d40528003065649e434d84eb060a09e44ce811d0006127c1a68a1d05de044a032c0f5010a1d5405280850eaa1e9c34d80f50222004c10686250c46000c3079133013e4444365907f0aba42ec0b3803e80c717bc2fa85e704c63452000c1b50001018655d801d11f901761a0817a808f0abc67c40278e82009a022c61107ce053201bc0030023007c035801080530ad4277851a8023004401480370072007c1fb800f235e41f4955877d00f6218414f40378072189c10b800f036a17842be4029803e00a400892f507ee35f4007805910b20a7a014c06b003f00440148037140a065401c801f24ce003c83e8bb3036a0744090824b0e4601ec69f8b93020a087413b804716ba1df43c280b70ba201145a44047800e12540a88bb511ea505a022c75f01a60b4a01bc00f083d00a600f801124ce00dc10e8217008e011490380b70051011624a80fc8053011c5008111002200dc00f821d04f2019c10f8217036a004c933920700521d2c02288df0292453c009806300ce06d4007805d235e2d843bd81e5106a1202014c08700fe020c014405d972213fc22488ee808f004401b801f043a09e40318067043e085c0da800f0026499c3d686470c7603b40a89207008e063437986f70dea444c11b88df000e4b9c33b89c4808f09e43348b49089e12b45c884fe806f00dc32d401f82fa007a014c45d08fa2e4a00fc011003e00a4007809d24ce1a649118ac7051d00a639e80611d39007e0089173013a007c05a8495042e481c34c401f9afa00460088039023e0404933801f0c02184c3078047042e087c32386490116065402e802901322ecc69f941b282d00a6153802923ee230a02ec195054e00e40458203002601ec83e8141118603341c993ef029202fc44340478202047c04b801f0c1e184c2f28601002200e493383cb00b20a7c916819521464fbc0d48393000a05040b081b102de056c462812f017e038a00fc011023e0404933801f042e4494502805d1766001497a8392803f040408f80110072499c045801f008e01940ca92f504ee014c03681bf0c3200a404c8bb31a7e4fbc1c9806f05c6230a014c27702c206a4066802880cb004401c8101023e022c9338651053e34fc61e828d032a41f40d4824b123e0582023c01f002200e4080811f0116499c023806520fa01e497a827680f3010c13981610352063c066898901924ec2032cd3f175d011e00f80110072040408f808b24ce196c0ca8a01043a087c45c827709ea43f489680070a7e00a45d9941680530dbc1de88c2803f004401c808b00f609c483e801f0052196c10f80e4805301ac008807b20fa010c00f87b1028200e4080811f011609c434480970026499c14f93350caa023461e891d0e56065406c9417072603bc9f780bf096619e412d86df1f41007e008807b20fa01740088039003e01b414f82970e55007e0088039011601ec10f907d04e20392008c1010026499c008821d042e007c323863b0a3221dc0148949010e2674242866f22262b0c48d920706122d1c9f3827f034a04343698e68805309e438f401f8202499c008821f0b4a08745ec8519023e085c00f85f30102021c091828d04f20b8c4af401f8202004410b92670a3230f405b806b022221dc990840725c6087c0098481003e1894229816b088236f44c4401f9ba2116c0b280708023040400992670a3221dc03280290022007c0238ac125c6101c990922d00b201e448f85f7023a2a7c1e640798202499c28c887700ca00a400f80471582101c916840908522b8c24080190026037c05d85ab00f2183c08c40bb90ee164c4c440478202499c28c887700ca00a4571801f0612006408f80130c8a0acc14f922d179e1d3c2038391055617d42d280df00b233a403c87a521e24bd402382cf17b2042c1038a0680f316ac0a5890c80cb0fbc5c986570cb61c8c99086a68053040493385190052195c3918173080d00a697a802924ce040443b85190bea4b8c21485e717b2004c0348065025a017417e85a5088204a4103810b0e7a01e42f880ba8253040408f812924ce048c2d2848107aa1f944a78d8c8053040493392f50a3204ac39e810b0052191431c9113033d00a6933810125ea120408f8ac110ee14649718bd907aa004c0348065025a0bf401485a50882021c1038123096e28bc3f282e303921c247d08f850fb608043da83c11f3104ae080926725ea2f640958197179e067a095c61924ce040443b851900262b04971812b025b01a417e85f682572b0493381010216120400985a5040e28bc3848c1d0c1e33a208fc56f00d604040c9882e823305945d040b587ee02d2086c6f30d7503f64a48278817b00ec01992bc8163000c2e180bc814b029407e800306564bd4055827f0602000c68a811101561fa413b80b1001e20ac3d7869b036e4aac1a482c481630c0408680250162) (ReplayFast.packedGroup 6 0x107c021816f0066058c00c81d700b20a7c13881250e1e00b40118085006d008e14f8125034e008a01bc145137620bc974857f01d22eac5b5402d8032107c02c870f053e09c40928043028a075c0b7803315e61b04007882f092e00b49748fe3085a00da016c019053e01641388125083e003c24b816302b20cac3668093012a00b4021816f006601543714019883e010c00c8329001e1ec200cc3290031008e8b384968033107c028809506de09c4021816f0066058c04282150046174c02d812507860064936861110de1432011c215010a0144139841f04e205bc019927900a601d424d828f07d6230c01185111389016e0518ad9118643f40c183231629015662c812510d2006430a809080a74ebc20f4051883e05bc8b3817e809b000c0ac81630b7900f61ea80b90d6e118423c8e3d12a9004e009889e8073004c5bd4031802603c2016c0130e9500a63d08d06802b00549d48066802b000c4fd8211008603ac021928900060054320854c802b1e9c00a80430eae2c3c5d9840f065a00a400187a700261a14821848b00c500a69448003103a118c002401780060be4005401580864a2400180150026026c2a640158006004c00b804325564a2404e8015005241e488f880104ae1ffa014c083002f004c0298039001a1534587809d176601dc409827320f23a140098d2b0c2a1b6444f86d50052017a00ac7a7002e1d5400a8116802f004c83c88131002005a00ac0830029003600181b1001a00cc090838f00b10036933802d009a1c8c0188033002600f400687c2807b1534036836b007a26740cf402d80120134005802d0e4600c40d8805513ca039c1b585a50892043c09987d508fa0182026c0130062037c1fb926700f900c6018864b005900c60d8803322de1572017c1b1006645ba016c00900161a140188003003a00e4429400b96ee124c0024009905649e40018009091e1234063800b0aba123c24680c7001634543918015152e065c00781b504d244bc3668613267a057a004c48f091a000c063872300160444203836a800b02ac0028009005e0214026860f00720c84174826f005900d641585a6805f009497a80050012000c060402d8006022a004c0dd000b002401b80350156014402d842d073e06a497a800304920014029819501e605642a683d50c9600b4017405b80063f7c06d8205030e3b3a028c037006a4bd41098ea4806b02ac001800904e605bc03b800924ce2ecc1c9402f9d463f843888e288013000c02883d50062044439192f524ce00bc004804d006a31ac21890a1074221dc67484072642102434288531fae151401d812305de030a028d267009a016c028806f19d20bbc08e812280df01bc02d926700120134240846f09c633a2037d2f50315014693380710b4a016c0019267001201440cb803100de1c245178207084901c6933848080df499c0268ce880b74bd49338bd880a34bd493391d9009a000c0288687100e23f402c8877104609fc00a807303d201e4059857680a3499c001851910ee02ac13c80fd019a246c3178454809b01340019268809b000c02c827f010a00543079267006221dc026895d059a042201ad2f50022014401a8db7002202143078003006235d402688fd047d00d60088db50d2a00dc1cf92f5005e352c6d884e3006a360c175805a806b1af4008803725ea352c0388d75023a34d457a80351ad601fc3a0806f0a9e1c446d78885096d01fe0388d75006a35ac008803725ea352c1cf811d006234d404b8877067e1c4445a85f707aa36bc850808102224c8201ac011006e36c40388d75023a00c410f8d35006a0bd419540719b621c2497a8d4b05ca00440188adc80b7415c02d87e10bbe0c3a00fc0331d55001e00f8025000d0186038803e8047008c2638243013d016e133874500fd011e229825106de016a01bd2670013002401b802a801302d4044829f011202d447e8061010a3e6c08e91cf1056011c5c78073066e0022030cf39016a065c762820911fa02247cd91cf1056050c030864b103101864158197001200c404380608113000c10f8f39016a230c0cb821d1d0e0b7417182e505963d947078fa11e06183c0449013258a194427a40b5804a0042051caa505422c9a023ccf9008e3e842738e0e813f111c15788ca811b49e481a408b86ca09da043c085000627ec47e801500720f2c83f855d0c962884571810927fe0f6a03ec57100fa1692042c01101071c84041815d0149020e39080030c1e0cac0828083002631640c3830a8107183c00187210656041400987a70106158c8f38687032e0c2a041c0030e420cac30781050c12004c36a83f701ad01fe30388f080d726e414e894c805b453c3718c592129006641790a30351005e31380a301e61794309806b042a00648c280172512069200cc083005a0064035821500fe021409283050f4e1a1c79884eb2222124a016c06b00320c1403f861104e20a24275802d00d60854042c3270cb5006603f806b042a18442f3832b14f240643c8863f0e360064042828909d613241c2859c810b01ac10a8a790c2603cc5c6406b842e01ac041c641002101ae0358065002a001a035c06b138501fe30980f680d70044032c06b00ca1e9c34f800307f101ae0378043083e01fc032806b07aa000c68a81030c221a1c3c587f5239e20ac83f855d0012)) (q (ReplayFast.packedGroup 5 0xcac360831d053a00b40478001241e050c9dc8a7d000e2aac04283e700e5002600a829d001227f45504009863a1bbc00a800911561c32004c879005600248e7814311fa117c8da4015863a00540474013802625ba00ac02d007d004e02c801700260dc44ca40138046006414f801713260c74013835900b2004c4ca80151306260406582ad022a201440883350442339a009c019053e008c4c9802706b20dec4c1812700262e3c43e81431c7a20249d489870276001c4188a870cfe02a423080c48027260c18e880906ba04ec2f481430036028400985931319005e00c8993004e005c3cc86c100460c7414f813b004222ac42e8845005a4f340a18e3d2752261c003867f08c20622016c5370a6a001c9d4814280433dd491d81430a6e4ea400340178046009c14f86c1063a1d04000814327724f34003853b002e2644010898d08c64552010c107234600841f588fc8003041c00c8e3d0f5e4ea40da8ef70d3e136c4b68001011a044424f805708061544292402780d6252a011c951004626e40218a31003228bc3608019145e0d640218a3100b20dbc50d8729001e050c4a28b8f035e1bc4559802f10120c540058a270faa3504068402386b2008c0138142802f122c00b4027803228bc3d0818512a1008e0118009053d008e14f8141003228bc18a832b004628c43608799005a2e3c0708589004e00ec08d80bd01f617ac71e8a27028606b4068402d803228bc0118a310d8205041bd829f06560c541ac802d1c7a1ebc9d48389221a001c2b2803d0062289c376853726b205e445587750e4e21744228189148100c63d78ef7209e01742f5402d803228bc3cc86c106560c540a181ad0b064ee40688007144e359438191a312a228a4511847122a9008e00c829f06560c54517835900b20dc450d81270046050c0d6887d171e202451380a10036004c2c98a2880474ea400ec065000d006e63d845f1bd5006600880f5066d005e053868518f6499c00c83ef17fe092c04280730d0a01a401c93a900364aac00b401b80320fbc5ff824b00d21a1401c92f50b9a061c00d804b008e09e200dc3ef17fe02b4320863500162504184813502e90066342801b0c96006402283d68033410c3d787a700360064526401ba0861ebc3d3801900661a1400d801d10ee2e0c04c401d806616ac01a80310802013a00cc0330082012407c80178b5621da005c41f001e002c1fb841f009a0062005c019000a000c02c8271002e001c0058475024a050a00bc019002e0014231841f0032000c02c836f04e223f40b78033024a02c403d9267000602140398147171d005e325863f003a18cc40380168033) (q (ReplayFast.packedGroup 3 0x1414e83391306264c0c189811012008c002813b0046001414f80590002006414e89930dda010c19c836f1306060c4c0831d0e521b041ac800f005e00b400581790aca007c2b5400580b200041b7804300460d6400c800f02862d9c4b780cf035e0ce4552831d0d8229f40c18aab15422024017808f001603443ea93d080030a7c011835900320164009829d00020dc44df80cf154a049c01481431c7a2aa42338005091e0072000c02300260a744df802300260a7400c8ab500460c74009829d053e0ce4360879900124f340a18e3d275200045548007011e11b41da83e10041002600c835900460a7c00983390012) (ReplayFast.packedGroup 1 0x440018025000a0a7c0008059015e003497a82e904fd001600c829f014a0006084801900b2008c000804306de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32596 : (runProg 6 (evenMask 217) (s32596,get4 s32596 0) p32596).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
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
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h38 h68 h72 h76 h88 h90 h96 h102 h108 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32596 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3569,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z969,Z5216,Z969,Z969⟩,⟨Z1912,Z6136,Z1912,Z1912⟩,⟨Z2541,(R Z7113 u108 108),Z2541,Z2541⟩⟩,⟨⟨(R u65 Z233 65),Z3767,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1129,Z5379,Z1129,Z1129⟩,⟨Z2047,Z6408,Z2047,Z2047⟩,⟨(R u127 Z2834 127),Z7247,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4300,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1371,(R Z5583 u90 90),Z1371,Z1371⟩,⟨Z2179,Z6604,Z2179,Z2179⟩,⟨(R u127 Z3062 127),Z7589,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4827 u32 32) u72 72) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1552 u90 90) u96 96),Z5775,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u38 Z2363 38),Z6984,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3252 127),Z7729,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3637,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,(R (R Z5258 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u38 Z1935 38),Z6184,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z7150 u118 118),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z3858,(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨(R u24 Z1192 24),(R (R Z5432 u32 32) u96 96),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2104,Z6450,Z2104,Z2104⟩,⟨Z2912,(R Z7273 u108 108),Z2912,Z2912⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R (R Z4524 u32 32) u96 96),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨(R (R Z1420 u12 12) u32 32),(R (R Z5656 u32 32) u96 96),(R (R Z1420 u12 12) u32 32),(R (R Z1420 u12 12) u32 32)⟩,⟨Z2235,(R Z6674 u108 108),Z2235,Z2235⟩,⟨(R u116 Z3112 116),(R Z7621 u118 118),(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4877 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1723 38),Z5839,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R Z2395 u102 102),Z7008,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3270 63),Z7753,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3683,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1071,Z5287,Z1071,Z1071⟩,⟨Z2001,Z6218,Z2001,Z2001⟩,⟨(R u116 Z2685 116),(R Z7172 u118 118),(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨(R u1 Z414 1),Z3882,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1283 u90 90),(R Z5514 u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2133,Z6498,Z2133,Z2133⟩,⟨Z2978,Z7333,Z2978,Z2978⟩⟩,⟨⟨Z671,Z4638,Z671,Z671⟩,⟨Z1480,(R (R Z5726 u32 32) u96 96),Z1480,Z1480⟩,⟨(R Z2266 u12 12),Z6905,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3177,(R Z7650 u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5102 u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1789,Z6038,Z1789,Z1789⟩,⟨Z2476,(R (R Z7029 u108 108) u118 118),Z2476,Z2476⟩,⟨Z3412,(R Z7798 u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3726,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1090 24),(R (R Z5341 u32 32) u96 96),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R u38 Z2031 38),(R Z6286 u118 118),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u49 Z2706 49),Z7223,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z478,Z4152,Z478,Z478⟩,⟨Z1301,(R Z5543 u90 90),Z1301,Z1301⟩,⟨Z2149,Z6548,Z2149,Z2149⟩,⟨(R Z3013 u90 90),Z7445,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z710,(R (R (R Z4788 u32 32) u72 72) u96 96),Z710,Z710⟩,⟨Z1509,(R (R Z5742 u32 32) u96 96),Z1509,Z1509⟩,⟨Z2345,Z6939,Z2345,Z2345⟩,⟨(R Z3224 u118 118),(R Z7687 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z917,Z5153,Z917,Z917⟩,⟨(R (R Z1843 u4 4) u52 52),(R Z6096 u118 118),(R (R Z1843 u4 4) u52 52),(R (R Z1843 u4 4) u52 52)⟩,⟨(R u49 Z2524 49),Z7067,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3493,Z7829,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3578,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u24 Z975 24),(R Z5225 u90 90),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R Z1922 u102 102),Z6146,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2549 49),(R Z7123 u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z244,Z3813,Z244,Z244⟩,⟨Z1168,Z5397,Z1168,Z1168⟩,⟨Z2061,Z6416,Z2061,Z2061⟩,⟨(R u127 Z2846 127),Z7251,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4378 u32 32) u90 90) u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1387,(R (R Z5598 u32 32) u96 96),Z1387,Z1387⟩,⟨(R Z2183 u108 108),(R Z6622 u118 118),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3087,Z7593,Z3087,Z3087⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z4852 u32 32) u72 72) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5781,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2367,Z6992,Z2367,Z2367⟩,⟨(R u127 Z3256 127),(R Z7739 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3644,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1046,(R (R Z5263 u32 32) u96 96),Z1046,Z1046⟩,⟨(R u38 Z1939 38),Z6192,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u113 Z2632 113),Z7154,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3862,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u24 Z1201 24),(R (R Z5456 u32 32) u96 96),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2109,Z6464,Z2109,Z2109⟩,⟨(R u113 Z2940 113),(R Z7278 u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4536 u32 32) u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u76 Z1440 76),(R (R Z5661 u32 32) u96 96),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R Z2240 u108 108),(R Z6694 u118 118),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3128 63),(R Z7628 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4883 u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1759 u102 102),Z5854,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2399 u102 102),Z7012,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3293 127),Z7758,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3697,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1076,Z5294,Z1076,Z1076⟩,⟨Z2007,Z6232,Z2007,Z2007⟩,⟨(R u116 Z2689 116),Z7191,(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨(R u65 Z437 65),(R Z3978 u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1289,(R (R (R Z5521 u32 32) u90 90) u96 96),Z1289,Z1289⟩,⟨Z2137,(R Z6514 u108 108),Z2137,Z2137⟩,⟨Z2986,(R Z7360 u118 118),Z2986,Z2986⟩⟩,⟨⟨Z693,Z4716,Z693,Z693⟩,⟨Z1491,(R (R Z5730 u32 32) u96 96),Z1491,Z1491⟩,⟨Z2315,Z6909,Z2315,Z2315⟩,⟨Z3197,(R Z7662 u108 108),Z3197,Z3197⟩⟩,⟨⟨Z885,(R (R Z5138 u32 32) u96 96),Z885,Z885⟩,⟨Z1800,Z6056,Z1800,Z1800⟩,⟨Z2494,Z7040,Z2494,Z2494⟩,⟨Z3451,Z7807,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),Z3738,(R u76 (R u68 Z182 68) 76),(R u76 (R u68 Z182 68) 76)⟩,⟨Z1095,(R (R Z5365 u32 32) u96 96),Z1095,Z1095⟩,⟨Z2035,Z6306,Z2035,Z2035⟩,⟨(R u113 Z2739 113),Z7229,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z483 u12 12),Z4170,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1305,(R Z5559 u90 90),Z1305,Z1305⟩,⟨Z2153,Z6556,Z2153,Z2153⟩,⟨(R Z3017 u90 90),(R Z7459 u118 118),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z714,(R Z4795 u72 72),Z714,Z714⟩,⟨Z1520,(R (R Z5746 u32 32) u96 96),Z1520,Z1520⟩,⟨(R u38 Z2350 38),Z6962,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R Z3228 u118 118),(R Z7692 u108 108),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z940,Z5186,Z940,Z940⟩,⟨(R u68 Z1848 68),Z6106,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u113 Z2528 113),Z7097,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3500,(R Z7836 u108 108),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u116 Z1000 116),(R Z5230 u90 90),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨(R u38 Z1927 38),Z6154,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u116 (R u113 Z2570 113) 116),Z7131,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩⟩,⟨⟨(R u38 Z263 38),Z3828,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R Z1179 u88 88),Z5406,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2077 u102 102),Z6426,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u127 Z2852 127),Z7256,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4428 u32 32) u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1392,(R (R Z5603 u32 32) u96 96),Z1392,Z1392⟩,⟨(R Z2188 u108 108),(R Z6634 u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3095 u52 52),(R Z7600 u108 108),(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4856 u32 32) u72 72) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5788,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2378,(R Z6996 u108 108),Z2378,Z2378⟩,⟨(R u127 Z3260 127),(R Z7743 u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3652,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1053,(R (R Z5267 u32 32) u96 96),Z1053,Z1053⟩,⟨(R u38 Z1943 38),Z6200,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u113 Z2636 113),Z7159,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3873,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1256,(R (R Z5460 u32 32) u96 96),Z1256,Z1256⟩,⟨Z2115,(R Z6474 u108 108),Z2115,Z2115⟩,⟨(R u113 Z2952 113),(R Z7286 u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4544 u32 32) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1465,(R (R Z5710 u32 32) u96 96),Z1465,Z1465⟩,⟨Z2245,Z6891,Z2245,Z2245⟩,⟨(R u127 Z3153 127),(R Z7638 u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4898 u72 72),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1763 u102 102),Z5859,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7017 u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3316 u96 96),(R Z7764 u118 118),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3710,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u24 Z1080 24),Z5307,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2015,Z6252,Z2015,Z2015⟩,⟨(R u116 Z2693 116),(R Z7197 u108 108),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4018 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1293,(R (R (R Z5534 u32 32) u90 90) u96 96),Z1293,Z1293⟩,⟨Z2141,Z6530,Z2141,Z2141⟩,⟨Z2992,(R (R Z7390 u108 108) u118 118),Z2992,Z2992⟩⟩,⟨⟨Z697,(R (R (R Z4773 u32 32) u72 72) u96 96),Z697,Z697⟩,⟨Z1495,(R (R Z5734 u32 32) u96 96),Z1495,Z1495⟩,⟨Z2326,Z6916,Z2326,Z2326⟩,⟨Z3203,(R Z7668 u108 108),Z3203,Z3203⟩⟩,⟨⟨Z889,(R (R Z5143 u32 32) u96 96),Z889,Z889⟩,⟨Z1815,Z6070,Z1815,Z1815⟩,⟨(R Z2503 u108 108),Z7044,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3456,(R Z7813 u118 118),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3758,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1110,(R (R Z5369 u32 32) u96 96),Z1110,Z1110⟩,⟨Z2039,Z6324,Z2039,Z2039⟩,⟨(R Z2750 u118 118),(R Z7236 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4210 u32 32) u96 96),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1311,(R Z5566 u90 90),Z1311,Z1311⟩,⟨Z2157,Z6568,Z2157,Z2157⟩,⟨(R u63 Z3037 63),Z7568,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z718,(R Z4807 u72 72),Z718,Z718⟩,⟨Z1535,(R (R Z5750 u32 32) u96 96),Z1535,Z1535⟩,⟨Z2355,Z6972,Z2355,Z2355⟩,⟨(R u63 Z3234 63),Z7705,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z950,Z5198,Z950,Z950⟩,⟨(R u116 Z1856 116),Z6120,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u113 Z2532 113),Z7101,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3525,(R Z7845 u108 108),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3602,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1010 68),(R (R Z5236 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u38 Z1931 38),Z6170,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2577 113),Z7136,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3843,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u24 Z1185 24),(R Z5419 u90 90),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R Z2081 u72 72),Z6434,(R Z2081 u72 72),(R Z2081 u72 72)⟩,⟨(R Z2880 u52 52),Z7264,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u76 (R u68 Z602 68) 76),(R (R Z4472 u32 32) u96 96),(R u76 (R u68 Z602 68) 76),(R u76 (R u68 Z602 68) 76)⟩,⟨Z1398,(R (R Z5607 u32 32) u96 96),Z1398,Z1398⟩,⟨Z2212,Z6652,Z2212,Z2212⟩,⟨Z3101,Z7611,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z747 79),(R Z4861 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5825,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2386,Z7001,Z2386,Z2386⟩,⟨(R u63 Z3265 63),Z7748,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3672,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1063,Z5273,Z1063,Z1063⟩,⟨Z1977,Z6210,Z1977,Z1977⟩,⟨(R u116 Z2681 116),(R (R Z7165 u108 108) u118 118),(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨(R u24 Z369 24),Z3878,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1274,Z5484,Z1274,Z1274⟩,⟨Z2122,Z6490,Z2122,Z2122⟩,⟨(R u113 Z2958 113),Z7320,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4552 u32 32) u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1470,(R (R Z5714 u32 32) u96 96),Z1470,Z1470⟩,⟨Z2253,(R Z6899 u118 118),Z2253,Z2253⟩,⟨(R u127 Z3164 127),Z7645,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5062 u32 32) u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1772,Z5871,Z1772,Z1772⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7022 u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3324,(R (R Z7789 u108 108) u118 118),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3719,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1086,(R Z5327 u90 90),Z1086,Z1086⟩,⟨Z2027,Z6266,Z2027,Z2027⟩,⟨(R u116 Z2697 116),Z7217,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z455,(R Z4038 u72 72),Z455,Z455⟩,⟨Z1297,(R (R (R Z5538 u32 32) u90 90) u96 96),Z1297,Z1297⟩,⟨Z2145,Z6540,Z2145,Z2145⟩,⟨Z3003,Z7426,Z3003,Z3003⟩⟩,⟨⟨Z705,(R Z4780 u72 72),Z705,Z705⟩,⟨Z1500,(R (R Z5738 u32 32) u96 96),Z1500,Z1500⟩,⟨Z2330,(R Z6927 u108 108),Z2330,Z2330⟩,⟨Z3215,(R Z7678 u108 108),Z3215,Z3215⟩⟩,⟨⟨(R Z912 u90 90),(R (R Z5147 u32 32) u96 96),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨Z1820,(R Z6082 u108 108),Z1820,Z1820⟩,⟨(R u49 Z2510 49),Z7052,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3467,(R Z7823 u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3762,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1125 u88 88) u118 118),Z5374,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R u38 Z2043 38),Z6348,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z2775,Z7241,Z2775,Z2775⟩⟩,⟨⟨(R u76 Z500 76),Z4274,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1363,(R Z5572 u90 90),Z1363,Z1363⟩,⟨Z2168,(R Z6582 u108 108),Z2168,Z2168⟩,⟨(R u127 Z3051 127),Z7581,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z722,(R (R Z4820 u72 72) u90 90),Z722,Z722⟩,⟨(R (R Z1548 u90 90) u96 96),Z5768,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u38 Z2359 38),Z6978,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3248 127),(R Z7716 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z964,(R Z5208 u90 90),Z964,Z964⟩,⟨Z1871,Z6128,Z1871,Z1871⟩,⟨(R u113 Z2536 113),Z7107,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3572,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z970,(R Z5222 u90 90),Z970,Z970⟩,⟨(R Z1918 u102 102),Z6138,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2546 49),Z7117,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3773,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1130 24),Z5380,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2048,Z6410,Z2048,Z2048⟩,⟨(R u127 Z2837 127),Z7248,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4306,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1375,(R Z5585 u90 90),Z1375,Z1375⟩,⟨Z2180,(R Z6610 u108 108),Z2180,Z2180⟩,⟨(R u127 Z3063 127),Z7590,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4838 u32 32) u72 72) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5777,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2364,Z6985,Z2364,Z2364⟩,⟨(R u127 Z3253 127),Z7733,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3639,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1025,(R (R Z5260 u32 32) u96 96),Z1025,Z1025⟩,⟨(R u38 Z1936 38),Z6186,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z7151,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨Z300,Z3859,Z300,Z300⟩,⟨(R u24 Z1194 24),Z5436,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2105,Z6452,Z2105,Z2105⟩,⟨(R u49 Z2920 49),Z7274,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z618,(R (R Z4528 u32 32) u96 96),Z618,Z618⟩,⟨(R u76 Z1428 76),(R (R Z5657 u32 32) u96 96),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R Z2236 u108 108),(R (R Z6682 u108 108) u118 118),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u116 Z3115 116),Z7622,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4879 u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u38 Z1724 38),Z5841,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R Z2396 u102 102),Z7009,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3272 63),(R Z7754 u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3684,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1072,Z5288,Z1072,Z1072⟩,⟨Z2002,(R Z6226 u118 118),Z2002,Z2002⟩,⟨(R u116 Z2686 116),Z7177,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R u1 Z415 1),Z3883,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1285 u90 90),(R Z5516 u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2134,Z6500,Z2134,Z2134⟩,⟨Z2980,Z7342,Z2980,Z2980⟩⟩,⟨⟨Z688,Z4674,Z688,Z688⟩,⟨Z1481,(R (R Z5727 u32 32) u96 96),Z1481,Z1481⟩,⟨(R Z2268 u12 12),Z6906,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3194,Z7651,Z3194,Z3194⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5104 u32 32) u90 90) u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1791,Z6042,Z1791,Z1791⟩,⟨Z2477,(R Z7030 u108 108),Z2477,Z2477⟩,⟨Z3417,Z7799,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),Z3729,(R u76 (R u68 Z175 68) 76),(R u76 (R u68 Z175 68) 76)⟩,⟨(R u24 Z1091 24),Z5345,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R u38 Z2032 38),Z6290,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u49 Z2707 49),Z7226,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z480 u12 12),Z4158,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1302,(R Z5544 u90 90),Z1302,Z1302⟩,⟨Z2150,(R Z6550 u108 108),Z2150,Z2150⟩,⟨(R Z3014 u90 90),Z7446,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z711,(R Z4789 u72 72),Z711,Z711⟩,⟨Z1510,(R (R Z5743 u32 32) u96 96),Z1510,Z1510⟩,⟨Z2347,(R Z6941 u108 108),Z2347,Z2347⟩,⟨(R Z3225 u118 118),Z7689,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z922,Z5172,Z922,Z922⟩,⟨(R (R Z1844 u4 4) u52 52),Z6098,(R (R Z1844 u4 4) u52 52),(R (R Z1844 u4 4) u52 52)⟩,⟨(R u113 Z2525 113),Z7081,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3495,(R Z7832 u118 118),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3579,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z981 24),(R Z5227 u90 90),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z1923,Z6148,Z1923,Z1923⟩,⟨(R u49 Z2550 49),Z7127,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z247,Z3816,Z247,Z247⟩,⟨Z1171,Z5399,Z1171,Z1171⟩,⟨Z2062,Z6418,Z2062,Z2062⟩,⟨(R u127 Z2847 127),(R Z7252 u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4380 u32 32) u90 90) u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1388,(R (R Z5600 u32 32) u96 96),Z1388,Z1388⟩,⟨(R Z2184 u108 108),(R Z6624 u118 118),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3092 u52 52),(R Z7595 u118 118),(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨(R u15 Z737 15),(R (R (R Z4853 u32 32) u72 72) u96 96),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5783,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u38 Z2368 38),Z6993,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3257 127),Z7740,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z35,Z3647,Z35,Z35⟩,⟨Z1048,(R (R Z5264 u32 32) u96 96),Z1048,Z1048⟩,⟨(R u38 Z1940 38),Z6194,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u113 Z2633 113),(R Z7156 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3863,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1235,(R (R Z5457 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2110,Z6466,Z2110,Z2110⟩,⟨(R u113 Z2943 113),Z7282,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4538 u32 32) u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R Z5662 u32 32) u96 96),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2241,(R Z6696 u118 118),Z2241,Z2241⟩,⟨(R u63 Z3140 63),Z7629,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4887 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1760 u102 102),Z5855,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2400 u102 102),(R Z7014 u118 118),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3295 127),(R Z7759 u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3703,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1077 24),Z5296,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2009,Z6234,Z2009,Z2009⟩,⟨(R u116 Z2690 116),Z7192,(R u116 Z2690 116),(R u116 Z2690 116)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4006 u32 32) u72 72) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1290,(R Z5525 u90 90),Z1290,Z1290⟩,⟨Z2138,(R Z6516 u108 108),Z2138,Z2138⟩,⟨Z2989,Z7370,Z2989,Z2989⟩⟩,⟨⟨Z694,(R Z4753 u72 72),Z694,Z694⟩,⟨Z1492,(R (R Z5731 u32 32) u96 96),Z1492,Z1492⟩,⟨Z2316,Z6910,Z2316,Z2316⟩,⟨Z3198,Z7663,Z3198,Z3198⟩⟩,⟨⟨Z886,(R (R Z5140 u32 32) u96 96),Z886,Z886⟩,⟨Z1812,Z6058,Z1812,Z1812⟩,⟨Z2495,Z7041,Z2495,Z2495⟩,⟨Z3452,(R Z7808 u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z187 68) 76),Z3739,(R u76 (R u68 Z187 68) 76),(R u76 (R u68 Z187 68) 76)⟩,⟨Z1096,(R (R Z5366 u32 32) u96 96),Z1096,Z1096⟩,⟨Z2036,Z6310,Z2036,Z2036⟩,⟨(R u113 Z2743 113),Z7230,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z484,Z4176,Z484,Z484⟩,⟨Z1306,(R Z5560 u90 90),Z1306,Z1306⟩,⟨Z2154,(R Z6562 u118 118),Z2154,Z2154⟩,⟨Z3018,(R Z7472 u118 118),Z3018,Z3018⟩⟩,⟨⟨Z715,(R Z4796 u72 72),Z715,Z715⟩,⟨(R Z1522 u32 32),(R (R Z5747 u32 32) u96 96),(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨Z2351,Z6964,Z2351,Z2351⟩,⟨(R Z3229 u118 118),Z7693,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z941,Z5188,Z941,Z941⟩,⟨(R u116 Z1850 116),Z6108,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u113 Z2529 113),Z7098,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3517,Z7839,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3593,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1004 68),(R Z5231 u90 90),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u38 Z1928 38),(R Z6162 u118 118),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u116 (R u113 Z2571 113) 116),(R Z7132 u108 108),(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩⟩,⟨⟨Z281,Z3829,Z281,Z281⟩,⟨(R Z1180 u88 88),Z5412,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R Z2078 u72 72) u102 102),Z6428,(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨Z2855,Z7258,Z2855,Z2855⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),(R (R Z4469 u32 32) u96 96),(R u76 (R u68 Z593 68) 76),(R u76 (R u68 Z593 68) 76)⟩,⟨Z1393,(R (R Z5604 u32 32) u96 96),Z1393,Z1393⟩,⟨Z2189,(R Z6636 u108 108),Z2189,Z2189⟩,⟨(R Z3096 u52 52),Z7604,(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z4857 u32 32) u72 72) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5819,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2380,Z6997,Z2380,Z2380⟩,⟨(R u127 Z3261 127),Z7744,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3654,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1057,Z5269,Z1057,Z1057⟩,⟨(R u38 Z1944 38),Z6202,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u116 Z2678 116),(R Z7161 u118 118),(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨(R u79 Z346 79),Z3874,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1259,(R (R Z5461 u32 32) u96 96),Z1259,Z1259⟩,⟨Z2116,(R Z6476 u108 108),Z2116,Z2116⟩,⟨(R u113 Z2953 113),(R Z7288 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4546 u32 32) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1466,(R (R Z5711 u32 32) u96 96),Z1466,Z1466⟩,⟨Z2247,Z6893,Z2247,Z2247⟩,⟨(R u127 Z3154 127),Z7642,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4899 u72 72),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1765,Z5862,Z1765,Z1765⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7018,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3317,Z7765,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3713,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1082,Z5308,Z1082,Z1082⟩,⟨Z2016,Z6254,Z2016,Z2016⟩,⟨(R u116 Z2694 116),(R Z7200 u118 118),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4030 u72 72),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1294,(R (R (R Z5535 u32 32) u90 90) u96 96),Z1294,Z1294⟩,⟨Z2142,Z6532,Z2142,Z2142⟩,⟨Z2994,Z7413,Z2994,Z2994⟩⟩,⟨⟨Z702,(R Z4774 u72 72),Z702,Z702⟩,⟨Z1496,(R (R Z5735 u32 32) u96 96),Z1496,Z1496⟩,⟨Z2327,Z6919,Z2327,Z2327⟩,⟨Z3209,(R Z7671 u118 118),Z3209,Z3209⟩⟩,⟨⟨Z902,(R (R Z5144 u32 32) u96 96),Z902,Z902⟩,⟨Z1817,Z6072,Z1817,Z1817⟩,⟨Z2504,Z7046,Z2504,Z2504⟩,⟨Z3458,Z7814,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3759,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1119,(R (R Z5370 u32 32) u96 96),Z1119,Z1119⟩,⟨Z2040,(R Z6330 u108 108),Z2040,Z2040⟩,⟨(R u38 Z2767 38),Z7237,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨Z492,(R (R Z4212 u32 32) u96 96),Z492,Z492⟩,⟨Z1313,(R Z5567 u90 90),Z1313,Z1313⟩,⟨Z2158,Z6570,Z2158,Z2158⟩,⟨(R u127 Z3045 127),Z7571,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z719,(R (R (R (R Z4815 u32 32) u72 72) u90 90) u96 96),Z719,Z719⟩,⟨Z1536,(R (R Z5751 u32 32) u96 96),Z1536,Z1536⟩,⟨(R u38 Z2356 38),Z6974,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3237 63),(R Z7707 u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z951,Z5200,Z951,Z951⟩,⟨(R u68 Z1857 68),Z6122,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u113 Z2533 113),(R Z7102 u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3536,(R (R Z7848 u108 108) u118 118),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3613,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u116 Z1011 116),(R (R Z5247 u32 32) u96 96),(R u116 Z1011 116),(R u116 Z1011 116)⟩,⟨(R u38 Z1932 38),Z6172,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2594,Z7144,Z2594,Z2594⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3847,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u24 Z1186 24),(R (R (R Z5420 u32 32) u90 90) u96 96),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R (R Z2082 u72 72) u102 102),(R Z6442 u118 118),(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨(R u116 Z2891 116),Z7265,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u76 Z603 76),(R (R Z4514 u32 32) u96 96),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1403,Z5639,Z1403,Z1403⟩,⟨Z2214,(R Z6654 u108 108),Z2214,Z2214⟩,⟨(R u116 Z3106 116),(R Z7613 u108 108),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4862 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5832,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2387,Z7002,Z2387,Z2387⟩,⟨(R u63 Z3266 63),(R Z7749 u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3675,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1064,Z5275,Z1064,Z1064⟩,⟨Z1978,Z6212,Z1978,Z1978⟩,⟨(R u116 Z2682 116),(R Z7166 u108 108),(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R u24 Z373 24),Z3879,(R u24 Z373 24),(R u24 Z373 24)⟩,⟨Z1277,Z5486,Z1277,Z1277⟩,⟨Z2125,Z6492,Z2125,Z2125⟩,⟨Z2961,Z7322,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z659 79),Z4558,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1471,(R (R Z5715 u32 32) u96 96),Z1471,Z1471⟩,⟨Z2254,Z6900,Z2254,Z2254⟩,⟨(R u127 Z3165 127),Z7646,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5063,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1782,Z6030,Z1782,Z1782⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7023,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3325,(R Z7790 u108 108),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3721,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1087 24),(R (R (R Z5329 u32 32) u90 90) u96 96),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2028,Z6270,Z2028,Z2028⟩,⟨(R u116 Z2698 116),Z7218,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨Z459,(R Z4046 u72 72),Z459,Z459⟩,⟨Z1298,(R (R (R Z5539 u32 32) u90 90) u96 96),Z1298,Z1298⟩,⟨Z2146,Z6542,Z2146,Z2146⟩,⟨Z3005,(R Z7432 u118 118),Z3005,Z3005⟩⟩,⟨⟨Z706,(R Z4781 u72 72),Z706,Z706⟩,⟨Z1505,(R (R Z5739 u32 32) u96 96),Z1505,Z1505⟩,⟨Z2339,(R Z6930 u118 118),Z2339,Z2339⟩,⟨Z3216,(R (R Z7680 u108 108) u118 118),Z3216,Z3216⟩⟩,⟨⟨Z913,Z5150,Z913,Z913⟩,⟨Z1823,Z6086,Z1823,Z1823⟩,⟨(R u49 Z2514 49),Z7056,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3488,(R (R Z7825 u108 108) u118 118),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3763,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1126 u88 88) u118 118),Z5375,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R u38 Z2044 38),Z6402,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2806,(R Z7243 u108 108),Z2806,Z2806⟩⟩,⟨⟨(R Z510 u90 90),Z4276,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1364,(R Z5573 u90 90),Z1364,Z1364⟩,⟨Z2169,Z6586,Z2169,Z2169⟩,⟨(R u127 Z3056 127),Z7584,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z723,(R (R Z4822 u72 72) u90 90),Z723,Z723⟩,⟨(R (R Z1549 u90 90) u96 96),Z5769,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2360,(R Z6980 u118 118),Z2360,Z2360⟩,⟨(R u127 Z3249 127),Z7717,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z965,Z5209,Z965,Z965⟩,⟨(R u38 Z1873 38),Z6130,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2537 113),Z7108,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3574,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u24 Z971 24),(R Z5223 u90 90),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R Z1919 u102 102),Z6142,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2547 49),Z7118,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3774,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1155,Z5393,Z1155,Z1155⟩,⟨Z2049,Z6412,Z2049,Z2049⟩,⟨(R u127 Z2840 127),Z7249,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4326 u32 32) u96 96),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1376,(R (R Z5587 u32 32) u96 96),Z1376,Z1376⟩,⟨Z2181,Z6614,Z2181,Z2181⟩,⟨Z3068,Z7591,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z4849 u32 32) u72 72) u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5778,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u38 Z2365 38),(R Z6987 u108 108),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3254 127),Z7734,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3641,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1037,(R (R Z5261 u32 32) u96 96),Z1037,Z1037⟩,⟨(R u38 Z1937 38),Z6188,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z7152,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨(R u15 Z308 15),Z3860,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u24 Z1195 24),(R (R Z5443 u32 32) u96 96),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2107,Z6454,Z2107,Z2107⟩,⟨(R u49 Z2921 49),(R Z7276 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4530 u32 32) u96 96),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1429,(R (R Z5659 u32 32) u96 96),Z1429,Z1429⟩,⟨(R Z2237 u108 108),(R Z6686 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3120 u108 108),(R (R Z7625 u108 108) u118 118),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4880 u72 72),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u38 Z1725 38),Z5848,(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨Z2397,Z7010,Z2397,Z2397⟩,⟨(R u127 Z3291 127),Z7755,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3686,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1074,Z5292,Z1074,Z1074⟩,⟨Z2004,(R Z6228 u118 118),Z2004,Z2004⟩,⟨(R u116 Z2687 116),Z7181,(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨(R u1 Z426 1),Z3884,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1286 u90 90),(R Z5517 u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2135,Z6502,Z2135,Z2135⟩,⟨Z2981,Z7355,Z2981,Z2981⟩⟩,⟨⟨Z690,Z4680,Z690,Z690⟩,⟨Z1482,(R (R Z5728 u32 32) u96 96),Z1482,Z1482⟩,⟨Z2295,Z6907,Z2295,Z2295⟩,⟨Z3195,(R Z7658 u118 118),Z3195,Z3195⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5116 u32 32) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1796,Z6050,Z1796,Z1796⟩,⟨Z2478,(R Z7032 u118 118),Z2478,Z2478⟩,⟨Z3418,(R Z7801 u118 118),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z176 68) 76),Z3733,(R u76 (R u68 Z176 68) 76),(R u76 (R u68 Z176 68) 76)⟩,⟨(R u24 Z1092 24),(R (R Z5352 u32 32) u96 96),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R u38 Z2033 38),Z6292,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u49 Z2719 49),Z7227,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z481 u12 12),Z4160,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1303,(R Z5545 u90 90),Z1303,Z1303⟩,⟨Z2151,(R Z6552 u108 108),Z2151,Z2151⟩,⟨(R Z3015 u90 90),(R Z7448 u108 108),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z712,(R Z4791 u72 72),Z712,Z712⟩,⟨Z1518,(R (R Z5744 u32 32) u96 96),Z1518,Z1518⟩,⟨Z2348,(R Z6944 u118 118),Z2348,Z2348⟩,⟨Z3226,Z7690,Z3226,Z3226⟩⟩,⟨⟨Z934,Z5179,Z934,Z934⟩,⟨Z1845,Z6102,Z1845,Z1845⟩,⟨(R u113 Z2526 113),Z7095,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3496,(R Z7833 u108 108),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3585,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z998,(R Z5228 u90 90),Z998,Z998⟩,⟨(R u38 Z1925 38),(R Z6150 u108 108),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u49 Z2551 49),Z7129,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z261,Z3817,Z261,Z261⟩,⟨(R Z1176 u88 88),Z5401,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2064,Z6422,Z2064,Z2064⟩,⟨(R u127 Z2849 127),Z7253,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4419 u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1389,(R (R Z5601 u32 32) u96 96),Z1389,Z1389⟩,⟨(R Z2185 u108 108),Z6626,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3093 u52 52),Z7596,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4854 u32 32) u72 72) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5784,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2375,Z6994,Z2375,Z2375⟩,⟨(R u127 Z3258 127),Z7741,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3649,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1051,(R (R Z5265 u32 32) u96 96),Z1051,Z1051⟩,⟨(R u38 Z1941 38),Z6196,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u113 Z2634 113),Z7157,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3866,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1236,(R (R Z5458 u32 32) u96 96),Z1236,Z1236⟩,⟨Z2112,Z6468,Z2112,Z2112⟩,⟨(R u113 Z2946 113),(R Z7283 u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4540 u32 32) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1447,Z5699,Z1447,Z1447⟩,⟨Z2243,Z6698,Z2243,Z2243⟩,⟨(R u127 Z3151 127),(R Z7632 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4890 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1761 u102 102),Z5857,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7015,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3296 127),(R (R Z7761 u108 108) u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨Z88,Z3704,Z88,Z88⟩,⟨(R u24 Z1078 24),Z5299,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2010,Z6242,Z2010,Z2010⟩,⟨(R u116 Z2691 116),Z7193,(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4008 u32 32) u72 72) u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1291,(R Z5531 u90 90),Z1291,Z1291⟩,⟨Z2139,Z6518,Z2139,Z2139⟩,⟨Z2990,(R Z7378 u108 108),Z2990,Z2990⟩⟩,⟨⟨Z695,(R (R (R Z4757 u32 32) u72 72) u96 96),Z695,Z695⟩,⟨Z1493,(R (R Z5732 u32 32) u96 96),Z1493,Z1493⟩,⟨Z2318,(R Z6912 u108 108),Z2318,Z2318⟩,⟨Z3200,(R Z7665 u118 118),Z3200,Z3200⟩⟩,⟨⟨Z887,(R (R Z5141 u32 32) u96 96),Z887,Z887⟩,⟨Z1813,Z6062,Z1813,Z1813⟩,⟨(R Z2501 u108 108),Z7042,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3454,(R (R Z7810 u108 108) u118 118),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),Z3741,(R (R u68 Z190 68) u72 72),(R (R u68 Z190 68) u72 72)⟩,⟨Z1107,(R (R Z5367 u32 32) u96 96),Z1107,Z1107⟩,⟨Z2037,Z6312,Z2037,Z2037⟩,⟨(R u113 Z2744 113),Z7231,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z485 u12 12),Z4182,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1307,(R Z5562 u90 90),Z1307,Z1307⟩,⟨Z2155,(R Z6564 u118 118),Z2155,Z2155⟩,⟨(R u63 Z3024 63),(R (R Z7481 u108 108) u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z716,(R Z4798 u72 72),Z716,Z716⟩,⟨Z1525,(R (R Z5748 u32 32) u96 96),Z1525,Z1525⟩,⟨Z2352,(R Z6969 u118 118),Z2352,Z2352⟩,⟨(R u63 Z3232 63),(R Z7695 u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z948,Z5189,Z948,Z948⟩,⟨(R u68 Z1851 68),Z6110,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u113 Z2530 113),Z7099,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3519,(R Z7842 u118 118),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3595,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u116 Z1005 116),(R Z5232 u90 90),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨(R u38 Z1929 38),Z6166,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2575 113),Z7133,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z290,Z3830,Z290,Z290⟩,⟨Z1181,Z5413,Z1181,Z1181⟩,⟨(R (R Z2079 u72 72) u102 102),(R Z6430 u108 108),(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨Z2859,(R Z7260 u108 108),Z2859,Z2859⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4470 u32 32) u96 96),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1394,(R (R Z5605 u32 32) u96 96),Z1394,Z1394⟩,⟨Z2191,Z6640,Z2191,Z2191⟩,⟨(R Z3097 u52 52),Z7606,(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z4858 u32 32) u72 72) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5821,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2381,(R Z6999 u118 118),Z2381,Z2381⟩,⟨(R u127 Z3263 127),(R Z7746 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3656,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1058,Z5270,Z1058,Z1058⟩,⟨(R u38 Z1946 38),Z6206,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u116 Z2679 116),Z7162,(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨(R Z349 u72 72),Z3875,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1260,(R (R Z5462 u32 32) u96 96),Z1260,Z1260⟩,⟨Z2119,(R Z6486 u118 118),Z2119,Z2119⟩,⟨(R u113 Z2955 113),Z7289,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4548 u32 32) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1468,(R (R Z5712 u32 32) u96 96),Z1468,Z1468⟩,⟨Z2248,Z6894,Z2248,Z2248⟩,⟨(R u127 Z3162 127),Z7643,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4901 u72 72),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1770,Z5865,Z1770,Z1770⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7020 u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3318,(R Z7768 u118 118),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3716,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1083,(R Z5313 u90 90),Z1083,Z1083⟩,⟨Z2024,Z6256,Z2024,Z2024⟩,⟨(R u116 Z2695 116),Z7215,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4034 u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1295,(R (R (R Z5536 u32 32) u90 90) u96 96),Z1295,Z1295⟩,⟨Z2143,Z6536,Z2143,Z2143⟩,⟨Z2997,Z7422,Z2997,Z2997⟩⟩,⟨⟨Z703,(R Z4776 u72 72),Z703,Z703⟩,⟨Z1497,(R (R Z5736 u32 32) u96 96),Z1497,Z1497⟩,⟨Z2328,Z6922,Z2328,Z2328⟩,⟨Z3210,Z7672,Z3210,Z3210⟩⟩,⟨⟨Z903,(R (R Z5145 u32 32) u96 96),Z903,Z903⟩,⟨Z1818,Z6076,Z1818,Z1818⟩,⟨(R Z2505 u108 108),Z7047,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3460,(R Z7817 u118 118),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3760,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1123 u88 88),(R (R Z5371 u32 32) u96 96),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u38 Z2041 38),(R Z6342 u118 118),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z2768,Z7238,Z2768,Z2768⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4270 u32 32) u96 96),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1341,(R Z5568 u90 90),Z1341,Z1341⟩,⟨Z2162,Z6574,Z2162,Z2162⟩,⟨(R u127 Z3049 127),(R Z7573 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z720,(R (R Z4816 u72 72) u90 90),Z720,Z720⟩,⟨Z1546,(R (R Z5752 u32 32) u96 96),Z1546,Z1546⟩,⟨(R u38 Z2357 38),Z6975,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3238 63),Z7708,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z960,Z5202,Z960,Z960⟩,⟨(R u116 (R u68 Z1860 68) 116),Z6124,(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,⟨(R u113 Z2534 113),(R Z7105 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3538,(R Z7851 u118 118),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3620,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u116 (R u68 Z1012 68) 116),Z5248,(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨(R u38 Z1933 38),Z6174,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u49 Z2609 49),Z7145,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3848,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R u24 Z1188 24),(R Z5424 u90 90),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2083,Z6446,Z2083,Z2083⟩,⟨(R u116 Z2902 116),Z7268,(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨(R u76 (R u68 Z605 68) 76),(R (R Z4516 u32 32) u96 96),(R u76 (R u68 Z605 68) 76),(R u76 (R u68 Z605 68) 76)⟩,⟨Z1409,(R (R Z5653 u32 32) u96 96),Z1409,Z1409⟩,⟨Z2229,Z6670,Z2229,Z2229⟩,⟨(R u116 Z3108 116),Z7614,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4864 u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5833,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2390,(R Z7004 u108 108),Z2390,Z2390⟩,⟨(R u63 Z3267 63),Z7750,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3680,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1069,Z5276,Z1069,Z1069⟩,⟨Z1989,(R Z6214 u108 108),Z1989,Z1989⟩,⟨(R u116 Z2683 116),(R Z7168 u118 118),(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨(R Z375 u4 4),Z3880,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨Z1280,(R Z5509 u90 90),Z1280,Z1280⟩,⟨Z2130,Z6494,Z2130,Z2130⟩,⟨Z2965,(R Z7330 u118 118),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z660 79),Z4570,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1478,(R (R Z5716 u32 32) u96 96),Z1478,Z1478⟩,⟨Z2256,Z6901,Z2256,Z2256⟩,⟨(R u127 Z3166 127),(R Z7647 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5077 u32 32) u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1783,Z6034,Z1783,Z1783⟩,⟨Z2454,Z7026,Z2454,Z2454⟩,⟨Z3395,(R Z7796 u118 118),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3722,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1088 24),(R Z5333 u90 90),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2029,(R Z6274 u108 108),Z2029,Z2029⟩,⟨(R u116 Z2699 116),Z7220,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨Z465,Z4142,Z465,Z465⟩,⟨Z1299,(R (R (R Z5540 u32 32) u90 90) u96 96),Z1299,Z1299⟩,⟨Z2147,Z6544,Z2147,Z2147⟩,⟨Z3008,(R Z7442 u118 118),Z3008,Z3008⟩⟩,⟨⟨Z707,(R Z4782 u72 72),Z707,Z707⟩,⟨Z1506,(R (R Z5740 u32 32) u96 96),Z1506,Z1506⟩,⟨Z2343,Z6936,Z2343,Z2343⟩,⟨Z3219,(R Z7681 u108 108),Z3219,Z3219⟩⟩,⟨⟨(R Z914 u90 90),Z5151,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1829,Z6088,Z1829,Z1829⟩,⟨(R u49 Z2515 49),Z7058,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3489,(R Z7826 u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3764,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1127 u118 118),Z5376,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u38 Z2045 38),Z6404,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u63 Z2814 63),Z7244,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z512,Z4286,Z512,Z512⟩,⟨Z1367,(R Z5574 u90 90),Z1367,Z1367⟩,⟨Z2171,(R Z6594 u118 118),Z2171,Z2171⟩,⟨(R u127 Z3057 127),Z7587,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4823 u72 72) u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1550 u96 96),Z5770,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨Z2361,Z6981,Z2361,Z2361⟩,⟨(R u127 Z3250 127),(R Z7726 u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z966,Z5210,Z966,Z966⟩,⟨Z1886,Z6132,Z1886,Z1886⟩,⟨(R u113 Z2538 113),Z7111,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3575,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z972,(R (R (R Z5224 u32 32) u90 90) u96 96),Z972,Z972⟩,⟨(R Z1920 u102 102),Z6144,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2548 49),Z7121,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3810,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1167,Z5394,Z1167,Z1167⟩,⟨Z2050,Z6414,Z2050,Z2050⟩,⟨(R u127 Z2841 127),Z7250,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4328 u32 32) u96 96),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1382,Z5591,Z1382,Z1382⟩,⟨Z2182,Z6616,Z2182,Z2182⟩,⟨Z3071,(R Z7592 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z4851 u32 32) u72 72) u96 96),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5779,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u38 Z2366 38),(R Z6990 u118 118),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3255 127),Z7737,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3642,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1038,(R (R Z5262 u32 32) u96 96),Z1038,Z1038⟩,⟨(R u38 Z1938 38),Z6190,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z7153 u108 108),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨(R u15 Z309 15),Z3861,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 Z1198 24),(R (R Z5454 u32 32) u96 96),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2108,Z6456,Z2108,Z2108⟩,⟨(R u49 Z2932 49),Z7277,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4532 u32 32) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u76 Z1430 76),(R (R Z5660 u32 32) u96 96),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2238 u108 108),(R Z6688 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3127 63),(R Z7626 u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4881 u72 72),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1736,Z5853,Z1736,Z1736⟩,⟨(R Z2398 u102 102),(R Z7011 u108 108),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3292 127),(R Z7757 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3688,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1075,Z5293,Z1075,Z1075⟩,⟨Z2006,Z6230,Z2006,Z2006⟩,⟨(R u116 Z2688 116),(R Z7186 u118 118),(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R u65 Z434 65),Z3886,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1287,(R Z5520 u90 90),Z1287,Z1287⟩,⟨Z2136,Z6512,Z2136,Z2136⟩,⟨Z2984,(R Z7357 u108 108),Z2984,Z2984⟩⟩,⟨⟨Z692,Z4696,Z692,Z692⟩,⟨Z1490,(R (R Z5729 u32 32) u96 96),Z1490,Z1490⟩,⟨Z2300,Z6908,Z2300,Z2300⟩,⟨Z3196,Z7660,Z3196,Z3196⟩⟩,⟨⟨Z864,(R (R Z5127 u32 32) u96 96),Z864,Z864⟩,⟨Z1798,Z6054,Z1798,Z1798⟩,⟨Z2479,(R Z7036 u118 118),Z2479,Z2479⟩,⟨Z3420,Z7802,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z181 68) 76),Z3735,(R u76 (R u68 Z181 68) 76),(R u76 (R u68 Z181 68) 76)⟩,⟨Z1094,(R (R Z5363 u32 32) u96 96),Z1094,Z1094⟩,⟨(R u38 Z2034 38),Z6298,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u113 Z2738 113),Z7228,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z482 u12 12),Z4168,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1304,(R Z5547 u90 90),Z1304,Z1304⟩,⟨Z2152,Z6554,Z2152,Z2152⟩,⟨(R Z3016 u90 90),(R Z7451 u118 118),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z713,(R Z4793 u72 72),Z713,Z713⟩,⟨Z1519,(R (R Z5745 u32 32) u96 96),Z1519,Z1519⟩,⟨Z2349,Z6959,Z2349,Z2349⟩,⟨(R Z3227 u118 118),Z7691,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z935,Z5183,Z935,Z935⟩,⟨(R u116 Z1847 116),Z6104,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u113 Z2527 113),Z7096,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3498,(R (R Z7835 u108 108) u118 118),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z999 68),(R Z5229 u90 90),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u38 Z1926 38),(R Z6152 u108 108),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z7130,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩⟩,⟨⟨(R u38 Z262 38),Z3823,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R Z1177 u88 88),Z5404,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2073,Z6424,Z2073,Z2073⟩,⟨(R u127 Z2850 127),(R Z7255 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4426 u32 32) u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1390,(R (R Z5602 u32 32) u96 96),Z1390,Z1390⟩,⟨(R Z2186 u108 108),Z6632,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3094,Z7598,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4855 u32 32) u72 72) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5785,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2377,Z6995,Z2377,Z2377⟩,⟨(R u127 Z3259 127),Z7742,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3651,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1052,(R (R Z5266 u32 32) u96 96),Z1052,Z1052⟩,⟨(R u38 Z1942 38),Z6198,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u113 Z2635 113),(R Z7158 u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3868,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1248,(R (R Z5459 u32 32) u96 96),Z1248,Z1248⟩,⟨Z2113,Z6470,Z2113,Z2113⟩,⟨(R u113 Z2947 113),(R (R Z7285 u108 108) u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4542 u32 32) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1452,(R (R Z5709 u32 32) u96 96),Z1452,Z1452⟩,⟨Z2244,(R Z6710 u118 118),Z2244,Z2244⟩,⟨(R u127 Z3152 127),Z7636,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4891 u72 72),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1762,Z5858,Z1762,Z1762⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7016,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3298 127),(R Z7762 u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3706,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1079 24),Z5301,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2013,Z6246,Z2013,Z2013⟩,⟨(R u116 Z2692 116),Z7195,(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4010 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1292,(R (R (R Z5532 u32 32) u90 90) u96 96),Z1292,Z1292⟩,⟨Z2140,(R Z6526 u118 118),Z2140,Z2140⟩,⟨Z2991,(R Z7381 u118 118),Z2991,Z2991⟩⟩,⟨⟨Z696,(R (R Z4770 u72 72) u90 90),Z696,Z696⟩,⟨Z1494,(R (R Z5733 u32 32) u96 96),Z1494,Z1494⟩,⟨Z2319,(R Z6915 u118 118),Z2319,Z2319⟩,⟨Z3201,Z7666,Z3201,Z3201⟩⟩,⟨⟨Z888,(R (R Z5142 u32 32) u96 96),Z888,Z888⟩,⟨Z1814,Z6064,Z1814,Z1814⟩,⟨(R Z2502 u108 108),Z7043,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3455,(R Z7811 u108 108),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z194,Z3756,Z194,Z194⟩,⟨Z1108,(R (R Z5368 u32 32) u96 96),Z1108,Z1108⟩,⟨Z2038,Z6318,Z2038,Z2038⟩,⟨(R u113 Z2745 113),(R Z7233 u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u76 Z486 76),Z4186,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1308,(R Z5563 u90 90),Z1308,Z1308⟩,⟨Z2156,Z6566,Z2156,Z2156⟩,⟨(R u63 Z3025 63),Z7567,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z717,(R (R (R Z4802 u32 32) u72 72) u96 96),Z717,Z717⟩,⟨Z1534,(R (R Z5749 u32 32) u96 96),Z1534,Z1534⟩,⟨(R u38 Z2353 38),Z6970,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3233 63),Z7696,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z949,(R (R Z5197 u32 32) u96 96),Z949,Z949⟩,⟨(R u116 (R u68 Z1854 68) 116),Z6118,(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨(R u113 Z2531 113),Z7100,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3524,(R (R Z7844 u108 108) u118 118),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3596,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u116 (R u68 Z1006 68) 116),(R Z5234 u90 90),(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨(R u38 Z1930 38),Z6168,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2576 113),(R Z7135 u118 118),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3842,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u24 Z1183 24),(R Z5418 u90 90),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R (R Z2080 u72 72) u102 102),(R Z6432 u108 108),(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R u24 Z2875 24),(R Z7263 u118 118),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u76 (R u68 Z599 68) 76),(R (R Z4471 u32 32) u96 96),(R u76 (R u68 Z599 68) 76),(R u76 (R u68 Z599 68) 76)⟩,⟨Z1396,(R (R Z5606 u32 32) u96 96),Z1396,Z1396⟩,⟨Z2210,(R Z6648 u118 118),Z2210,Z2210⟩,⟨(R u116 Z3099 116),Z7608,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4860 u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5824,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2384,Z7000,Z2384,Z2384⟩,⟨Z3264,Z7747,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3671,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1059,Z5271,Z1059,Z1059⟩,⟨(R u38 Z1948 38),Z6208,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u116 Z2680 116),(R Z7163 u108 108),(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R u24 Z363 24),Z3876,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1273,(R (R Z5463 u32 32) u96 96),Z1273,Z1273⟩,⟨Z2121,(R Z6488 u118 118),Z2121,Z2121⟩,⟨(R u113 Z2956 113),(R Z7292 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4550 u32 32) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1469,(R (R Z5713 u32 32) u96 96),Z1469,Z1469⟩,⟨Z2250,(R Z6896 u108 108),Z2250,Z2250⟩,⟨(R u127 Z3163 127),Z7644,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5059 u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1771,Z5868,Z1771,Z1771⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7021,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3320,(R Z7777 u108 108),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3718,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1085,(R (R Z5316 u32 32) u96 96),Z1085,Z1085⟩,⟨Z2025,Z6258,Z2025,Z2025⟩,⟨(R u116 Z2696 116),Z7216,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4036 u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1296,(R (R (R Z5537 u32 32) u90 90) u96 96),Z1296,Z1296⟩,⟨Z2144,Z6538,Z2144,Z2144⟩,⟨Z3002,Z7424,Z3002,Z3002⟩⟩,⟨⟨Z704,(R Z4779 u72 72),Z704,Z704⟩,⟨Z1499,(R (R Z5737 u32 32) u96 96),Z1499,Z1499⟩,⟨Z2329,Z6925,Z2329,Z2329⟩,⟨Z3213,(R Z7673 u108 108),Z3213,Z3213⟩⟩,⟨⟨(R Z911 u90 90),(R (R Z5146 u32 32) u96 96),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1819,Z6078,Z1819,Z1819⟩,⟨(R u49 Z2509 49),(R Z7048 u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3465,(R Z7821 u118 118),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3761,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1124 u88 88) u118 118),(R (R Z5372 u32 32) u96 96),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R u38 Z2042 38),Z6346,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u38 Z2773 38),Z7240,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u76 Z498 76),(R (R Z4272 u32 32) u96 96),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1343,(R Z5571 u90 90),Z1343,Z1343⟩,⟨Z2167,Z6576,Z2167,Z2167⟩,⟨(R u127 Z3050 127),Z7577,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z721,(R (R Z4818 u72 72) u90 90),Z721,Z721⟩,⟨(R (R Z1547 u90 90) u96 96),Z5764,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨Z2358,(R Z6977 u108 108),Z2358,Z2358⟩,⟨(R u63 Z3247 63),(R Z7710 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z961,Z5207,Z961,Z961⟩,⟨(R u116 (R u68 Z1863 68) 116),Z6126,(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,⟨(R u113 Z2535 113),Z7106,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3632,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u116 (R u68 Z1016 68) 116),Z5251,(R u116 (R u68 Z1016 68) 116),(R u116 (R u68 Z1016 68) 116)⟩,⟨(R u38 Z1934 38),Z6182,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u49 Z2610 49),Z7148,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R Z298 u102 102),Z3854,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u24 Z1189 24),(R Z5430 u90 90),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2084,Z6448,Z2084,Z2084⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z7270 u118 118),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u76 (R u68 Z608 68) 76),(R (R Z4522 u32 32) u96 96),(R u76 (R u68 Z608 68) 76),(R u76 (R u68 Z608 68) 76)⟩,⟨(R Z1418 u12 12),(R (R Z5655 u32 32) u96 96),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2231,Z6672,Z2231,Z2231⟩,⟨Z3110,Z7617,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z750 79),(R Z4865 u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1712,Z5835,Z1712,Z1712⟩,⟨Z2393,(R Z7007 u118 118),Z2393,Z2393⟩,⟨(R u63 Z3269 63),(R Z7752 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3682,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1070,Z5285,Z1070,Z1070⟩,⟨Z1999,(R Z6216 u108 108),Z1999,Z1999⟩,⟨(R u116 Z2684 116),Z7169,(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨Z406,Z3881,Z406,Z406⟩,⟨(R Z1282 u90 90),(R (R (R Z5510 u32 32) u90 90) u96 96),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2131,Z6496,Z2131,Z2131⟩,⟨Z2977,Z7331,Z2977,Z2977⟩⟩,⟨⟨Z669,Z4634,Z669,Z669⟩,⟨Z1479,(R (R Z5725 u32 32) u96 96),Z1479,Z1479⟩,⟨Z2259,Z6902,Z2259,Z2259⟩,⟨Z3175,Z7648,Z3175,Z3175⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5091 u32 32) u96 96),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1788,Z6036,Z1788,Z1788⟩,⟨Z2475,(R Z7027 u108 108),Z2475,Z2475⟩,⟨Z3399,Z7797,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3724,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1089 24),(R Z5337 u90 90),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2030,Z6278,Z2030,Z2030⟩,⟨Z2700,(R Z7222 u108 108),Z2700,Z2700⟩⟩,⟨⟨Z476,(R (R Z4148 u32 32) u96 96),Z476,Z476⟩,⟨Z1300,(R (R (R Z5541 u32 32) u90 90) u96 96),Z1300,Z1300⟩,⟨Z2148,Z6546,Z2148,Z2148⟩,⟨Z3012,Z7443,Z3012,Z3012⟩⟩,⟨⟨Z709,(R (R Z4785 u72 72) u90 90),Z709,Z709⟩,⟨Z1507,(R (R Z5741 u32 32) u96 96),Z1507,Z1507⟩,⟨Z2344,Z6937,Z2344,Z2344⟩,⟨Z3222,(R Z7683 u118 118),Z3222,Z3222⟩⟩,⟨⟨(R Z915 u90 90),Z5152,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1839 u52 52),(R Z6094 u118 118),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u49 Z2518 49),(R Z7063 u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3491,(R Z7828 u118 118),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3765,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1128 u88 88) u118 118),Z5378,(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨(R u38 Z2046 38),Z6406,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u63 Z2826 63),(R Z7246 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4298,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1369,(R Z5581 u90 90),Z1369,Z1369⟩,⟨Z2172,Z6600,Z2172,Z2172⟩,⟨(R u127 Z3061 127),Z7588,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4825 u72 72) u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1551 u90 90),Z5772,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u38 Z2362 38),Z6982,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3251 127),(R Z7728 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z967,(R (R Z5211 u32 32) u96 96),Z967,Z967⟩,⟨Z1911,Z6134,Z1911,Z1911⟩,⟨(R u113 Z2540 113),Z7112,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3566⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32596 ok32596)
