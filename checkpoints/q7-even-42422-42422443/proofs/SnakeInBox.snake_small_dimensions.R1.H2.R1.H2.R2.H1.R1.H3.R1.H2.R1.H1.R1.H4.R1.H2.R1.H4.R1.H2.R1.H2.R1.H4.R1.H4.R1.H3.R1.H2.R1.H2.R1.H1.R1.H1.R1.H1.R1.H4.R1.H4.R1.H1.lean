import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s30918 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195179) (lf 6789203534629336137736) (lf 57349)) (node (lf 1035927981531652258) (lf 7822122127965194256400) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 963883583311200390) (lf 105564659515436) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1908841) (lf 860285396771553322) (lf 1908841) (lf 1908841))) (node (node (lf 2885804043) (lf 3440993) (lf 7674692292762348781588) (lf 2885804043)) (node (lf 131403384938639) (lf 1134992876326060056) (lf 131403384938639) (lf 131403384938639)) (node (lf 63228026200147) (lf 1135012667535654964) (lf 63228026200147) (lf 63228026200147)) (node (lf 7584194665) (lf 945857083193573432) (lf 7584194665) (lf 7584194665))) (node (node (lf 7748434236364146507923) (lf 131952334995480) (lf 8707709972986590625834) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 7822194192156302082076) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441649815) (lf 8043735292514105196622) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577798329) (lf 1062972120760156228) (lf 16577798329) (lf 16577798329))) (node (node (lf 10537361557) (lf 138549404860468) (lf 8560226102284798001212) (lf 10537361557)) (node (lf 95509714816837451367415836) (lf 123151745187880) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 106390194929471083827036192) (lf 1099000913752653832) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2056431) (lf 972892974609006674) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1597575) (lf 3408193) (lf 7969840191345168711688) (lf 1597575)) (node (lf 3825541129) (lf 774698304234946576) (lf 3825541129) (lf 3825541129)) (node (lf 1712331) (lf 8265069181109560524844) (lf 1712331) (lf 1712331)) (node (lf 15906726091) (lf 105014769713194) (lf 15906726091) (lf 15906726091))) (node (node (lf 1417355) (lf 3195245) (lf 9002956945263654748180) (lf 1417355)) (node (lf 3020234769) (lf 864785690750451736) (lf 3020234769) (lf 3020234769)) (node (lf 8929206032956583854226) (lf 1080980466318344244) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1990771) (lf 882808887433527356) (lf 1990771) (lf 1990771))) (node (node (lf 116558232961156) (lf 1080953531236483100) (lf 846774592655032370) (lf 116558232961156)) (node (lf 35737953542185) (lf 9297996768450533867548) (lf 35737953542185) (lf 35737953542185)) (node (lf 1549291054346977304) (lf 8855419057754612645974) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 1153055660596461752) (lf 1044943978019749958) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 1564833) (lf 13087801408) (lf 945863680062013508) (lf 1564833)) (node (lf 1135012671898615964) (lf 1135012667535654952) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 1925349) (lf 891794096455729172) (lf 1925349) (lf 1925349)) (node (lf 17249050865) (lf 1044957723592818776) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1220741) (lf 3244363) (lf 8560262102494514708488) (lf 1220741)) (node (lf 129205167038635) (lf 981863889644191760) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912858300615) (lf 9298239971626505338924) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175177963) (lf 1004410480989077554) (lf 16175177963) (lf 16175177963))) (node (node (lf 9731956871) (lf 3219847) (lf 7674674288259443916838) (lf 9731956871)) (node (lf 11289920815357093109778) (lf 138546787024920) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 64327403610181) (lf 8043735281518988918842) (lf 64327403610181) (lf 64327403610181)) (node (lf 16846315731) (lf 122608163717180) (lf 16846315731) (lf 16846315731))) (node (node (lf 48929945329673) (lf 123156241842216) (lf 9003074055346641010738) (lf 48929945329673)) (node (lf 138001394393259) (lf 8265105201110486532124) (lf 138001394393259) (lf 138001394393259)) (node (lf 1126021967331803290) (lf 860285394489851912) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 68727732084829) (lf 1004421477716131914) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 6509830173) (lf 16912769148) (lf 1098997064119582808) (lf 6509830173)) (node (lf 9445602264933595545760) (lf 1080981565829988392) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7315726437) (lf 1044916484390510612) (lf 7315726437) (lf 7315726437)) (node (lf 3350935) (lf 1062977068226936936) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355901063) (lf 3408215) (lf 9002776801278559600660) (lf 13355901063)) (node (lf 7315365933) (lf 8043735258429244735504) (lf 7315365933) (lf 7315365933)) (node (lf 1513262256791076880) (lf 8043735274921919152174) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 7449731119) (lf 1044932977064927282) (lf 7449731119) (lf 7449731119))) (node (node (lf 14027071633) (lf 864780748316999696) (lf 8560262118987189125158) (lf 14027071633)) (node (lf 64324987412501) (lf 1008926169741606936) (lf 64324987412501) (lf 64324987412501)) (node (lf 134704470204565) (lf 123159127523406) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664461525) (lf 936856481008582724) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12550627475) (lf 1008913530458210348) (lf 9002956965054864048184) (lf 12550627475)) (node (lf 33539064504349) (lf 1008900880973791272) (lf 33539064504349) (lf 33539064504349)) (node (lf 12839492374438441811996) (lf 936853734980976648) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 139104664527037) (lf 972891881539829840) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 3557138473) (lf 1135030264486920288) (lf 3557138473) (lf 3557138473)) (node (lf 11953940565910645915652) (lf 864785690750517292) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1099008067021611204) (lf 1004410480183771174) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3490077) (lf 8707529810309797806088) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 90119) (lf 3162419) (lf 801715506637062152) (lf 90119)) (node (lf 335911) (lf 79168327188496) (lf 335911) (lf 335911)) (node (lf 1663051) (lf 8265006130714777223212) (lf 1663051) (lf 1663051)) (node (lf 1621353597059760168) (lf 860290894329774122) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 1171595) (lf 3539297) (lf 7748515297854340235284) (lf 1171595)) (node (lf 1071961176664227982) (lf 105557411561496) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102158438002440724053245970) (lf 14630469684) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 111225898279995991999184976) (lf 1004421476508172344) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 46732801155093) (lf 774708756574732316) (lf 936842187156095018) (lf 46732801155093)) (node (lf 7010591510958326464662) (lf 9297933718055750565916) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8191327264458147414166) (lf 8265105228598277226574) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16443580633) (lf 909835989198389318) (lf 16443580633) (lf 16443580633))) (node (node (lf 12684861589) (lf 954870335600754742) (lf 8707809062073997606972) (lf 12684861589)) (node (lf 103916399599773) (lf 12214255656) (lf 103916399599773) (lf 103916399599773)) (node (lf 1153045214564909216) (lf 1004396185324437524) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 2023647) (lf 122609640112210) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1335443) (lf 3178821) (lf 7748515291257270468616) (lf 1335443)) (node (lf 7046897705) (lf 94567664025616) (lf 7046897705) (lf 7046897705)) (node (lf 15906513093) (lf 8265096202707324796972) (lf 15906513093) (lf 15906513093)) (node (lf 16846250187) (lf 1044957720505810986) (lf 16846250187) (lf 16846250187))) (node (node (lf 1286289) (lf 3285391) (lf 9002983966861419020308) (lf 1286289)) (node (lf 7583670289) (lf 963864884028997656) (lf 7583670289) (lf 7583670289)) (node (lf 48933972369477) (lf 1080981565829988404) (lf 48933972369477) (lf 48933972369477)) (node (lf 7852679219) (lf 1004411581171810364) (lf 7852679219) (lf 7852679219))) (node (node (lf 3691192343) (lf 107213926793256) (lf 9002893911361545863218) (lf 3691192343)) (node (lf 12953526455) (lf 117658213859356) (lf 12953526455) (lf 12953526455)) (node (lf 15101272277) (lf 8855446081551400173658) (lf 15101272277) (lf 15101272277)) (node (lf 8255135803) (lf 1062958370959122502) (lf 8255135803) (lf 8255135803))) (node (node (lf 1564827) (lf 1080969474624847936) (lf 1098986069003305028) (lf 1564827)) (node (lf 516151) (lf 14630469672) (lf 516151) (lf 516151)) (node (lf 1925351) (lf 1004413777510744084) (lf 1925351) (lf 1925351)) (node (lf 2105569) (lf 1098997069152944216) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1006706695) (lf 3178833) (lf 1098953083654471688) (lf 1006706695)) (node (lf 8633859947400709554314) (lf 105562780467216) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 131405532684431) (lf 954858784151732270) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175177957) (lf 909832140035276850) (lf 16175177957) (lf 16175177957))) (node (node (lf 13892706443) (lf 3539325) (lf 7231970444888118886438) (lf 13892706443)) (node (lf 837769598262853778) (lf 1008911876090232856) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 51132995510293) (lf 119859653066816) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007157) (lf 1062954528037240892) (lf 2007157) (lf 2007157))) (node (node (lf 84628054252200188107210772) (lf 138549404860456) (lf 8560136028093227171896) (lf 84628054252200188107210772)) (node (lf 138001260044443) (lf 8855446047466539712540) (lf 138001260044443) (lf 138001260044443)) (node (lf 53332555816989) (lf 828737104602660872) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727329366109) (lf 1044946177043005514) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6509830161) (lf 1080977173353726030) (lf 6509830161) (lf 6509830161)) (node (lf 581699) (lf 1135039055815114792) (lf 581699) (lf 581699)) (node (lf 7852630117) (lf 1062972117538930708) (lf 7852630117) (lf 7852630117)) (node (lf 3326217) (lf 1099005860212703327) (lf 3326217) (lf 3326217)))) (node (node (node (lf 22541666230281) (lf 3227993) (lf 7674647256766074994708) (lf 22541666230281)) (node (lf 15906218155) (lf 8855401004873196158992) (lf 15906218155) (lf 15906218155)) (node (lf 16174948559) (lf 864791188308672564) (lf 16174948559) (lf 16174948559)) (node (lf 16175194287) (lf 1098983324385181746) (lf 16175194287) (lf 16175194287))) (node (node (lf 5570207763) (lf 1008895936393117712) (lf 6789203553321033809962) (lf 5570207763)) (node (lf 64325255864341) (lf 85765396955164) (lf 64325255864341) (lf 64325255864341)) (node (lf 9002984002601856041108) (lf 123159530176596) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2023667) (lf 1004418178778546244) (lf 2023667) (lf 2023667))) (node (node (lf 8043618171440365453450) (lf 878301994572759086) (lf 9002983986652628320312) (lf 8043618171440365453450)) (node (lf 68723570860061) (lf 819750793317302312) (lf 68723570860061) (lf 68723570860061)) (node (lf 778327) (lf 1004418174752014344) (lf 778327) (lf 778327)) (node (lf 1153060609606910140) (lf 114355585384528) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1315106070263562244) (lf 79167521751056) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 1630279) (lf 981879282806980652) (lf 1630279) (lf 1630279)) (node (lf 7449927751) (lf 1004417077253636134) (lf 7449927751) (lf 7449927751)) (node (lf 3490079) (lf 6789149491433807593480) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1106053) (lf 3359031) (lf 7231952413996934955016) (lf 1106053)) (node (lf 3825541159) (lf 9664004112) (lf 3825541159) (lf 3825541159)) (node (lf 12175328513094792527882) (lf 116559775957036) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175145189) (lf 891817740988891178) (lf 16175145189) (lf 16175145189))) (node (node (lf 11476787339) (lf 3309923) (lf 9002893894868871446548) (lf 11476787339)) (node (lf 7583686701) (lf 117653515862040) (lf 7583686701) (lf 7583686701)) (node (lf 133605092925651) (lf 954876376337989684) (lf 133605092925651) (lf 133605092925651)) (node (lf 132507057856721) (lf 1044936275599810616) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 83418980840614172431630340) (lf 864780749122306076) (lf 9002983978956046925866) (lf 83418980840614172431630340)) (node (lf 9076653868811560468630) (lf 837755296490618908) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777753) (lf 9298140911126400680014) (lf 1777753) (lf 1777753)) (node (lf 17248886969) (lf 936857580520210502) (lf 17248886969) (lf 17248886969))) (node (node (lf 778273) (lf 12483584058) (lf 1044938474623041596) (lf 778273)) (node (lf 139101174472877) (lf 1080963973643681832) (lf 139101174472877) (lf 139101174472877)) (node (lf 876645) (lf 860288693830090772) (lf 876645) (lf 876645)) (node (lf 1827007) (lf 1062972121699680338) (lf 1827007) (lf 1827007)))) (node (node (node (lf 73733) (lf 3293509) (lf 9002893888271801679880) (lf 73733)) (node (lf 32438747504683) (lf 783705503489703952) (lf 32438747504683) (lf 32438747504683)) (node (lf 129756332376260) (lf 8265105209906579554348) (lf 129756332376260) (lf 129756332376260)) (node (lf 1941613) (lf 1098983323848310826) (lf 1941613) (lf 1941613))) (node (node (lf 1417373) (lf 3178869) (lf 9003056024455457079316) (lf 1417373)) (node (lf 7583834129) (lf 11677319192) (lf 7583834129) (lf 7583834129)) (node (lf 64327672045651) (lf 1080987063388209204) (lf 64327672045651) (lf 64327672045651)) (node (lf 8255332403) (lf 1004417078730031164) (lf 8255332403) (lf 8255332403))) (node (node (lf 14429642899) (lf 102265520603176) (lf 7969939293626715226162) (lf 14429642899)) (node (lf 32439015923739) (lf 138548935098396) (lf 32439015923739) (lf 32439015923739)) (node (lf 67626206978131) (lf 105013293342740) (lf 67626206978131) (lf 67626206978131)) (node (lf 16980598971) (lf 1099000917913403462) (lf 16980598971) (lf 16980598971))) (node (node (lf 1826967) (lf 14228676692) (lf 9002983996548232970314) (lf 1826967)) (node (lf 1564855) (lf 954876376337989672) (lf 1564855) (lf 1564855)) (node (lf 1990891) (lf 1004418175557320724) (lf 1990891) (lf 1990891)) (node (lf 17248821441) (lf 127550328922204) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4765048839) (lf 3293521) (lf 7674593213570546450452) (lf 4765048839)) (node (lf 368683) (lf 113259361976336) (lf 368683) (lf 368683)) (node (lf 8781650092566125265038) (lf 105564793733166) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175177901) (lf 1004417078058942514) (lf 16175177901) (lf 16175177901))) (node (node (lf 7600842263877932630150) (lf 3539327) (lf 8707709970787567370278) (lf 7600842263877932630150)) (node (lf 8929061901273685835922) (lf 14630469656) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 134704738771155) (lf 8265096213702441074752) (lf 134704738771155) (lf 134704738771155)) (node (lf 112434676543674628493180980) (lf 1099000917242314812) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1269787) (lf 819749701120606252) (lf 7748515317645549535288) (lf 1269787)) (node (lf 9224227824150619963546) (lf 94561490010152) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725987057749) (lf 882780300131205128) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792889672658288700) (lf 1062960569982378058) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 15100813469) (lf 1008923977362178134) (lf 15100813469) (lf 15100813469)) (node (lf 1630403) (lf 7084333445201925619756) (lf 1630403) (lf 1630403)) (node (lf 958565) (lf 860280998456541222) (lf 958565) (lf 958565)) (node (lf 3326229) (lf 1099008066416705644) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9740061028098951421956) (lf 3178845) (lf 9002812830075578630164) (lf 9740061028098951421956)) (node (lf 3154468903) (lf 85764591550488) (lf 3154468903) (lf 3154468903)) (node (lf 16175079633) (lf 864793387331960884) (lf 16175079633) (lf 16175079633)) (node (lf 16040911023) (lf 882810542673657912) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403094675) (lf 13086556184) (lf 7969822195638356869162) (lf 10403094675)) (node (lf 7852171285) (lf 1008892084880736284) (lf 7852171285) (lf 7852171285)) (node (lf 48934106587207) (lf 131955757547606) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880279) (lf 107764958068804) (lf 16577880279) (lf 16577880279))) (node (node (lf 51129505521685) (lf 963877534318641198) (lf 8707746011679214305340) (lf 51129505521685)) (node (lf 35738221912093) (lf 954858784151683112) (lf 35738221912093) (lf 35738221912093)) (node (lf 1827031) (lf 122604674056200) (lf 1827031) (lf 1827031)) (node (lf 1007711) (lf 1044957723055947856) (lf 1007711) (lf 1007711))) (node (node (lf 30239724199943) (lf 9663873040) (lf 30239724199943) (lf 30239724199943)) (node (lf 12027736550504854511682) (lf 7084369473998944649260) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15638257863) (lf 1004421475300212774) (lf 15638257863) (lf 15638257863)) (node (lf 3227941) (lf 7969741112153366380552) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597573) (lf 3522875) (lf 8560117987306438590472) (lf 1597573)) (node (lf 57727112241161) (lf 1008885487810969616) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893197963) (lf 131952938975276) (lf 13893197963) (lf 13893197963)) (node (lf 7315742763) (lf 936842187357421610) (lf 7315742763) (lf 7315742763))) (node (node (lf 10537279627) (lf 3228009) (lf 8707800032884510294036) (lf 10537279627)) (node (lf 4362461201) (lf 138546786926616) (lf 4362461201) (lf 4362461201)) (node (lf 133605361377491) (lf 1135020364117164084) (lf 133605361377491) (lf 133605361377491)) (node (lf 1085498367919587536) (lf 1098983324787834936) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 117108525670533) (lf 963877533110681628) (lf 7969822200036403380274) (lf 117108525670533)) (node (lf 31339772813337) (lf 1080949679992504348) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332287332377) (lf 8855419056655101018196) (lf 53332287332377) (lf 53332287332377)) (node (lf 1153056760913526968) (lf 972886377539240006) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 86441664369572614215221262) (lf 1080971125435793466) (lf 9003074060844199149628) (lf 86441664369572614215221262)) (node (lf 1135012671898730668) (lf 1135009369000722472) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 843843) (lf 1004406080929234964) (lf 843843) (lf 843843)) (node (lf 8657969249) (lf 118760074346584) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 565253) (lf 3227975) (lf 9002947931467330224136) (lf 565253)) (node (lf 10994736874783114616842) (lf 8855220860888101011472) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 61028331806791) (lf 8855419034664868462636) (lf 61028331806791) (lf 61028331806791)) (node (lf 13429734148749317144620) (lf 860290894866645042) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 5301723147) (lf 3342709) (lf 8707628905994274553894) (lf 5301723147)) (node (lf 63225878470707) (lf 116553870114840) (lf 63225878470707) (lf 63225878470707)) (node (lf 64327135158293) (lf 138550679928886) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443662547) (lf 972880879981101116) (lf 16443662547) (lf 16443662547))) (node (node (lf 963870385950048390) (lf 1597480) (lf 9002983983354093436978) (lf 963870385950048390)) (node (lf 103916399648939) (lf 8265096193911231774748) (lf 103916399648939) (lf 103916399648939)) (node (lf 138003407855771) (lf 666607518017028104) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846250171) (lf 945866978798223434) (lf 16846250171) (lf 16846250171))) (node (node (lf 1318945) (lf 15033720928) (lf 972892974407680082) (lf 1318945)) (node (lf 106115557171361) (lf 1008922871206674472) (lf 106115557171361) (lf 106115557171361)) (node (lf 1990819) (lf 105013293318164) (lf 1990819) (lf 1990819)) (node (lf 3252619) (lf 129757338239068) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13355786375) (lf 3227987) (lf 6567806583544469602324) (lf 13355786375)) (node (lf 7315234859) (lf 123154966773776) (lf 7315234859) (lf 7315234859)) (node (lf 53331750412305) (lf 116559910174766) (lf 53331750412305) (lf 53331750412305)) (node (lf 9298240007368016167084) (lf 1004421476105519154) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9731956873) (lf 107212047712272) (lf 8560226090190170095654) (lf 9731956873)) (node (lf 4094074931) (lf 981901273039798296) (lf 4094074931) (lf 4094074931)) (node (lf 134704470319253) (lf 9298140903429819285568) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104664576213) (lf 909834889686761540) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10537361555) (lf 13087637548) (lf 7969903268128231079992) (lf 10537361555)) (node (lf 35738222026797) (lf 11543085096) (lf 35738222026797) (lf 35738222026797)) (node (lf 12839492374438441861204) (lf 1004411577682149384) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 139105067245757) (lf 1099000918181838922) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1008911880453062800) (lf 1080983770423492698) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1459221260487139394) (lf 8855220876281263800364) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 15638241477) (lf 860288695038050342) (lf 15638241477) (lf 15638241477)) (node (lf 3490073) (lf 6936642379230459625480) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9195012228) (lf 3293533) (lf 7969822183543728963604) (lf 9195012228)) (node (lf 61026049810471) (lf 954848888546885656) (lf 61026049810471) (lf 61026049810471)) (node (lf 1080987069898670224) (lf 954868679756480564) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 62129856946257) (lf 1004411580903374904) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14161207443) (lf 116561319460888) (lf 7453331375972059414570) (lf 14161207443)) (node (lf 65424633258023) (lf 774704901304713244) (lf 65424633258023) (lf 65424633258023)) (node (lf 103367511432038939215052822) (lf 138553095848026) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577650871) (lf 1044942872669577284) (lf 16577650871) (lf 16577650871))) (node (node (lf 85837127663781805736280084) (lf 1597492) (lf 8707755018878469062716) (lf 85837127663781805736280084)) (node (lf 68723570810925) (lf 102258474123304) (lf 68723570810925) (lf 68723570810925)) (node (lf 106390194929471084095537232) (lf 1062954524547579912) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 2105583) (lf 1098992671106433104) (lf 2105583) (lf 2105583))) (node (node (lf 10847144912192706764806) (lf 702640709391581200) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 98531217821735768159698950) (lf 7084387488397454164012) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577781959) (lf 1062940778773078054) (lf 16577781959) (lf 16577781959)) (node (lf 3162407) (lf 9002758780282980319240) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 90117) (lf 3244331) (lf 6936777487219280986120) (lf 90117)) (node (lf 1035923583015338118) (lf 8855139796094808195088) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1035941177349128326) (lf 7600923344060025405484) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129454243881) (lf 1004400584847409194) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 2885902347) (lf 3473761) (lf 7969840197942238478356) (lf 2885902347)) (node (lf 855780147877691534) (lf 94560953106456) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 63228026216531) (lf 13825065012) (lf 63228026216531) (lf 63228026216531)) (node (lf 70926084186193) (lf 1004418177973239864) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1220629) (lf 138551552344088) (lf 7674728333653995716650) (lf 1220629)) (node (lf 135802102669491) (lf 8043555121041219354652) (lf 135802102669491) (lf 135802102669491)) (node (lf 118211661586583) (lf 8265096221399022469198) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577667257) (lf 1098986074036666436) (lf 16577667257) (lf 16577667257))) (node (node (lf 12684861595) (lf 138546787147828) (lf 8707800054874742849596) (lf 12684861595)) (node (lf 106115557187757) (lf 131948911951912) (lf 106115557187757) (lf 106115557187757)) (node (lf 123709622460577) (lf 860278798225293332) (lf 123709622460577) (lf 123709622460577)) (node (lf 2056415) (lf 1004421478253002834) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1204363) (lf 3440961) (lf 846751502910849032) (lf 1204363)) (node (lf 7046897705) (lf 6715389541134645952528) (lf 7046897705) (lf 7046897705)) (node (lf 15906463941) (lf 8855364991469339918380) (lf 15906463941) (lf 15906463941)) (node (lf 15906726059) (lf 122606955757610) (lf 15906726059) (lf 15906726059))) (node (node (lf 10537279621) (lf 3244397) (lf 972858889547218964) (lf 10537279621)) (node (lf 7583670313) (lf 11543085080) (lf 7583670313) (lf 7583670313)) (node (lf 8929206034056095482002) (lf 1135023662652096564) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986913395) (lf 1004410481660166204) (lf 7986913395) (lf 7986913395))) (node (node (lf 954848892909928580) (lf 1134996726765027356) (lf 8707709977384637136946) (lf 954848892909928580)) (node (lf 35737953542169) (lf 105563585773596) (lf 35737953542169) (lf 35737953542169)) (node (lf 123709622509781) (lf 9298140915524447191126) (lf 123709622509781) (lf 123709622509781)) (node (lf 2056315) (lf 1044943972181205062) (lf 2056315) (lf 2056315))) (node (node (lf 1826977) (lf 954868685058244672) (lf 9002956971651933814852) (lf 1826977)) (node (lf 1564735) (lf 13825065000) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 1004411578487455764) (lf 1990885) (lf 1990885)) (node (lf 17249050849) (lf 1062968272133914712) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1613957) (lf 3260747) (lf 8707836055084459556872) (lf 1613957)) (node (lf 129205167055019) (lf 1008885487811067920) (lf 129205167055019) (lf 129205167055019)) (node (lf 131405666967751) (lf 819750793317351470) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507057873069) (lf 891817741525762098) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11745239183) (lf 3391869) (lf 7969822193439333613606) (lf 11745239183)) (node (lf 102816619585683) (lf 12214255640) (lf 102816619585683) (lf 102816619585683)) (node (lf 48933972254741) (lf 113262583201856) (lf 48933972254741) (lf 48933972254741)) (node (lf 16846315699) (lf 1044940129527726140) (lf 16846315699) (lf 16846315699))) (node (node (lf 48932092846101) (lf 123158389325864) (lf 7231970454783723536440) (lf 48932092846101)) (node (lf 138001394393243) (lf 9298122869240100470812) (lf 138001394393243) (lf 138001394393243)) (node (lf 9224371956382669815962) (lf 801715506838388744) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 70926889558125) (lf 111063492952138) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 2214797329) (lf 16913031292) (lf 1099008059235991644) (lf 2214797329)) (node (lf 1153027620231151776) (lf 1080983764853276712) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7852597349) (lf 1044957719029415956) (lf 7852597349) (lf 7852597349)) (node (lf 3178761) (lf 1062977062656868447) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13356032135) (lf 3490135) (lf 6936777493816350752788) (lf 13356032135)) (node (lf 7315365933) (lf 8265096187314162008080) (lf 7315365933) (lf 7315365933)) (node (lf 1513271052884099088) (lf 8855392014166615818286) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16175194347) (lf 1044957721042681906) (lf 16175194347) (lf 16175194347))) (node (node (lf 936836693155233928) (lf 10939924496) (lf 9002983976757023670310) (lf 936836693155233928)) (node (lf 4094107701) (lf 1135026961187029016) (lf 4094107701) (lf 4094107701)) (node (lf 1098997070630109380) (lf 131955220676686) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1135041812513980628) (lf 1004417079266902084) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14698111123) (lf 1080958479508570156) (lf 972878680756518968) (lf 14698111123)) (node (lf 68723570860085) (lf 1080958476085461032) (lf 68723570860085) (lf 68723570860085)) (node (lf 1826911) (lf 936823495659749384) (lf 1826911) (lf 1826911)) (node (lf 1153060609606975724) (lf 972891875097378896) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1315079681447624708) (lf 1135039058432458864) (lf 1315079681447624708) (lf 1315079681447624708)) (node (lf 15369674949) (lf 11543150636) (lf 15369674949) (lf 15369674949)) (node (lf 1892455) (lf 1004411579695415334) (lf 1892455) (lf 1892455)) (node (lf 3522845) (lf 9002677715489687502856) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 155655) (lf 3195187) (lf 8560090965708674318344) (lf 155655)) (node (lf 3825541159) (lf 819734300642836496) (lf 3825541159) (lf 3825541159)) (node (lf 58829979639883) (lf 8855301941074556616748) (lf 58829979639883) (lf 58829979639883)) (node (lf 1621357445551800360) (lf 1004406082405629994) (lf 1621357445551800360) (lf 1621357445551800360))) (node (node (lf 1269899) (lf 3162467) (lf 7969876226739257507860) (lf 1269899)) (node (lf 3154485289) (lf 327704) (lf 3154485289) (lf 3154485289)) (node (lf 102158438020455122562727954) (lf 15033172020) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 132507192107241) (lf 105015709237304) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 46732801187861) (lf 878296495806578716) (lf 8707800044979138199594) (lf 46732801187861)) (node (lf 9076653869361651925158) (lf 95667980976156) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571222) (lf 8855401038958056620110) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443580601) (lf 909835982755938374) (lf 16443580601) (lf 16443580601))) (node (node (lf 846764701413228692) (lf 1008906383028650038) (lf 972880879779774524) (lf 846764701413228692)) (node (lf 139100906021037) (lf 954863182198259752) (lf 139100906021037) (lf 139100906021037)) (node (lf 1153045214564843680) (lf 860285395295158292) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 2023615) (lf 1044950569250971730) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1597587) (lf 3195205) (lf 7969876220142187741192) (lf 1597587)) (node (lf 7046766601) (lf 7822194185559232315408) (lf 7046766601) (lf 7046766601)) (node (lf 1712325) (lf 8855392013067104190508) (lf 1712325) (lf 1712325)) (node (lf 16846250155) (lf 1062954526829281322) (lf 16846250155) (lf 16846250155))) (node (node (lf 1417361) (lf 3457393) (lf 1062930883168403476) (lf 1417361)) (node (lf 4362412049) (lf 981879282806915096) (lf 4362412049) (lf 4362412049)) (node (lf 64327403610195) (lf 1008926169741606964) (lf 64327403610195) (lf 64327403610195)) (node (lf 7986896979) (lf 909832140706365500) (lf 7986896979) (lf 7986896979))) (node (node (lf 5838675991) (lf 95668450738216) (lf 9002902918560800620594) (lf 5838675991)) (node (lf 12886417590) (lf 119857237147676) (lf 12886417590) (lf 12886417590)) (node (lf 123159866687700) (lf 9298167939321234718810) (lf 123159866687700) (lf 123159866687700)) (node (lf 16980599027) (lf 1062972120894373958) (lf 16980599027) (lf 16980599027))) (node (node (lf 1826971) (lf 1135012670153392192) (lf 8707908145663846449220) (lf 1826971)) (node (lf 516143) (lf 15033172008) (lf 516143) (lf 516143)) (node (lf 1990887) (lf 936830092729516052) (lf 1990887) (lf 1990887)) (node (lf 2105537) (lf 1098997064119607384) (lf 2105537) (lf 2105537)))) (node (node (node (lf 1543577607) (lf 3211601) (lf 8707908112678497615880) (lf 1543577607)) (node (lf 8633913990596238000266) (lf 7822284257551779889168) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8781650092566125297862) (lf 1080959575597154350) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507057823917) (lf 1004413779524010034) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11745222791) (lf 3359103) (lf 7674692302657953431590) (lf 11745222791)) (node (lf 1089973376620322978) (lf 13825064984) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 64327672045589) (lf 131954281152576) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727329169461) (lf 1062952873400983612) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 84628054252196339615170568) (lf 138551552344104) (lf 8707709980683172020280) (lf 84628054252196339615170568)) (node (lf 7010609527555859234970) (lf 9298167905236374257692) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725718605909) (lf 1004403881100640264) (lf 68725718605909) (lf 68725718605909)) (node (lf 68727329366077) (lf 1044946171204460618) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6510092321) (lf 963886881576763476) (lf 6510092321) (lf 6510092321)) (node (lf 614467) (lf 783720896652492844) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 1098983322371915796) (lf 7315693637) (lf 7315693637)) (node (lf 3178773) (lf 1099005867393450088) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9740061023700435124228) (lf 3277145) (lf 7969795161945964691476) (lf 9740061023700435124228)) (node (lf 15906349229) (lf 9298140877041540218896) (lf 15906349229) (lf 15906349229)) (node (lf 14027448465) (lf 12214255668) (lf 14027448465) (lf 14027448465)) (node (lf 16040943823) (lf 1099000916571226162) (lf 16040943823) (lf 16040943823))) (node (node (lf 5570256915) (lf 1080953530431176720) (lf 6936777505910978658346) (lf 5570256915)) (node (lf 4094074901) (lf 864776894657396764) (lf 4094074901) (lf 4094074901)) (node (lf 1098995421161226388) (lf 131955623329876) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2023655) (lf 972885284470063172) (lf 2023655) (lf 2023655))) (node (node (lf 1286173) (lf 864786790463569966) (lf 1062950674377703480) (lf 1286173)) (node (lf 35738221977645) (lf 837765192095219752) (lf 35738221977645) (lf 35738221977645)) (node (lf 778319) (lf 972852292678778888) (lf 778319) (lf 778319)) (node (lf 1139548161054703804) (lf 122609505894480) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1315106070263595012) (lf 774698303697911824) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 56630687948871) (lf 1008900880973856812) (lf 56630687948871) (lf 56630687948871)) (node (lf 6912794663) (lf 945860936248999974) (lf 6912794663) (lf 6912794663)) (node (lf 3522847) (lf 6936723444023752441864) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1138821) (lf 3522871) (lf 7674674271766769500168) (lf 1138821)) (node (lf 2751782921) (lf 927820693310341136) (lf 2751782921) (lf 2751782921)) (node (lf 12175328519691862294538) (lf 117659287601196) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 131957033582820) (lf 891806191083634730) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 11476885643) (lf 3342691) (lf 9002902902068126203924) (lf 11476885643)) (node (lf 4362461225) (lf 119852807553048) (lf 4362461225) (lf 4362461225)) (node (lf 118211795902611) (lf 981897974504865844) (lf 118211795902611) (lf 118211795902611)) (node (lf 141303419314385) (lf 1044957721445335096) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 83418980840616371454885892) (lf 10940022812) (lf 8707908131370195288106) (lf 83418980840616371454885892)) (node (lf 1515577) (lf 864776894657495068) (lf 1515577) (lf 1515577)) (node (lf 53332287348821) (lf 9298167932724164952142) (lf 53332287348821) (lf 53332287348821)) (node (lf 17248755897) (lf 1004417079401119814) (lf 17248755897) (lf 17248755897))) (node (node (lf 221207) (lf 13087752250) (lf 1062952873400959036) (lf 221207)) (node (lf 139101174472861) (lf 1135007169977434152) (lf 139101174472861) (lf 139101174472861)) (node (lf 942181) (lf 828743701672427540) (lf 942181) (lf 942181)) (node (lf 9445859000902036996286) (lf 1098993770618060882) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4630585349) (lf 3342661) (lf 936823495458422792) (lf 4630585349)) (node (lf 25841543503883) (lf 7084333429808762830864) (lf 25841543503883) (lf 25841543503883)) (node (lf 1695823) (lf 8855401020266358947884) (lf 1695823) (lf 1695823)) (node (lf 68727060930605) (lf 1099000916034355242) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 774704907479498884) (lf 3228021) (lf 9003074038853966594068) (lf 774704907479498884)) (node (lf 11216124835161132335144) (lf 1080959575597105176) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 51132995624981) (lf 1135030259721961524) (lf 51132995624981) (lf 51132995624981)) (node (lf 7718199347) (lf 945860937725395004) (lf 7718199347) (lf 7718199347))) (node (node (lf 12282159239) (lf 107214866432040) (lf 972875382221635634) (lf 12282159239)) (node (lf 67623924949035) (lf 8043708243428550230044) (lf 67623924949035) (lf 67623924949035)) (node (lf 51133398278171) (lf 122606687084582) (lf 51133398278171) (lf 51133398278171)) (node (lf 16846315739) (lf 936859785985917002) (lf 16846315739) (lf 16846315739))) (node (node (lf 1564815) (lf 14362632278) (lf 972891874896052304) (lf 1564815)) (node (lf 1564847) (lf 1008919572671741992) (lf 1564847) (lf 1564847)) (node (lf 1925315) (lf 972882532805312532) (lf 1925315) (lf 1925315)) (node (lf 3162371) (lf 127558314950748) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9597689991) (lf 3342673) (lf 747678908178284564) (lf 9597689991)) (node (lf 4094009387) (lf 116557896908816) (lf 4094009387) (lf 4094009387)) (node (lf 8781650092016033906830) (lf 7822284274044454305838) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980484325) (lf 1004418177570586674) (lf 16980484325) (lf 16980484325))) (node (node (lf 1187857) (lf 734172510832263184) (lf 8560172046994641551398) (lf 1187857)) (node (lf 3825639475) (lf 15033171992) (lf 3825639475) (lf 3825639475)) (node (lf 119311307530389) (lf 8855392024062220468288) (lf 119311307530389) (lf 119311307530389)) (node (lf 13724936101521842143284) (lf 891820491177246788) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 3959660571) (lf 837764099630121004) (lf 7969876246530466807864) (lf 3959660571)) (node (lf 9224227823600260169882) (lf 819749693805658152) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332555767837) (lf 1004410478170505224) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792889672121417788) (lf 1062972121162809418) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12953329809) (lf 1008926174237950042) (lf 12953329809) (lf 12953329809)) (node (lf 1663171) (lf 95669054717996) (lf 1663171) (lf 1663171)) (node (lf 827461) (lf 1004396186532397094) (lf 827461) (lf 827461)) (node (lf 3375385) (lf 6124985639985762959368) (lf 3375385) (lf 3375385)))) (node (node (node (lf 79174032212100) (lf 3195229) (lf 6936804515414115024916) (lf 79174032212100)) (node (lf 3154436111) (lf 774704900767711256) (lf 3154436111) (lf 3154436111)) (node (lf 15101206673) (lf 954865381221548084) (lf 15101206673) (lf 15101206673)) (node (lf 16040714415) (lf 882806688410271800) (lf 16040714415) (lf 16040714415))) (node (node (lf 12013707411) (lf 94568939094040) (lf 8707691958588081111082) (lf 12013707411)) (node (lf 1499191) (lf 1080949679992406044) (lf 1499191) (lf 1499191)) (node (lf 65426781003847) (lf 138552827412566) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577880247) (lf 107758515617860) (lf 16577880247) (lf 16577880247))) (node (node (lf 51131384569877) (lf 102265520603188) (lf 9002893916859104002108) (lf 51131384569877)) (node (lf 68723839311917) (lf 1080959575597105192) (lf 68723839311917) (lf 68723839311917)) (node (lf 1827023) (lf 1044940126038065160) (lf 1827023) (lf 1827023)) (node (lf 115457138689183988937637950) (lf 1062963874087403600) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 56628540203047) (lf 954842291477086224) (lf 56628540203047) (lf 56628540203047)) (node (lf 12027664488512300269574) (lf 100067101294636) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15638257831) (lf 122606687322150) (lf 15638257831) (lf 15638257831)) (node (lf 3260709) (lf 747672311108517896) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1138823) (lf 3277117) (lf 8707691939896383438856) (lf 1138823)) (node (lf 466985) (lf 1080943082922639376) (lf 466985) (lf 466985)) (node (lf 129207314800843) (lf 138550008840236) (lf 129207314800843) (lf 129207314800843)) (node (lf 7181262891) (lf 1004417077522071594) (lf 7181262891) (lf 7181262891))) (node (node (lf 1187979) (lf 3309929) (lf 9002947938064399990804) (lf 1187979)) (node (lf 7583834159) (lf 783720896249823256) (lf 7583834159) (lf 7583834159)) (node (lf 8929206034056162730178) (lf 963886874261880884) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1153054011731837136) (lf 1098979471933562936) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 85771907383428) (lf 981891931620196380) (lf 9002839868166017318962) (lf 85771907383428)) (node (lf 35737953558569) (lf 1134992876326256668) (lf 35737953558569) (lf 35737953558569)) (node (lf 1549291054346977364) (lf 9298140914424935563348) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 1153056760913395896) (lf 1004421477447696454) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 1319067) (lf 1135009371618508858) (lf 936856480807256132) (lf 1319067)) (node (lf 1135012671898730652) (lf 12885426216) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 942187) (lf 882810540257738772) (lf 942187) (lf 942187)) (node (lf 8657969217) (lf 118753631895640) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1122437) (lf 3342663) (lf 945830694713180168) (lf 1122437)) (node (lf 10994736881380184383498) (lf 9664102416) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 61028197556295) (lf 9298140892434703007788) (lf 61028197556295) (lf 61028197556295)) (node (lf 13429788193594314407980) (lf 1004406082942500914) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 5301723143) (lf 3252619) (lf 6789203551122010554406) (lf 5301723143)) (node (lf 11289668611578937106450) (lf 119852807651352) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 51133264076869) (lf 8265105215404137693238) (lf 51133264076869) (lf 51133264076869)) (node (lf 16443662515) (lf 1004421476776607804) (lf 16443662515) (lf 16443662515))) (node (node (lf 31337759301653) (lf 117658683621416) (lf 1062947375842820146) (lf 31337759301653)) (node (lf 103916399648923) (lf 8855392004271011168284) (lf 103916399648923) (lf 103916399648923)) (node (lf 1126021967331868874) (lf 1004384089891045384) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 16846119099) (lf 1004418179181199434) (lf 16846119099) (lf 16846119099))) (node (node (lf 2214830105) (lf 15033983072) (lf 9002984000946279481426) (lf 2214830105)) (node (lf 141300197728441) (lf 1080980466318344232) (lf 141300197728441) (lf 141300197728441)) (node (lf 1597603) (lf 81370236551188) (lf 1597603) (lf 1597603)) (node (lf 3285391) (lf 134153237332060) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208351879) (lf 3277139) (lf 6936741465019331723284) (lf 11208351879)) (node (lf 59927477723179) (lf 131951059927056) (lf 59927477723179) (lf 59927477723179)) (node (lf 62127843434513) (lf 117659421818926) (lf 62127843434513) (lf 62127843434513)) (node (lf 1957999) (lf 105015306584114) (lf 1957999) (lf 1957999))) (node (node (lf 14026940559) (lf 774708755769425936) (lf 8707800042780114944038) (lf 14026940559)) (node (lf 33538661834773) (lf 1008922871206674456) (lf 33538661834773) (lf 33538661834773)) (node (lf 134704738771141) (lf 116562057658446) (lf 134704738771141) (lf 134704738771141)) (node (lf 16980549861) (lf 909834883244310596) (lf 16980549861) (lf 16980549861))) (node (node (lf 10537361547) (lf 954870334929666092) (lf 7969930289725995352120) (lf 10537361547)) (node (lf 35738222026781) (lf 927836086473162792) (lf 35738222026781) (lf 35738222026781)) (node (lf 12839366271999406669852) (lf 909832137216704520) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 139105067180221) (lf 945870283775557712) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1368227) (lf 1135026965952036954) (lf 1368227) (lf 1368227)) (node (lf 1459212463387459588) (lf 9297942734051098345516) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16443613413) (lf 1004403883113906214) (lf 16443613413) (lf 16443613413)) (node (lf 3375389) (lf 7231790284410349322248) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9664798854) (lf 3318163) (lf 8707691946493453205524) (lf 9664798854)) (node (lf 96218744414351) (lf 981870486713761816) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728595) (lf 963875879145439284) (lf 1728595) (lf 1728595)) (node (lf 7584211025) (lf 909832140437930040) (lf 7584211025) (lf 7584211025))) (node (node (lf 12013756563) (lf 117658683621400) (lf 7674692304856976687146) (lf 12013756563)) (node (lf 93694038668630720082395158) (lf 7084324429206577840156) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311441748167) (lf 131956428636256) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577896681) (lf 1044957722250641476) (lf 16577896681) (lf 16577896681))) (node (node (lf 10478164998020239958042) (lf 116561319460916) (lf 7969903270327254335548) (lf 10478164998020239958042)) (node (lf 68723570810909) (lf 105557411659816) (lf 68723570810909) (lf 68723570810909)) (node (lf 106389051217826615441096736) (lf 1062924286098661384) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 2105567) (lf 1098992666073096272) (lf 2105567) (lf 2105567))) (node (node (lf 100617059360903) (lf 6346382602065745772560) (lf 100617059360903) (lf 100617059360903)) (node (lf 127008023109831) (lf 102266124582956) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781927) (lf 1062972118746890278) (lf 16577781927) (lf 16577781927)) (node (lf 3211559) (lf 6936741458422261956616) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 155653) (lf 3309867) (lf 7674647250169005228040) (lf 155653)) (node (lf 1035927981061849222) (lf 774698303698042896) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1035945575395639430) (lf 7822284272944942678060) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1621357445551800420) (lf 860288695306485802) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 5033385995) (lf 3490145) (lf 8707709960891962720276) (lf 5033385995)) (node (lf 1071961176664260774) (lf 3489988632) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102158438020456222141603906) (lf 14227767348) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7584194641) (lf 972882535221231672) (lf 7584194641) (lf 7584194641))) (node (node (lf 29139004497941) (lf 89620666974236) (lf 8707746001783609655338) (lf 29139004497941)) (node (lf 101717107859607) (lf 8264916049926136627228) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164759) (lf 9298113889528636407886) (lf 135804116164759) (lf 135804116164759)) (node (lf 17248985321) (lf 1098986069003329604) (lf 17248985321) (lf 17248985321))) (node (node (lf 10805813397) (lf 864791194952532022) (lf 9002947960054632546364) (lf 10805813397)) (node (lf 106115557187741) (lf 138546787024936) (lf 106115557187741) (lf 106115557187741)) (node (lf 1153045214564909264) (lf 1004393986301149204) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 2056383) (lf 115461539463250) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1335435) (lf 3506497) (lf 8560136001704948105224) (lf 1335435)) (node (lf 7046766601) (lf 6862963493724590800912) (lf 7046766601) (lf 7046766601)) (node (lf 1663173) (lf 7896161321232462676012) (lf 1663173) (lf 1663173)) (node (lf 16040943819) (lf 1044940128319766570) (lf 16040943819) (lf 16040943819))) (node (node (lf 1187973) (lf 3260781) (lf 8560262109091584475156) (lf 1187973)) (node (lf 4362444817) (lf 927836086473162776) (lf 4362444817) (lf 4362444817)) (node (lf 1744981) (lf 981902372551442484) (lf 1744981) (lf 1744981)) (node (lf 8255348851) (lf 891817742196850748) (lf 8255348851) (lf 8255348851))) (node (node (lf 116558702747780) (lf 1135014318951071772) (lf 9002857882564526833714) (lf 116558702747780)) (node (lf 31339638497305) (lf 7822284264148849655836) (lf 31339638497305) (lf 31339638497305)) (node (lf 14564384981) (lf 8855446079352376918102) (lf 14564384981) (lf 14564384981)) (node (lf 8389615707) (lf 1044957722384859206) (lf 8389615707) (lf 8389615707))) (node (node (lf 1269911) (lf 981890282822516800) (lf 972885277826285636) (lf 1269911)) (node (lf 532543) (lf 14227767336) (lf 532543) (lf 532543)) (node (lf 1876163) (lf 909832138022010900) (lf 1876163) (lf 1876163)) (node (lf 17249050817) (lf 1062968266563772504) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13221666949) (lf 3293515) (lf 9002983960264349253640) (lf 13221666949)) (node (lf 6862972516324592599178) (lf 1080943082922737680) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912858267791) (lf 837765192095268910) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980484331) (lf 891810589130145842) (lf 16980484331) (lf 16980484331))) (node (node (lf 13892722831) (lf 3416479) (lf 828753597075750950) (lf 13892722831)) (node (lf 133603213631667) (lf 12885426200) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327403610133) (lf 116561118134336) (lf 64327403610133) (lf 64327403610133)) (node (lf 16309182643) (lf 1044957721713770556) (lf 16309182643) (lf 16309182643))) (node (node (lf 48932092846089) (lf 131952334995496) (lf 7674692312553558081592) (lf 48932092846089)) (node (lf 138001260109995) (lf 8265123215508996046876) (lf 138001260109995) (lf 138001260109995)) (node (lf 53332555817045) (lf 1004400582565707784) (lf 53332555817045) (lf 53332555817045)) (node (lf 70926889558109) (lf 111057050501194) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 4362346521) (lf 1008919577168183374) (lf 9003074085033454960744) (lf 4362346521)) (node (lf 1153027620231119008) (lf 1080987063388209192) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7047258181) (lf 1062954525352886292) (lf 7047258181) (lf 7047258181)) (node (lf 3211529) (lf 1062977070374420584) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7305658333200028598407) (lf 3539287) (lf 7231925398996240449556) (lf 7305658333200028598407)) (node (lf 12684992683) (lf 8855391997673941401616) (lf 12684992683) (lf 12684992683)) (node (lf 12396716473473078771728) (lf 8265123225404600696878) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16175194343) (lf 1062954527366152242) (lf 16175194343) (lf 16175194343))) (node (node (lf 1204243) (lf 13087408144) (lf 1044926379995136038) (lf 1204243)) (node (lf 3825639445) (lf 1135030259721961496) (lf 3825639445) (lf 3825639445)) (node (lf 972894631594852500) (lf 117661971955796) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 7986798647) (lf 945863686705791044) (lf 7986798647) (lf 7986798647))) (node (node (lf 12550627467) (lf 1135001675037114412) (lf 8560262128882793775160) (lf 12550627467)) (node (lf 33539064438813) (lf 1135001672419213352) (lf 33539064438813) (lf 33539064438813)) (node (lf 794719) (lf 1004417075240370184) (lf 794719) (lf 794719)) (node (lf 9445872513900345131196) (lf 1004421478118785104) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1315106070263595048) (lf 1135039060579942512) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 14295801989) (lf 954857684640104492) (lf 14295801989) (lf 14295801989)) (node (lf 7047274567) (lf 909818390569893926) (lf 7047274567) (lf 7047274567)) (node (lf 3359007) (lf 6272640657369000624136) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 155659) (lf 3227955) (lf 9002812823478508863496) (lf 155659)) (node (lf 2751782921) (lf 837748699420753936) (lf 2751782921) (lf 2751782921)) (node (lf 12175328519692063694914) (lf 9298023798844391161900) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1621357445551783976) (lf 882810541734133802) (lf 1621357445551783976) (lf 1621357445551783976))) (node (node (lf 1400971) (lf 3228003) (lf 882786896999645204) (lf 1400971)) (node (lf 4362461229) (lf 113254932480024) (lf 4362461229) (lf 4362461229)) (node (lf 102158438020456222074355730) (lf 16107044916) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 132507192074449) (lf 122607895281720) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 83418980732527781374738436) (lf 89620667072540) (lf 972870984175124522) (lf 83418980732527781374738436)) (node (lf 9076653869361651925142) (lf 8855220867485170778140) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061472918) (lf 8265123242996786741326) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16443449529) (lf 1004413780866187334) (lf 16443449529) (lf 16443449529))) (node (node (lf 270363) (lf 1080963977066709046) (lf 8707836083671761879100) (lf 270363)) (node (lf 139100906021021) (lf 963870381587218472) (lf 139100906021021) (lf 139100906021021)) (node (lf 9445746397715736690848) (lf 801722103908155412) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 1958111) (lf 1044957723190165586) (lf 1958111) (lf 1958111)))) (node (node (node (lf 7158066364012550996100) (lf 3227973) (lf 882780299929878536) (lf 7158066364012550996100)) (node (lf 57728185999369) (lf 8264916043329066860560) (lf 57728185999369) (lf 57728185999369)) (node (lf 1941713) (lf 9298113870836938735660) (lf 1941713) (lf 1941713)) (node (lf 15772246187) (lf 1062942977796333610) (lf 15772246187) (lf 15772246187))) (node (node (lf 1286277) (lf 3482023) (lf 1098959680724238356) (lf 1286277)) (node (lf 7583834153) (lf 1008900880973791256) (lf 7583834153) (lf 7583834153)) (node (lf 48933972369429) (lf 1080983764853276724) (lf 48933972369429) (lf 48933972369429)) (node (lf 7986896947) (lf 909830485197799484) (lf 7986896947) (lf 7986896947))) (node (node (lf 5838921751) (lf 13086654504) (lf 7969903264829696196658) (lf 5838921751)) (node (lf 1531963) (lf 123155772080156) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 9298239996915272777818) (lf 1794139) (lf 1794139)) (node (lf 16980599019) (lf 1098987173548294214) (lf 16980599019) (lf 16980599019))) (node (node (lf 1237135) (lf 13825761358) (lf 9003074065242245660740) (lf 1237135)) (node (lf 1581247) (lf 16107044904) (lf 1581247) (lf 1581247)) (node (lf 1892547) (lf 1004417076045676564) (lf 1892547) (lf 1892547)) (node (lf 17248952545) (lf 1099000919121363032) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 2617319431) (lf 3244369) (lf 9003056017858387312648) (lf 2617319431)) (node (lf 8633913991695749628042) (lf 8043645186436697161744) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8191291231262545068174) (lf 1135002771930906670) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980517101) (lf 936853737799548978) (lf 16980517101) (lf 16980517101))) (node (node (lf 13892706439) (lf 3383707) (lf 846767995585265702) (lf 13892706439)) (node (lf 1089971177395601554) (lf 14227767320) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 64327135043605) (lf 138551351017536) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724936101522781798484) (lf 1062972120223285308) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 84628054252200188107210760) (lf 94568939159596) (lf 9002857885863061717048) (lf 84628054252200188107210760)) (node (lf 9224227824150620029098) (lf 9298239962830412316700) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 51133398294557) (lf 846751503112175624) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727329235005) (lf 1044957722653294666) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10805813393) (lf 1135023667417153620) (lf 10805813393) (lf 10805813393)) (node (lf 680003) (lf 6715398563727063498796) (lf 680003) (lf 680003)) (node (lf 893029) (lf 1098959680724262932) (lf 893029) (lf 893029)) (node (lf 3277077) (lf 1099008064269221996) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9740061028098481635332) (lf 3293529) (lf 8560090972305744085012) (lf 9740061028098481635332)) (node (lf 129754989961386) (lf 8855446040869469945872) (lf 129754989961386) (lf 129754989961386)) (node (lf 123709085573265) (lf 954863182198259764) (lf 123709085573265) (lf 123709085573265)) (node (lf 16040943791) (lf 860290895269298232) (lf 16040943791) (lf 16040943791))) (node (node (lf 5570453523) (lf 1134996725959720976) (lf 9002812842170206535722) (lf 5570453523)) (node (lf 7852236853) (lf 10469310492) (lf 7852236853) (lf 7852236853)) (node (lf 1098997070629994644) (lf 119861129461846) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 2023639) (lf 972885278027612228) (lf 2023639) (lf 2023639))) (node (node (lf 51129237069845) (lf 11678277678) (lf 7674728343549600366652) (lf 51129237069845)) (node (lf 35738221977629) (lf 864786790262095912) (lf 35738221977629) (lf 35738221977629)) (node (lf 1843423) (lf 1004421473286946824) (lf 1843423) (lf 1843423)) (node (lf 1153060609204256956) (lf 1044949475577888848) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 1368103) (lf 79168327057424) (lf 1368103) (lf 1368103)) (node (lf 47834057990151) (lf 1080958476085526572) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040927463) (lf 1004418176765280294) (lf 16040927463) (lf 16040927463)) (node (lf 3178789) (lf 7231871349203642138632) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 7969822176946659196936) (lf 1204357)) (node (lf 7046766631) (lf 954842291477217296) (lf 7046766631) (lf 7046766631)) (node (lf 99740291233317385788735498) (lf 119858310889516) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1925227) (lf 1004411579963850794) (lf 1925227) (lf 1925227))) (node (node (lf 13624369291) (lf 3178857) (lf 909808494763917332) (lf 13624369291)) (node (lf 3154452497) (lf 123151745089560) (lf 3154452497) (lf 3154452497)) (node (lf 133605361361107) (lf 1008919572671742004) (lf 133605361361107) (lf 133605361361107)) (node (lf 9445818464107210014928) (lf 1062954527768805432) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 83418980840616371656237060) (lf 13087506460) (lf 9003074050948594499626) (lf 83418980840616371656237060)) (node (lf 35737953558581) (lf 10469408796) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106603545) (lf 8043744303011894837332) (lf 48934106603545) (lf 48934106603545)) (node (lf 15638143161) (lf 945864779774967878) (lf 15638143161) (lf 15638143161))) (node (node (lf 221199) (lf 1008908582051905594) (lf 1098981670956793916) (lf 221199)) (node (lf 139100905906333) (lf 864793387331960872) (lf 139100905906333) (lf 139100905906333)) (node (lf 876647) (lf 1004403881905946644) (lf 876647) (lf 876647)) (node (lf 8658067553) (lf 1098993765584724050) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 172037) (lf 3162439) (lf 8560226073697495678984) (lf 172037)) (node (lf 58827831894059) (lf 95667175669776) (lf 58827831894059) (lf 58827831894059)) (node (lf 44535523139655) (lf 9298122878036193493036) (lf 44535523139655) (lf 44535523139655)) (node (lf 13429788193594314408036) (lf 860288695843356722) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1171471) (lf 3277173) (lf 6936741474914936373286) (lf 1171471)) (node (lf 1466419) (lf 105557411659800) (lf 1466419) (lf 1466419)) (node (lf 64327135158341) (lf 7822257256844736544822) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577896691) (lf 1004418178241675324) (lf 16577896691) (lf 16577896691))) (node (node (lf 14429642887) (lf 105564055535656) (lf 8560262125584258891826) (lf 14429642887)) (node (lf 94905178124558541550665754) (lf 8265069172313467502620) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584825608357357961242) (lf 107764958093380) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846315707) (lf 936859779543466058) (lf 16846315707) (lf 16846315707))) (node (node (lf 1826959) (lf 14362894422) (lf 1044949469739319376) (lf 1826959)) (node (lf 1581121) (lf 1080977167783411752) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 972858889748545556) (lf 1925283) (lf 1925283)) (node (lf 3187075) (lf 129755190755420) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10134560903) (lf 3162451) (lf 8707610881700160389140) (lf 10134560903)) (node (lf 7315234859) (lf 117657408552976) (lf 7315234859) (lf 7315234859)) (node (lf 1712209) (lf 9298023799943902789678) (lf 1712209) (lf 1712209)) (node (lf 15906676909) (lf 972882534818578482) (lf 15906676909) (lf 15906676909))) (node (node (lf 1140973577) (lf 878287698908119056) (lf 7969930279830390702118) (lf 1140973577)) (node (lf 31339638579221) (lf 16107044888) (lf 31339638579221) (lf 31339638579221)) (node (lf 134704470319301) (lf 9298113881832055013440) (lf 134704470319301) (lf 134704470319301)) (node (lf 16980549875) (lf 891820484734795844) (lf 16980549875) (lf 16980549875))) (node (node (lf 6107144219) (lf 864785697394393132) (lf 9002893914660080746552) (lf 6107144219)) (node (lf 1548349) (lf 837764092583575592) (lf 1548349) (lf 1548349)) (node (lf 68725987057693) (lf 891817738707189768) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792886373586534460) (lf 1098989372571549770) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 15100813457) (lf 1008926176385433690) (lf 15100813457) (lf 15100813457)) (node (lf 1728707) (lf 7822203208151649861676) (lf 1728707) (lf 1728707)) (node (lf 15906709733) (lf 860285396503117862) (lf 15906709733) (lf 15906709733)) (node (lf 3408153) (lf 6567707497755597504520) (lf 3408153) (lf 3408153)))) (node (node (node (lf 79174032212100) (lf 3244381) (lf 7231952420594004721684) (lf 79174032212100)) (node (lf 7449468967) (lf 85765396856856) (lf 7449468967) (lf 7449468967)) (node (lf 16174948497) (lf 1135009369000722484) (lf 16174948497) (lf 16174948497)) (node (lf 8855513644349823500462) (lf 1004410481391730744) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14161191059) (lf 107213926793240) (lf 7231970447087142141994) (lf 14161191059)) (node (lf 31339772796967) (lf 1134992876326158364) (lf 31339772796967) (lf 31339772796967)) (node (lf 47834326425623) (lf 123159932829786) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577781975) (lf 122608700588100) (lf 16577781975) (lf 16577781975))) (node (node (lf 10478020867438799962132) (lf 105564055535668) (lf 7674737350748855124028) (lf 10478020867438799962132)) (node (lf 68723839311901) (lf 1135002771930857512) (lf 68723839311901) (lf 68723839311901)) (node (lf 53332555800657) (lf 1044909887320743944) (lf 53332555800657) (lf 53332555800657)) (node (lf 2105595) (lf 1062963868517261392) (lf 2105595) (lf 2105595))) (node (node (lf 10847144912193109426215) (lf 1008885487810838544) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 12027736546106338197510) (lf 7822239236948668891180) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040911047) (lf 1044926379995160614) (lf 16040911047) (lf 16040911047)) (node (lf 3309861) (lf 8560036922513145774088) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 9002839845076273135624) (lf 1204359)) (node (lf 335881) (lf 1134986279256391696) (lf 335881) (lf 335881)) (node (lf 8634058124478159274122) (lf 7822347323339725979692) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040960235) (lf 1004418177033715754) (lf 16040960235) (lf 16040960235))) (node (node (lf 11611119755) (lf 3342697) (lf 7969939277134040809492) (lf 11611119755)) (node (lf 7583686673) (lf 94561490010136) (lf 7583686673) (lf 7583686673)) (node (lf 8043744303020015894674) (lf 981901273039798324) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1153054011731804368) (lf 1099000916973879352) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 954848892909928580) (lf 1008895937198424092) (lf 7674692309255023198258) (lf 954848892909928580)) (node (lf 35737953558553) (lf 100066027552796) (lf 35737953558553) (lf 35737953558553)) (node (lf 12691792317210438565912) (lf 9298167936022699835476) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 1108019664322756792) (lf 108858027245638) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 1319063) (lf 1135014320964337722) (lf 8707800059272789360708) (lf 1319063)) (node (lf 9298023808194401632412) (lf 954868679756480552) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 13060808272824844976194) (lf 882786897200971796) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 8657838145) (lf 122610042765400) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 10000343173) (lf 3162443) (lf 9002956938666584981512) (lf 10000343173)) (node (lf 102816082665643) (lf 927820693310439440) (lf 102816082665643) (lf 102816082665643)) (node (lf 43435743043599) (lf 8855446056262632734764) (lf 43435743043599) (lf 43435743043599)) (node (lf 13429788191944845590572) (lf 882810542271004722) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 5301985295) (lf 3449251) (lf 6936777503711955402790) (lf 5301985295)) (node (lf 11289920815357227335731) (lf 123151745187864) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 64327672078421) (lf 9298023806540972556346) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577880275) (lf 105015977672764) (lf 16577880275) (lf 16577880275))) (node (node (lf 31338296188949) (lf 119857706909736) (lf 1098976173398655026) (lf 31338296188949)) (node (lf 138001394393267) (lf 9298113862040845713436) (lf 138001394393267) (lf 138001394393267)) (node (lf 999919527894007962) (lf 1004393985495842824) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 9298289549712696230074) (lf 972888583004946506) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 2214830097) (lf 16107462768) (lf 1098993765584699474) (lf 2214830097)) (node (lf 869299194305118368) (lf 1135023662652096552) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 8929278100447367282850) (lf 122605479362580) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3318163) (lf 134148203995228) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355835527) (lf 3293523) (lf 7674611227969055965204) (lf 13355835527)) (node (lf 499757) (lf 138548129792016) (lf 499757) (lf 499757)) (node (lf 62128917192721) (lf 123156980039726) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584211047) (lf 122607492628530) (lf 7584211047) (lf 7584211047))) (node (node (lf 10805715081) (lf 89619861766160) (lf 9002947947960004640806) (lf 10805715081)) (node (lf 3557187605) (lf 1008923970718318616) (lf 3557187605) (lf 3557187605)) (node (lf 119311307415701) (lf 117661569302606) (lf 119311307415701) (lf 119311307415701)) (node (lf 16980549845) (lf 1004413780731969604) (lf 16980549845) (lf 16980549845))) (node (node (lf 12550643867) (lf 981891932693938220) (lf 9002947957855609290808) (lf 12550643867)) (node (lf 68723839311931) (lf 954857684640038952) (lf 68723839311931) (lf 68723839311931)) (node (lf 12839492374438441861148) (lf 909801897895477256) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304224719037) (lf 945870277333106768) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1400995) (lf 1080987068958376032) (lf 1400995) (lf 1400995)) (node (lf 1459221259480481796) (lf 819749693805723692) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15906676933) (lf 1004406082137194534) (lf 15906676933) (lf 15906676933)) (node (lf 3391773) (lf 7748299118475156291592) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9664798852) (lf 3375457) (lf 9002839851673342902292) (lf 9664798852)) (node (lf 131403384971431) (lf 1008892084880637976) (lf 131403384971431) (lf 131403384971431)) (node (lf 50033618231379) (lf 981890277923356724) (lf 50033618231379) (lf 50033618231379)) (node (lf 70926084186217) (lf 1004413779926663224) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 14161240211) (lf 117660831105048) (lf 846770194608521258) (lf 14161240211)) (node (lf 93696104730989123407855638) (lf 94568469331996) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415315) (lf 138553498501216) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577896633) (lf 1062957277017636932) (lf 16577896633) (lf 16577896633))) (node (node (lf 10478164998020038606868) (lf 123156241842228) (lf 8707773033276978577468) (lf 10478164998020038606868)) (node (lf 68723570745373) (lf 426024) (lf 68723570745373) (lf 68723570745373)) (node (lf 106390194929471084095537184) (lf 1062972116733624328) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105535) (lf 1099000918584492112) (lf 2105535) (lf 2105535))) (node (node (lf 127005875364007) (lf 702640710196887568) (lf 127005875364007) (lf 127005875364007)) (node (lf 118211393151111) (lf 8855274919476792344620) (lf 118211393151111) (lf 118211393151111)) (node (lf 15503777959) (lf 1098983323579875366) (lf 15503777959) (lf 15503777959)) (node (lf 3326247) (lf 8560054936911655288840) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 548869) (lf 3244337) (lf 7969795155348894924808) (lf 548869)) (node (lf 8486322024707295297670) (lf 783705503087001616) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466157489704943750) (lf 8043645201829859950636) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282160193960349040680) (lf 1004403883382341674) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 5033517067) (lf 3514795) (lf 9002857866071852417044) (lf 5033517067)) (node (lf 1071961176664260750) (lf 102258474024984) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102157552558725185994768402) (lf 14362001460) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7584161873) (lf 972878680957845560) (lf 7584161873) (lf 7584161873))) (node (node (lf 46731190542357) (lf 107212853018652) (lf 8707755008982864412714) (lf 46731190542357)) (node (lf 135802102669479) (lf 8855211860285916020764) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571270) (lf 8043744299713359953998) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17248985273) (lf 1099000917779185732) (lf 17248985273) (lf 17248985273))) (node (node (lf 12684894365) (lf 13087719478) (lf 7969939299124273365052) (lf 12684894365)) (node (lf 139101174472891) (lf 837769590141796392) (lf 139101174472891) (lf 139101174472891)) (node (lf 1013431976446263456) (lf 860280997248581652) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 2023663) (lf 115455097012306) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1597579) (lf 3547567) (lf 8707709954294892953608) (lf 1597579)) (node (lf 3825541129) (lf 7084324422609508073488) (lf 3825541129) (lf 3825541129)) (node (lf 1941707) (lf 8043735273822407524396) (lf 1941707) (lf 1941707)) (node (lf 16040943787) (lf 1044928579018416170) (lf 16040943787) (lf 16040943787))) (node (node (lf 11611119761) (lf 3342701) (lf 8707836061681529323540) (lf 11611119761)) (node (lf 7583834157) (lf 954857684640038936) (lf 7583834157) (lf 7583834157)) (node (lf 51133264076883) (lf 1008923970718318644) (lf 51133264076883) (lf 51133264076883)) (node (lf 7852679251) (lf 891816086688284732) (lf 7852679251) (lf 7852679251))) (node (node (lf 1237015) (lf 94568939094056) (lf 7969876243231931924530) (lf 1237015)) (node (lf 35737953443865) (lf 9298023790048298139676) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101272279) (lf 9298167937122211463254) (lf 15101272279) (lf 15101272279)) (node (lf 8389615675) (lf 1062958376529264710) (lf 8389615675) (lf 8389615675))) (node (node (lf 1269903) (lf 1008911880586788928) (lf 9002983993249698086980) (lf 1269903)) (node (lf 516155) (lf 14362001448) (lf 516155) (lf 516155)) (node (lf 1876131) (lf 909808494965243924) (lf 1876131) (lf 1876131)) (node (lf 2105585) (lf 1062972122102333528) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1105927) (lf 3359055) (lf 1044909887320719368) (lf 1105927)) (node (lf 8633913991695816810658) (lf 7822257235954015617040) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 131405532717255) (lf 11677368366) (lf 131405532717255) (lf 131405532717255)) (node (lf 15906726061) (lf 1004411580500721714) (lf 15906726061) (lf 15906726061))) (node (node (lf 11745222795) (lf 3506557) (lf 8560118003799113007142) (lf 11745222795)) (node (lf 133603213598867) (lf 981890277923356696) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327672045637) (lf 117660629778496) (lf 64327672045637) (lf 64327672045637)) (node (lf 9224480056519836713138) (lf 1062952873400721468) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 84626873552489231146975240) (lf 131954482479144) (lf 7969840217733447778360) (lf 84626873552489231146975240)) (node (lf 138001260109979) (lf 9298140883638609985564) (lf 138001260109979) (lf 138001260109979)) (node (lf 68725987057755) (lf 860288693024784392) (lf 68725987057755) (lf 68725987057755)) (node (lf 70926889492573) (lf 122609103241290) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 6509830169) (lf 1008919579315667022) (lf 6509830169) (lf 6509830169)) (node (lf 565315) (lf 1135030259721961512) (lf 565315) (lf 565315)) (node (lf 860261) (lf 1062930883168428052) (lf 860261) (lf 860261)) (node (lf 3293449) (lf 1099005865245966440) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1122313) (lf 3211609) (lf 7305712375291212873748) (lf 1122313)) (node (lf 130304812884139) (lf 9298113855443775946768) (lf 130304812884139) (lf 130304812884139)) (node (lf 15101206735) (lf 837769590141796404) (lf 15101206735) (lf 15101206735)) (node (lf 16175194319) (lf 1062972119552196658) (lf 16175194319) (lf 16175194319))) (node (node (lf 3422724115) (lf 981874338628845584) (lf 8707908129171172032550) (lf 3422724115)) (node (lf 7852204085) (lf 774704900767809564) (lf 7852204085) (lf 7852204085)) (node (lf 1098997070630109332) (lf 119860995244116) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 7986667575) (lf 945863680263340100) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698373275) (lf 1135014320024813612) (lf 8707836081472738623544) (lf 14698373275)) (node (lf 68723570860077) (lf 95661001654312) (lf 68723570860077) (lf 68723570860077)) (node (lf 778331) (lf 945830694914506760) (lf 778331) (lf 778331)) (node (lf 1153060609606975676) (lf 114362027835472) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1315106069726691332) (lf 702640708586242064) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 1026937276495052932) (lf 963864884029063212) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047274535) (lf 1004413778718703654) (lf 7047274535) (lf 7047274535)) (node (lf 3440927) (lf 6567788562548890320904) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 9518817189505810874372) (lf 3309875) (lf 6936804508817045258248) (lf 9518817189505810874372)) (node (lf 7046766631) (lf 864770297587630096) (lf 7046766631) (lf 7046766631)) (node (lf 12175256455500754599946) (lf 113261241024556) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175145191) (lf 1004410480452206634) (lf 16175145191) (lf 16175145191))) (node (node (lf 1663115) (lf 3260771) (lf 8707745989688981749780) (lf 1663115)) (node (lf 3154485265) (lf 116553870016536) (lf 3154485265) (lf 3154485265)) (node (lf 120410953392339) (lf 16912449588) (lf 120410953392339) (lf 120410953392339)) (node (lf 141303419347177) (lf 1044940129259290680) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 83418980840616371656237074) (lf 837759151358033948) (lf 8707836073776157229098) (lf 83418980840616371656237074)) (node (lf 9076653869361651826838) (lf 819740897712701468) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798001593970114710) (lf 8855419053356566134862) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17248887001) (lf 936857586962661446) (lf 17248887001) (lf 17248887001))) (node (node (lf 270359) (lf 864793393975787578) (lf 9002983988851651575868) (lf 270359)) (node (lf 106115557073053) (lf 1008906378532012072) (lf 106115557073053) (lf 106115557073053)) (node (lf 843877) (lf 1004400583371014164) (lf 843877) (lf 843877)) (node (lf 1958079) (lf 1062964968028889170) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1409359877) (lf 3260741) (lf 8560172030501967134728) (lf 1409359877)) (node (lf 1400875) (lf 8855211853688846254096) (lf 1400875) (lf 1400875)) (node (lf 1941701) (lf 8043744281021662281772) (lf 1941701) (lf 1941701)) (node (lf 9224444023324234301610) (lf 1062972119015325738) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1417349) (lf 3506545) (lf 8707908119275567382548) (lf 1417349)) (node (lf 7583637521) (lf 1080958476085461016) (lf 7583637521) (lf 7583637521)) (node (lf 51132995625029) (lf 1135026961187029044) (lf 51132995625029) (lf 51132995625029)) (node (lf 8255332435) (lf 1004413780195098684) (lf 8255332435) (lf 8255332435))) (node (node (lf 12282159251) (lf 100066497314856) (lf 9002947954557074407474) (lf 12282159251)) (node (lf 33539064487979) (lf 131951865233436) (lf 33539064487979) (lf 33539064487979)) (node (lf 51133398278219) (lf 9298240000213807661152) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599003) (lf 1098987168514957382) (lf 16980599003) (lf 16980599003))) (node (node (lf 1564823) (lf 13826023502) (lf 972888576361168970) (lf 1564823)) (node (lf 1564859) (lf 16912449576) (lf 1564859) (lf 1564859)) (node (lf 1892515) (lf 945860935041040404) (lf 1892515) (lf 1892515)) (node (lf 17248952513) (lf 127556167467100) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 4764803079) (lf 3260753) (lf 6936723450620822208532) (lf 4764803079)) (node (lf 1417261) (lf 8855301925681393827856) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125297806) (lf 7822239238048180518958) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104396091565) (lf 936846585403932722) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 13892968591) (lf 3506559) (lf 8560136018197622521894) (lf 13892968591)) (node (lf 1089973376418857106) (lf 14362001432) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 119311307530437) (lf 8043735284817523802176) (lf 119311307530437) (lf 119311307530437)) (node (lf 13724904574675183108148) (lf 1098983325056270396) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 84628054252200188107194376) (lf 107213926858796) (lf 7453367412465659838520) (lf 84628054252200188107194376)) (node (lf 9224227824150620029082) (lf 783720896249823272) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718605853) (lf 882810539452432392) (lf 68725718605853) (lf 68725718605853)) (node (lf 68726792364093) (lf 1062960575552520266) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12953329821) (lf 1008923975214694486) (lf 12953329821) (lf 12953329821)) (node (lf 1614019) (lf 6862972516317008347180) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 1099000914557960212) (lf 7852564549) (lf 7852564549)) (node (lf 3293461) (lf 1099008059235991647) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9740061028098951421958) (lf 3391835) (lf 8707664924895688933396) (lf 9740061028098951421958)) (node (lf 1433647) (lf 9298239956233342550032) (lf 1433647) (lf 1433647)) (node (lf 132505178595473) (lf 1135007169977434164) (lf 132505178595473) (lf 132505178595473)) (node (lf 16040911055) (lf 1004406083345154104) (lf 16040911055) (lf 16040911055))) (node (node (lf 10134659219) (lf 10939072536) (lf 6936804527508742930474) (lf 10134659219)) (node (lf 64325524299797) (lf 954848888546983964) (lf 64325524299797) (lf 64325524299797)) (node (lf 1761367) (lf 123159664394326) (lf 1761367) (lf 1761367)) (node (lf 2023607) (lf 1004421477313478724) (lf 2023607) (lf 2023607))) (node (node (lf 33537319477269) (lf 13087653934) (lf 7969876248729490063420) (lf 33537319477269)) (node (lf 68723839311925) (lf 11677319208) (lf 68723839311925) (lf 68723839311925)) (node (lf 1827035) (lf 74773166784520) (lf 1827035) (lf 1827035)) (node (lf 1056863) (lf 1044949469739343952) (lf 1056863) (lf 1056863))) (node (node (lf 30239724216359) (lf 864770297587499024) (lf 30239724216359) (lf 30239724216359)) (node (lf 56630687883271) (lf 1135001672419278892) (lf 56630687883271) (lf 56630687883271)) (node (lf 16577798375) (lf 972868785353195558) (lf 16577798375) (lf 16577798375)) (node (lf 3195173) (lf 7674593206973476683784) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335429) (lf 3506491) (lf 828737104401334280) (lf 1335429)) (node (lf 57728185999399) (lf 963849490866176016) (lf 57728185999399) (lf 57728185999399)) (node (lf 14698537163) (lf 123156845821996) (lf 14698537163) (lf 14698537163)) (node (lf 7315742795) (lf 1004413778987139114) (lf 7315742795) (lf 7315742795))) (node (node (lf 13624500363) (lf 3211625) (lf 9002920916466635718676) (lf 13624500363)) (node (lf 7583686697) (lf 131948911853592) (lf 7583686697) (lf 7583686697)) (node (lf 133604958691475) (lf 1080977167783411764) (lf 133604958691475) (lf 133604958691475)) (node (lf 1153054011731837160) (lf 1062972119954849848) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 117108525670547) (lf 954870333855924252) (lf 6936804531906789441586) (lf 117108525670547)) (node (lf 31339772813353) (lf 954848888547082268) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332287348761) (lf 8265123246295321624660) (lf 53332287348761) (lf 53332287348761)) (node (lf 1153056760913527000) (lf 1004418178912763974) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 778267) (lf 1080966176089964602) (lf 8707908141265799938108) (lf 778267)) (node (lf 864795044787617948) (lf 12482723880) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 942183) (lf 860290892853379092) (lf 942183) (lf 942183)) (node (lf 8658067521) (lf 1099000918718709842) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 4630683653) (lf 3211591) (lf 8707800026287440527368) (lf 4630683653)) (node (lf 10994736881380318609451) (lf 7822203192758487072784) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 61028331806795) (lf 8265123224305089069100) (lf 61028331806795) (lf 61028331806795)) (node (lf 110016824881924623630630956) (lf 1004403883919212594) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 3154255887) (lf 3309941) (lf 8560054953404329705510) (lf 3154255887)) (node (lf 32439284441139) (lf 426008) (lf 32439284441139) (lf 32439284441139)) (node (lf 46734814781461) (lf 105565330604086) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846332147) (lf 972882535489667132) (lf 16846332147) (lf 16846332147))) (node (node (lf 14429905047) (lf 1335336) (lf 8707836078174203740210) (lf 14429905047)) (node (lf 94905178124558541550600218) (lf 8043735265026314502172) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 120410684874907) (lf 127558314950719) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846250203) (lf 1004417079669555274) (lf 16846250203) (lf 16846250203))) (node (node (lf 8191210140627507527822) (lf 14631329882) (lf 1098992666073071696) (lf 8191210140627507527822)) (node (lf 96718788228421268288241696) (lf 981901273039798312) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990851) (lf 1004421474092253204) (lf 1990851) (lf 1990851)) (node (lf 3219847) (lf 129749620613212) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208302727) (lf 3195219) (lf 9002758786880050085908) (lf 11208302727)) (node (lf 4094009387) (lf 119856431841296) (lf 4094009387) (lf 4094009387)) (node (lf 62128917192783) (lf 113261375242286) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980484269) (lf 972875382422962226) (lf 16980484269) (lf 16980484269))) (node (node (lf 5435957257) (lf 89619861667856) (lf 936839988132839462) (lf 5435957257)) (node (lf 64325255864371) (lf 16912449560) (lf 64325255864371) (lf 64325255864371)) (node (lf 117112149942421) (lf 8265105220901695832128) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443662549) (lf 1004411581708681284) (lf 16443662549) (lf 16443662549))) (node (node (lf 6107389979) (lf 11544059948) (lf 7969885253729721565240) (lf 6107389979)) (node (lf 35738222026805) (lf 864785690750451752) (lf 35738222026805) (lf 35738222026805)) (node (lf 68725718556701) (lf 891787499385962504) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067245805) (lf 1098989367538212938) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 15101075617) (lf 1080983768276009050) (lf 15101075617) (lf 15101075617)) (node (lf 1613893) (lf 8264925065921484406828) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 1004400584578973734) (lf 16443580645) (lf 16443580645)) (node (lf 3424537) (lf 6789068426640514777096) (lf 3424537) (lf 3424537)))) (node (node (node (lf 79174032212100) (lf 3277149) (lf 7748461254658811691028) (lf 79174032212100)) (node (lf 25841409253391) (lf 10469212184) (lf 25841409253391) (lf 25841409253391)) (node (lf 132506252353681) (lf 12885426228) (lf 132506252353681) (lf 132506252353681)) (node (lf 1974385) (lf 891813887665029176) (lf 1974385) (lf 1974385))) (node (node (lf 12013723795) (lf 1597464) (lf 7305757423382114566186) (lf 12013723795)) (node (lf 30239992635415) (lf 6420241642551826022428) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215151126) (lf 131956025983066) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781943) (lf 1044942878508122180) (lf 16577781943) (lf 16577781943))) (node (node (lf 10478164982626875818004) (lf 1335348) (lf 891816086486958140) (lf 10478164982626875818004)) (node (lf 33538661785629) (lf 100059182432296) (lf 33538661785629) (lf 33538661785629)) (node (lf 70925010313297) (lf 1044957718224109576) (lf 70925010313297) (lf 70925010313297)) (node (lf 2105591) (lf 1062972121565462608) (lf 2105591) (lf 2105591))) (node (node (lf 10847144907794660253702) (lf 1080943082922508304) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 12027736550504384708614) (lf 8855256905078282829868) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911015) (lf 1044957720237375526) (lf 16040911015) (lf 16040911015)) (node (lf 3326245) (lf 8707610875103090622472) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1335431) (lf 3375425) (lf 7674692286165279014920) (lf 1335431)) (node (lf 860201) (lf 6420241635954756255760) (lf 860201) (lf 860201)) (node (lf 14027415749) (lf 8043708252224643252268) (lf 14027415749) (lf 14027415749)) (node (lf 16846266603) (lf 972882534281707562) (lf 16846266603) (lf 16846266603))) (node (node (lf 1286283) (lf 3178861) (lf 945837291782946836) (lf 1286283)) (node (lf 4362444841) (lf 819749693805658136) (lf 4362444841) (lf 4362444841)) (node (lf 8929188018558074372242) (lf 1008922871206674484) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1153054011597586640) (lf 882810542942093372) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 116558702747794) (lf 1008913529384468508) (lf 7969840214434912895026) (lf 116558702747794)) (node (lf 31339772715033) (lf 7084387479601361141788) (lf 31339772715033) (lf 31339772715033)) (node (lf 12691792317210438565912) (lf 8265123247394833252438) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 1153056760108089528) (lf 122608834805830) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 1319055) (lf 12886237248) (lf 7969939303522319876164) (lf 1319055)) (node (lf 1135011022429847708) (lf 1080969471201902632) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1892581) (lf 1004410478975811604) (lf 1892581) (lf 1892581)) (node (lf 2105597) (lf 1044953867785855064) (lf 2105597) (lf 2105597)))) (node (node (node (lf 13221568645) (lf 3195211) (lf 972852292477452296) (lf 13221568645)) (node (lf 129204361732267) (lf 954842291477315600) (lf 129204361732267) (lf 129204361732267)) (node (lf 100949364644900102929465358) (lf 9298167914032467279916) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13429788193594314358828) (lf 882803389875388466) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 9731956875) (lf 3187075) (lf 6936804525309719674918) (lf 9731956875)) (node (lf 11289920813158069854226) (lf 131948911951896) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 51133264076821) (lf 119859250413626) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577880243) (lf 103360469106748) (lf 16577880243) (lf 16577880243))) (node (node (lf 31337759285257) (lf 119859854393384) (lf 9003056040948131495986) (lf 31337759285257)) (node (lf 103916399583387) (lf 8043744272225569259548) (lf 103916399583387) (lf 103916399583387)) (node (lf 1126021967331868826) (lf 860280996443275272) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2072701) (lf 972888576562495562) (lf 2072701) (lf 2072701))) (node (node (lf 4362346525) (lf 16107724912) (lf 1044953867785830488) (lf 4362346525)) (node (lf 1153027620231151800) (lf 981902372551442472) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876069) (lf 1044940126843371540) (lf 1876069) (lf 1876069)) (node (lf 3326211) (lf 134155384815708) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208417415) (lf 3359063) (lf 8707628896098669903892) (lf 11208417415)) (node (lf 892973) (lf 8855364976076177129488) (lf 892973) (lf 892973)) (node (lf 1513271053890756686) (lf 131953073193006) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 7584211023) (lf 1044940128856637490) (lf 7584211023) (lf 7584211023))) (node (node (lf 14026940553) (lf 837759150552727568) (lf 972868785151868966) (lf 14026940553)) (node (lf 7852171315) (lf 1135024762163740696) (lf 7852171315) (lf 7852171315)) (node (lf 134704738771093) (lf 119860592590926) (lf 134704738771093) (lf 134704738771093)) (node (lf 16443547861) (lf 936856487451033668) (lf 16443547861) (lf 16443547861))) (node (node (lf 14698127515) (lf 1008900885470511148) (lf 7969939296925250109496) (lf 14698127515)) (node (lf 33539064504365) (lf 981879282806915112) (lf 33539064504365) (lf 33539064504365)) (node (lf 12839492372788973043740) (lf 1004413776705437704) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304224653501) (lf 1004418179583852624) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1466531) (lf 1135030262339436640) (lf 1466531) (lf 1466531)) (node (lf 11953940565910645915652) (lf 837764092583641132) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16443547845) (lf 882796792805621798) (lf 16443547845) (lf 16443547845)) (node (lf 3440925) (lf 8559955857719852957704) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1138699) (lf 3408225) (lf 7231970434992514236436) (lf 1138699)) (node (lf 131403384971407) (lf 1080949679992307736) (lf 131403384971407) (lf 131403384971407)) (node (lf 63227757764691) (lf 1008911876090232884) (lf 63227757764691) (lf 63227757764691)) (node (lf 62129722695761) (lf 936849883938816056) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14161436819) (lf 123156241842200) (lf 8560136020396645777450) (lf 14161436819)) (node (lf 101717107957927) (lf 7600833263271384809500) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441748119) (lf 138554572243056) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577798361) (lf 1062957271447494724) (lf 16577798361) (lf 16577798361))) (node (node (lf 10478164998020239958036) (lf 131952334995508) (lf 936852082760745020) (lf 10478164998020239958036)) (node (lf 95509714830349899919687724) (lf 116553870114856) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 106390194929471084095471648) (lf 1098953083654496264) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2056439) (lf 972892981051457618) (lf 2056439) (lf 2056439))) (node (node (lf 819750800901554310) (lf 85771570872336) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1035945575865442498) (lf 9297996777246626889772) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 9076870068535266164902) (lf 1099000915765919782) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162411) (lf 8707628889501600137224) (lf 3162411) (lf 3162411)))))))
set_option maxRecDepth 524288 in
private def p30918 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8e2404c8bf101116362b681d70b1946b62e885cd235949c607f84a285fb0ea417e47b98f7220aa937c03307b949b61e8805d019e101a935c87f24d323143ee52678e5a1cac2de526583a6498e06180e28407076c10151d583b64752930c3ad0f560ca41e2525f875a0f12227c573019e113a92ec733092a14fa92ac825110b221c442523b87221d9291cc04101e200b291bc72902ae0cd291ac3af0e7248ae33187928b1315b42c452018dba1d9a8afc6c501fe0b328a3c2e1099a039c08950798b8e07a2451c20d0fff079c3e2c06b0f7b1fbc3dcc8c10f891ede334869a8f6b168c2d385bf0f6e45942ea85d90bae459c8a9916900721ef48af921f228e48ac0f5920105be41e488c8829105a0b3c3da87b9065a0ce43ff88a321e2186411b82970c7148ae3db91650baa48da90fc2ed04c607aa3dec7f50f7a20c43db91650bb2454c1e380390bae45a42df921ea0f31edc8b285d922a6175c1e3803922d216fc17882ed05be41e48a3911901e601040c48123094a0f828afc7b722ca17648a980390bae45a42ea91670b7e169c2d081e703d2093c12c922b24691ede3db9015044a00c48af91590b7e48ec2ee91670c2e097c0f387f10f72228c91c86810c6d48e691d85dd22ce48e492a9168a4771edc80a8225006248e48b485bf247607a417882ed05be41e48a3911924b703cc92cc041249f062408d523b8f6e40548a9803122be45641e585bf24751c8644a86088e3b1c843bb871ca4531e843b1515fa2be10948a95221a48a1fc28afc3d72472180421385e0a2af1cbc3b14801844a079a3ddc83510511ede3dd91670bba454c92787b7247245a42df922110621ef43fa808d21e21fe610f825103cd1eee31887b7247218042f087bb0c2e48a23ddc7b7011e45623dbd23922d21edc2d385a51002454c01f802d0ff2087c3dd47f98d4e1aa48af80ff22311eee3fc9079006a48e48b487b722ae16fc0f487f30f7622d440091530bba459c8b192578e92132c36847f9a47245a43db85a70b4a455c4009153007e00b407991190d5216fc2ee9167043e1fe407a915f24ae12c48b147f99d0a3a240f2824f04c61fe48a352578fe61eec45a86d124ab1d248b152538cfe494630b8638a2af169c2d282f105be41e488c803d01e600b2400c039078e48e48b485bf100200f483c82f1243a20c43de87f5043e07a2400c0390f6e48e48b485bf0b4e1694016880110621ef43fa821f03d20bc48ab520183d648548abc2df20f203cc88c4801878e48741f09079096a03d48af47f9a486062407880d901651ede3db91470b4e16847428e890ff243c4132924d04951fe63fc80572186083c927916700b2455c2f2804704e22004900524f8bba00e48a947b78ff2015c861923922d216fc107803905da454c2ee91670f6e098c0f2523f816606040c281b68ff31fe491f524d80aa014c008924324970cfc0db524987ba18f4923c82d248b22ec4515243830e0374059523f80ae430c00e923922d216fc2d385a3041e079c0f482ed05be451c88c82cf06720944878523584c60b7c91a90f08ff3011c02c91570fda1ed43fc80572186179410781f7247e490613890f0a47f01648ab85e500ae430c3f687b50ff2011c10781f704de169c2d082490f6e19548b347b780ae430c10785bf0f6d225e3a586d08f6f1fbc3db889700b2455c2f2923d8d02181a91cc5bf0bbe454c1e38039247248ee3fa87bd10620f7291cc5df22a600e42df92330bb648de12f9166a46b092c8a38339223148ce10f81e6a4631eec45a86d0a43f487c1f0522f8df204dc186483d907a22fc414522d8f72228c91352298bba459c91585d922ca16fc2cf807f079610ac8ad867f245218e48f68410a457096404690f0a453009c00d8433086a100c8ab52278d0218e2912c01b0026488e06f8074a4430f1c1ec921f898e458a90ec5cf006e13341f0521b8d1e1a2c3c952198d861cec1675217897203a408952158ba20bc40f552138df204dc28547cd8fe622a43e652118df61c143c9520f89be047a906c4692417199c34d5209833e06741448787061d04963348288823f049400a811e80fb0234059407b80fa004403d52078ada1632902c6ff0e1e1e4a31fc5f3060a017c102463b8c7e164431d469f81e2046a34cc6990ef21a7a901c6170c7903c607880ef036d480612a91f8889f19cc22751ef87660a1a3b6c5730ce6114a3b5c76b0eea1db28e7c1df239d001e003800323dd1ff62b9844e8f831f043fe51eba3d61ffa8ffc8bf107920d63da8834a3fb22fc3ff51fb906e20fa8fcc0030c3208e28fbc74b0c7947d605980230235216e3dd885aa3e7001c00085e507e947c63db8896906f1edc41b51ef8c2e1042422c841117621623fdc7fb1182202a402c411108a20128f6c83d23d722fc44f4801900207da8f4c8c10ff50a0e1d98282908b1ef442248018ff6230440051e789ba478a8f2c8bf0ff1478e1e783e6900722ec40151e18f2a1e6431a51df81ea134c09151dd826204d401651db826604bc01643c3875a0f0a8ecc72f02be14fa8ebc69b0baa1a728eac0630409474e1c281cf0785474607982cca39f03cc35d82cca237446c8e782e705a6449288dc2e32235473e8e7911b85da0b6488d51cfa22e0b7c8a651cd8d0a1a1c8cb51cb8082048a8e4c4a90976427a8e3c1cb076d) (ReplayFast.packedGroup 6 0x4bee33491eea5f319cc8f752f78be64ad297ac65124154b162399206a56f216c417529b8ea64a5e454887e878b0eb41e2528f87ba20c43f452818f7e21f2937c1cf24bd495e0298055036d49360cc8890a493199c2285243816648fe00d8072a457173c970459d9126167290ac7950aaa15f2444c6690509206640c8888a41303fc36282ce8e43173c390428187660a02900c041247d471e00d924ca28f0f1c924428783b60a1a527c3b3253523460ed92b6919f0b9c94748a38062228a466d2ab2589232e2e49256918b0a7c52745358ace14d2461c033252d1cb6396922a900b021c40248c1874a4a021f0c3c707c122fe1e3926e8473186c11c48bb8f5e1a6a45ac1a1241122b601a9214910f00ec921487b806e451a413c03b24451fe63cf92008aff171c3fc441587961052208c5650afd0fc61e483f087ef0f241fb43a98796104217dc3a905f520761d291c6876f0e941db43dd878e0f721ecc3c707b112261e6848887e70f241f943f587920fd21fcc3c907f112161e68484891b0f342464487879a121a21fc56b087d1f9e41387e69033209c40c4813904e204a0ccc88703311f8644387e08fb3221c3ec400f903a003a3fbc81d0fed1f2640e87c890f321ec43c486d90f621b2428c87b10a1217643d885c915722b445548a9918a230a437c8c510dd223e466888e8f7f23343df485f919a217a423c8cd108d20564668814902323344084893915222d243bc8a910ed21ae454886a903722a440d4875917621d2426c8bb1099210645d8840900f22ec40348679182219a425c8c11095222e45f888a8f6722fc3d94855917e21523b9c8d10ee522464678772911f232c3b9459d911e1672446c88d0b39222e445859c8fd7224c2ce47e9912216720ccc7e903311f9e3f581988fcb1f9c0cc47bf8fca0662007c7bf001d1ece3d9800e8fbb07042b2857f10fe23143ee815302f2230c393875110fa233440a82e1066b0e9c19a4337874e0cda27bc56909ed13e62b484f8881f0f2c20744138796104a206c3cb0819122e1e6848a8afb15942be45798aca15e22bdc5650af5472626191c8a5ab072c96a52cf875e4b3a1f3c3cf07cd0f061d683c0878b075c1e252b583b64ad295dc3d525754a4e30d9292a4e31b14938521d878e487296dc1d10b1148660ef9218a46f0e9c91b525d8ade4972092c3b30249479e2ec91e6850b0ecc14244538ae6114a122c1dd048909260ee8248848f0774123453b8ade14ea20ec3d3083947460ef91d0889b15cc226444b8ae6112a228c57308a10c2e1d8830a861f0ec4187431187620c4224dc3d509350d4e1d78352869b0ebc1a6434b875e0d2a102c1db040908060ed8200840f076c103424b83ba092a164c1df05910b360ef82cc89470f54251449d87aa12720ffc1db03fd10161e884048a1f15c4287450d8ae21432285c5710a150c261d88308861b0ec418651d3875e474a168c1df05a10b2e0ef82ca859f077c167424d83ba0932203c3d1080d100e1e8840287ff0f441ff440187a21002250c3d50941141e2b885068a1315c428443bf875a0efa1dec3ad0779150e2b785428a7f15bc29f453d8ade14f22a0c56f0a81161e2b685868b0b15b42c2458b8ada162a95fc3d125b54ace1ea92b2a543077495045bb8b764afa942c1cf2509484e2b89212a2bf077c8af522f876248ba31fc1db0c7d4bce334869ca5e3038c02d8202a5df052445ec8810faf22f43eb428783fe08142fb8286a5db03d409152eb836a1e4a974c2830196030c03952e7806e0f7a972d28d07bd218e4438862a5c719a434b52e18d9e0f7c41888b6a5bf073c1e152dd8f9e22da140c793050206da96dc0630bfa101a96cc0cb018e00b21efc3c707bd4b5e2d6802104054b562b2879d0af9293e15082a3149d4aae95584ab098a130484452aba55612e425a908aa5574274266919e996f32dc9558a8b063a2e22955c327255532de5628cb7063e2e6a24fc3d5093d4b4e1d980c302494b4625c91a08fc7070444481790e53209c3f1453582ae1ca423e8534a59f1cc41a645818aca16021f3c03f07cd4b3633286630b794b2e2b281c10aa615f2964c057258f00f403952c5a122469c25691a2a58742b48d484b723794b061e3803702224a341ef449f8d8a03fc24f52bf8b5a0084102434f875e0d3a95ec05700e54aee07a84a0a57300640108072a56f4ac495ac05704094ace2b7857109354ac62fd85f70f254abe1ea80f5093d48ae3d0922a87831e941e052ad87aa127a955cac306362b12954c89b0f8f21ec3e352a7807a01e2952c3d10be2100a951c1db0be608021a8c3af06a14a86316809704950a261d98288a53f0eb40e783bca53b1714304529b850a4a66338866d0b790f6e1e383da878b1ec41e252978b8a0f7a94ac77f0eea1c7a402c3cb0c362014949c08704750f862e583e0906321ec418529181d200d417884b9242a1f3408847cf90f61f3a947c5d110aa22fc45886cea51b20cc3e8c81d0fa140ee81d9049096a40b2945c5a90b561cf28eac5fd23a94a263d28768a50f1ec40eb83c2a50b0e4c941c7a507854a063cb83b6a4ff074c1e1527d878e172c1ee521f8b9200c490f51f78b9247da93dd1fd0fd949e640487caa4ef499c3cf8792a4eb0f442b98571080d498e0ea92628b1b1ec42c652738e021c443c94239810e)) (q (ReplayFast.packedGroup 6 0x50ec12c81e6a88f0ec41d98200a88b0ebc1d883b305960b242d5801d040d510e1d783b11e06503471e5441875e0ec4721940d1e5950fe046824ca87b50ac1d883b30bc6179410380571aa950ee3fa8831117d4dce2f29372a8730ebc1d6907903ce0b7416c824f1b8a501c7645437875e0ecca1ac62d012e0932a19c03105be41e2a18c7b30fda07a2a17c5c726a641e20ccc5d105be07a205ec56b017a06623e6c0e705ba1f32a16c85d0fe950ae1d883b3285317f40318206a84f00d4172813f0f9950962d4801b040d508e2e681eb2442480aa10c5e507e1507e27d941d80b21012a0dc059244550660b5873f0739505e1d783b101fe1b1416851e7808a479aa0ac69d282710b434b5411875e0ecc9ff540f875e0ecc9a0540d8d760b2aa05c35b18e9502639f86e2a80f06241cb4b77808a2dda9fcd3f903d150162ec91e2a80707a4a00c7f510620f7258dcb1316220d7458d47cd82221f3483c53e98bca013c1fb53e7806a4dae08887cd03d14a462f2929c9bfb13ec9574deb8d6603b42444dd589b2374607a81209b072af455d85471581310e2ef84db07cd2dde2ef936a956b0ebc1d883ad156a37446ea82cb22be4e549f386bb1bd6360c6348b77188637f41279291064e4fa29fcc6cf27db224c3f94dd187620eb49f693f898870ec41d98ab518860ebc6338bdd046237449ffc08d04894fe61d88ab5075a31a45bb83b327f14ff627093fb808a478a9fcc29318852ad61d883ad06562ad29fbc5df07cd4fbe35486ce9bb31d841cc4ab5a7de0eb455a8dd8a7eb17641f352bb8d724aea55ad3f506360c7c55a53f5950a0c745bd53f387620eb419553f18efa0ec43c583ad06561c629f7d3e71baa0ec41d693ed85a64fa29f5c6dd07354fa61958dd8a7cf0ebc1d882cb272a1aec6c182f11bf949261d883b300ae07fa237c46f24914f961b788c0a7c74f8c9f28ce108b629629f2c45d08ae29429f1ca5b19c6116467d53e180724f7e1ec932f03cd4f760ee81db05091afe36186bea7b700d40f1447783aa11dc3d69206a7b31ddc3c38696a7af151c392879503824d1c1bd88128f7b01b43de81e8a7ab0134019806d0f720f6a9e9c1670e7614fa9e8c79f0dba1c6a05fc0bf018200b29e7c7a925b54f363d1858aa797054c3938334a7931ea42c453c7871e0f0a9e2c289266a1de48e9534386fa08c49a153c38aaa05ea9e0c21d204d1c864458720a77f1fdc3f553258aaa2ef294bc55526491d5694b8754a77b1eac92f532586d24c929ddc21d043e406291cc08d03ba48e29dcc54f0a9a34729dbcb03187615245844b038a8e155458153b5826e143a0a6c1c702992a062a38a80a5371c9494d40f981fa03e40db53b3807e01e29d8c48f0a0d4ebe009801b00f14eb65788b0505462d221dbc1c506de1e5c19183b6a7570ebc0ae81b6a75305741a853a78eea1cd439c91d70b794e9633980cf08a14e260969388a74702349cf53a1a6e60f729cfc62304914a0604682488fcb123c28541758aca145c09592810b0103560a983a7037a03540ba47df8fca1f5c0a340d58fbe1f6c3eb87bf01aa051a9cec04d03f14e2e339938aa73718ac12553998326051a993c105037605e23a9c7250ea50c26993817e825f04bc184539782b2045c0c580b107310bf609682fca72b03cc1645393826e1432409d2970ea10bf62b483a70dce0adc17e88130ee54e4625184eaa5371e5494d538fa5b20a229c6c3d507a614f29c5c0cf05114e2637382fca70f113c95092f8a70b007408d5381882e4e029c1c6cb021642b29c0c7750ef24dfe2a0937d834e1ff2464c8c902f54c960a98727264a05ea21fc43f081215029bdc8c90ea14de602080b28fbb15543ee5377834e15029bac5fd00c6101211ec38304794be606792f8a6e718249b8d1f110554d661d79358a6df00f492b802ca6db463c84184cd22dd4c660d380e2a5971cbc98c48bd8382146408388bd25954dae27091e2a6d303cc0905367a06a083c7f753658f62075c2c553638fc220929a2d32f07bd4ca63d1931e847b4ca411e83c30336067c9a253618f5e49fa19bc153066d056e0ac815b00590cde1b48336a507074c941535f82b2045c0c5535d8b0222f645e814ea6b71ddc3bf8768a6b31cd41a786bf8d7e1e4a9abc1cf26ab1ebc1e153538c124d468f887eea69f20944428580a69b016403a534b8c5609329a4c1bd268e1b961b486e4a68f15543ca8410a65308f43ba877906a2069c9945345a6521e041a8534382a60cde3938336a683188c123533f8bbe478a99ec7ad263d22a63d7869c904322a4410533b82be4c620a6c581117a053299cd1f111414cde3d19302a66b0a0c144866d04954cce2e9933180720f640f4932f8fee20ca3ecc3b70fb20532986c73b0a85192e32585bc911f194434c46e582a615540e0930c8cbb202444582bf0dca1974447532d8f5a4c0a163c73502c20b1c1a9532b81864ca611e91eea64f1f7c3eb8148a64b1d4c464c72911914c8e02b8202a5374a6c20853218be6080a98fc1d10b154c760af8540a637123c29d5319882e150298bc1670e76150298ac10702f14c4e0e08410a623030c8f7530f8ca61b843b1530da4d605ea985c0c325f54c2692a8410a60f054c0bd5305a4d61042981c1d508e6162a3ecc7d910494c0601d92ffa4ae01da97ec0c3047a) (ReplayFast.packedGroup 6 0x505c7c98ee5075e0ec41d681e903ce0bac12782cb1d9e0e5c350839902d6122439f810d1f76145c2b04e4d80723c2472681e89e1f130c25b8f7f0e123e4a726c3af07620b947264f0984120ea26d7c3af07620b2ca0b8daf1c86372c25a85b118ae361c01c83a9041209449ef4ee581ca517a76fc1e90fea3b4e418921c9c9b503474c4e43875e0ec4a064e119a9e38446cd4e258c7a1d3c778489789721a9c44b4e118752082401a94171dca35e412781e70fe6224c3fa87cf0fda21540748e1105e212e435392170da2122c2a78ef09c230ad4a214d7987520ecca088e0d04a235561388bd29a9f0ebc1d89394846b07cc11a888a9a8308240f44c57875e0ecca1f4ab5875e0ec49ca8ab5282e0ebc1d88d411b5e315c25a940d1b95315e01c83af07620ecc16482cb004616c41268c571b0d350655a80390752083c6a090790fea20c490e80390752083c83c9417075e0ec46a7940d1f25353e3fa8831096e0f7a6a0cab50072505c1d783b107660bc416482cb004616c435d824d1c623e4c25b8c57a68a15fa55ac2b5075e0ec455a939528860bc46cd4ab5a82e3b941e683a90bce083c1d783b107660b249ca82cb0046366c35085b1006a093483c8e0d0fda222c30c861b1dfa109c76c483b84e23832204c3af0766188ca1f43a9956a511462b8e1110760ea420485c7156a10b4a1d4c579c2210ac41dcab51076093ca1283a91c9a094441dc3a9156a353c20485c71c8620ec01881e70fda1fd43f788350f8e47c4712483b9aaa10242e39465156a3b4c01a8d7918ae20ec3fb81e5085e35026bcc3a9156a0ec41d98e651af2371402b94510b56081a769c4091c86171c0f387ef23e2356a721c3a9156a50ac7214e258bca013c303806b08b60fd26aac3a9156a3844712943704be355476986191c993b4e20483a9156a50ac99c8e429c9b51147004e2587522ad4a158e251c8751147214e2ba44218e2712c3a908122ad46aa825f2672185ca228e489aab2ad41d48d4fa88a39321d4c4090b8e38941d48d4f008610ac2128d550792179470881e70fda1fc43f7924523e238ac6b98f331ece185c901888b0e921acc7bc8f5b0bbe13548f14e2b9a9e389420485c71c22079c3f791f11aaa0ea4215842f1ab63dca6aac3a9084a10ac2178d4f1c4a10242e38ab528563c9c7878f090cfe185c31c88a70fee079c11292491aa9384610f84089ae7179433f86069ab717946b04d4f87520f5c7154d3f8bca18221d4ce25156a0ea469f8d5b2492353a6b0c6870c0d356e2048ab528563b4c2f285c7044a013c0f387ed0fea1fc43f788350f8e49148f883f500d6181c22d8edf085a35ca69fc3a91c4a10242e392330812171ca0043a9956a49247128f21156a093ca1284090b8e50ac1ee882923fe38446aa8d3f04b235e4213842d1ab63584043861b086a0ea2708c8330fee2ad412794251c4a10242e39465285608949b990791c22350412c94389e43518455a4e2b84be38aa712c03100722ad47129249085e353a62bcab5081200c4a1e8039000250ac2178ed3084e10b476c8c571dbd389655a9249006200e42048ab52856353c6aa8d79085610946b080071ab535ce20485c71dfa489c30c861728b9315e21a83f488132ad49249465156a50ac790878f03660ecc1d68d730062514c2048fc1085e109c2168d411dee114c7a48f6d117e10d462b8cc310661fdc14681ea8813519455a8409049e0964a364409a8ca35cca2984091dee297e45f88330fee00c48f94409a8ca297c55a942b1e4235cc02783d7085610947b68f49086a1024712808728de0ea2204cab5284a02ac204546f956a0ec41d9883f106e0fd42f18200a8a75194a2985cd085e3f02a36d4251c4947ce10e81e694bf186430b8e25286e3d22003c435000e47ec8f94409a8ca3bdc20484251e9110263c78ab5285606cc20484530efa519431886971dee3c846b9842b1eda1a1421a80d714bd4ce62e085e50cfe181c99c8638a8d70a741588c509c572ad4127942504a251842178e2aa8d31ae495654678bae136c8f1546587622ad41d992a2a28f1d248a354638efa1e2c38d54238e9e508aa30c24f04a25094706545f81d20ebc1d8941705a21aec7c9545d9c1a50dc76c545b80660f7c3dc806aa8b350040f35457845a515641591f125393ed67e684c71f6950961d783b10766091ca128244a8a7171c2e98ef6969f2d3c14c8b56a8a30ebc1d880f305a1513e06f92c6a89720bc354944991261b3aa20c039289207a29f8c04f00d91ef601a813f04421ef2736c4df0e3d35061d783ad288a350471e944b05b20b747818e9f1cda366a761c7611d853cb635c80f509b24ab2736c76103120e6a6a0c3af075a4fc46a082d905a6510479685db289e39b4761c26b07313ace25283de9d4b004400e81209cdb00e4a158ec31d4a39b43868eb726e60f7c25284a90dc61ae4759544f807250ac3b08ec31d4a39b475e870d1d6e12ec9b983de9e5b510401c942b1e5a3f1c2f293a0a8830ec41d6821f06563a3a6a0d445285639a4a208e5f289e08949248d40a89f513c01c944903cd513e1d783ad049e503c70082571bb238e29f8c6c927e1513612f81e6a8970b7c71e54498fde47c4948543b87620ecc71e8e65287607faa23d1f1247950eea2385a900720ebc1d9801b00ae09346a08e01044a))) (q (q (ReplayFast.packedGroup 6 0x1026397853a874717046b9935103cd0dfe2f2804f07e90cce17f82048663179c9ce42f785fe0b3215dc7d102210ace37c93b484e700e40f5423b81da0b641608c5703d508d695b83de83e308240f341e380720f6a041cab50106078c0f8823504760b6416e8d96846b174c01c84a51b1638e417586b083e3078c0418ab503e208d411d41f1894a0ebc1d686ad04763b0c0f8423b8ba600e425286b0846f097c0f54235846a362c1788e6883e307c46e282dd1cc907c62e9803907be20cc3fb81f11b16361c12c863683e30b7470082590575078e04184a5156a0ea41d783ad1c7a366c01a82dd01ce078c17b82f903e21ab4706823704763bf412c81eb0fea1f3c089816b04e64fac7814273806a2ad471e80e705ba1ab4706825903d61fd43e78113022206ec3f888070fe6224c3f688090c320d5469a83a907460ecc1d686a905821b44465833106661d0c1bf817b04e625ac3ed82090cba0aca11dc0e705ba0ea4135823b1e061aa41048b0e84770ebc1d68dd8846f0ebc1d685d10b9a3c0c7618efc83e338f41d48d9b03c6039c16e80351d3e07c471885910b26173477e84091c1a095c19793db058207bc4068803046d07c674f8e3d1b36039c16e80350fd5078e1d4820905ba00d40f88e9f0ff608ec0f147fb81ce1fae25287f50f9e044c0b98ef083e300d416e80e7075220ec3fd4083956a0ea404181f11c7a366c356803505ba039c70687eb1dd6312462782710ff5315e40487ec989f0ea4105820f1ce21c5477b47fb989e1fb40f485930b1e0afc3fd81f4989f47944048d4e989331247758ab51c7a0ea417a8e71189e1c347814c4f89963bc241dc6ad107531266278ab51c7a0b741d98c488fd72ad471e8d9b05ba0ecc3f58c49189f1ab45face0d04e20ea2587c0350ba22c3c0f447eb9b3612fc77841f181062ad40f846b187524d146a041f183e2319c0f886b10fd62fd426484c7097636fc6e587091b652fd60f886b10fd636e426184cd1f763ebc3848f988fd72fd46dc83a90bce083c2e98039098e12ec6e58db30e1a364417a82d303d21fb48f287ea97eb0ea410785d300720b7426484c3099a07a43f691e51f763e6438683a90bce3a2c17a87eb84e207d2358c6ad1b0e132471041f18d5a07c46c386ad1c020b7435887ea961f0ebc1d687f50fe61f3c449811328321b423f5c3b3075a31e4624828d17c91ac63568e0105ba174c01c8e048d5b0994a0841f18d5a0ea40f88d8b1cd20bc41d9827118911ab60f882350ba600e4356437f857e0b0417a833102f64d8c460423585be0b746e541f18ba600e41d783ad06fe07c46c583df10661fdc31b824f04b20e643b08dc483e3021c1d483b30d621fac16e80e7046a2c3c62485d300720f1c0f781f128612c3e1d783b1076632d4627823117e91fae1d783ad1d863992358c5d3007209641ef88330fee07ac16e82ba86ff0dfc2e980391c92369416e86b11e9e096463446b1875e0eb4761437f86fe109c6e28e650ba600e416e86ada68a09440f542358ba600e41e3824f04690dfe2e9803904b20dfc6c593450c6d0ae607682b88c6f174c01c83a903d6079c169820f1b221c2c6df437f84b2174c01c83c705760b7411ac1eb046a1fb215dc5d300720ea41ef88330fee07ac0f382e5041e38d43858e5e85731acc2454083956a020c71c8e9f1b2e00e42e982dd1c621fd4418837f1d920f8415d8d96817b02f4448423587520ebc1d883b318da31cc62482b904690dfe6cb80390ba638e416e8e310fda102470491fd075209441388239084e3aaa15dc4c91d7907ce1d483af076607cc0f887eb0f66185403f824c84ef0ebc1d68bdf17c20d6c57c4083956a2c3c0418d9a8477093c12b94111c19020e55a8e3d05b20ea41d783b301063b3c706408381ce00d416c94370812315c76c8efd0c2a16842d883cb0b9a38c43f687f7101208ec39f808284770ea41d986e31e061aa43a587eb057e07cc6264083806a0b6469a85cd04c638c43f687f30fe247f4404881b248a020c7068e1118ad05be0a0806c8107039c1d483a3065e186411b823b05820dfc1c082bb0c6e09e413b80830d5a1ac43cd816f05ee493272dc29d03ed38c66a083a89c0b093c634d34503d52c3e1d78b0f18d2362c16c8c73065e3c3a634c3af075a0bac6398c7906b20d6c5f280b1162d2c3e5878c679b16132472d463d8c3218f2587c3a9075e0ec41d682d91dbe3c3c26684c90986381417a8c6718d22c3c1ac80b117b9381674a85d3007238c473d826303d61fc49228e049d330d745f04e958812388273dcfcd1d2a1c347d14e058c2e3812718ce21286e3d5479e870d1cf5381674c8e311c0a1c3470f4e998c7a1cfc62b85a10b621b8c74c8fa9244e1c547e34f0f8ba600e46c394110812315c1278dc50c2a16842d881eb0fe249148fb863d2812372a76fc2d907520ebc1d98ecf865e09c462242758076506a139c3a9074609cc13a924c9c9b18c41364e118c2a18f2587c3af07620eb46338c6906b62c3a6d7c52f09151f063e088329a9f07d42cb82be956b0ad455a85d30ba2510a55acab51a9e38441d48daf1c9a3b3c10482f100723b7a767ce431f8d393601c83a91c9a0bc490e88330fee3502726c039282e0ea478783df105220cc41788550fa21fdc43b8e4d1c861c547d482091d9d3b9630c86389d9f) (ReplayFast.packedGroup 6 0x365c2138e291f8a18642e5888a967f341c77d80bb15b615847d084df1b8600dc2688f8d01d212943c6877b167e3d3421384211f8a3dc434a83e1105220d442a84890b2e36e41f88c358ada15c4677845719e12cfe6838efb01762b6c2b08fa109be370c01b8fb309a23e3407484a50a5e121c42d882f07b515867d98adb094a02ec2b785731d2620a442a8b3f0ac230d426c80411f1a13c47928dc5023530d653a8b3f0a2e3a4c41987d10a22341c56d85710ade370c27283d524e2398c56d80bb14ea15b42b78c35020a1b74655854f196530d60738d071df600dc56d84a51aed158653a8b3f0a2e3a4c417887710661f442888d071df62b6c25285710ade05ac2ad8561186a370c272803707aa49c47318dd981ce35de16e8112986b2b6c05d84d903123e34762852f0e9e376259fce93105221548ff8adb094a02ec6bb84d900823e3461a811b03122cfc2138f4d0a5e121c242800d0b36104a61ac0bb15b613647c684a501ca03cc73d4b3f9f8a1e0c3bd856d0ae23b143b4874f04c6349c61a80b1167d3a4e6838efb15b612940f14d778ade14446838adb09ca15c405d86b90946007453a8dc3028235dc01d92230ae215b47b88e018aea33ba683cadb017629d43c6877b09aa136c2708fb31f1a3e846e181411aee384479284f1084a10bc2158f4d0d2a3dc42978d0695b702ec56d8efb0bbe380405d8adb1df6177c53a8e931f4205041f38d769d272b6c77d80bb14ea4fdc6bb870d027e3a4a56dc0bb196a3e3456d84af1f6510e621c85770ee50fd602885eb07e939ee73186b309112b6e53a856d0ae214ac6728ce90a2e3e8255cc6a715b6485a05dcfcb0f061dec2b780bb1df639ec7d08fb31572133c7c68425085e3d347e287631d1714bc3a48cf895732ae473dc7890ef6144438b4cc98ade15cc21a852f166503ae24e92b3003a16ac93a40bb9f9603ac25280ba81d700e47e58cc90d4e03ac2e783df105e224c3668fb30a5e1d246eccf4d084e3f12664cfcb0b9e0f7c41788930ae215bc7c683d524e2398c35482df0d9d03ae7e585cf07be20bc44985710ade03ac7c683d524e2398c3548dd9197e370c17086ce997f134c63940eb81d63eca3a0c12b038e145c3ca83b7a5de15f2075cfcb0b9e0f7c41488550d4e122c0748dc301ca03ac19ac11f015a0482075cfcb08f60f5c27185cf07be1a9c41788930d9e14442e783df10522154353848b01d203ac53a848502560ae441782e71cf61d043a68ec514ea15b42b78cf5038e15540a487d30fae20544118335076e32fc5958385199139ee44985cf0d9939c641e83e09cd3185c42c885b108220bc209800307c1399602c92748177133425a80bb1b85397e29787491a35396e30b852f0819392624e92b31c7300542d191e29c43135465a4e118ae215cc6244e09a46220ba702c4571a3138069fd8dc29bb31dec3c487169b97135c6394da58b62128a15dc2bb10652cf62b6856f167a346c2a48d1c9b2f15bc2b98d83812e18b420e44f58d760b3a21dc4f509e610f421d924c957b006c0594ab99f422aae2b685710a5502ee6398f8c817302e405d87b294eb2aac53a8ad695573ecc2b6856f14ea25ac55c80b115552ae655e8d831d8a0de455c4d839f6615b42b78a7512d6360c55d82511c52062419c8dc305ba398a6c1c25f1f8a360c1288e289b07093c3118d4f811a092a55ecfb30ada15bc53a896b157a370c0c48d4e955715b42b78aab0a8e2ab26a7cfb314ea2aec7e582ed1d892af67d98a751f960bc455dc56d0ade360a53acfb31a9e370c55d8ab905ba398c6df8f8d0966365c53a83951b4a1b7455dca7502d6353c6e180350e7e3ecc7e585d109960bc408a87cf116e1b4a53acd4f1b863ecc2b6856f1b963f2c1788abd1576152453a4dcb9a9e370c7d98ab905ba398c6df8f8d09661b7453cc56d0ade29e26dfc5710ade31b26dccf251b3715c42b7857307fe10042d4801b0839353e6cb8fb31a9e15bc2b98db9023e12946df8761241e13642708fc51f423e3477d85cd09e200e41ef8f251052366c42a8dc58046007407992751cc616a415c841d0a5e3d326dfcdb91f661e0c3bd856f1f961d8c020842702363d3407a80f31f1a398c29782df157536e60c48d969b4b2a3c0f08aa69b2f1e0c3bd8ec50ece2ae46cb804105b2398c07986dd0241366e2b98571023600442004d978f061dec3b38ab91d8a0bac6e14adba5ba1b42560c7890e3125ae4b58ac115c215545714ac18a92153c5724a7995b22b6c2a48a7895733ecc2b6856f157a2aec2a3854515821b7455c4d9198da13aa5a1c64d08f12cfe59f85710ade2d0a6c5c42d0ec52d0e691854916852cfe2b8856f0a8e155459f4d87a51a0432690c51d10cf219c4154d078ada15c42b785731a3e348422b8d069a9f15c45674821885a3f12392c1cb0f3a1c942a3836f27ca20843a84d4180ae01e269ac0f5094531ce2b8856f18e532d635c92b298e703d424e4c6d87aa49c2633c2f3057d315e17881e8989f181c72d806a989301642004b378b8a087c9f04b0f8f464b6a540cb3d14fb151c59b4a7b88e24cf24b5ca7b150229f241dc4d507cd20363d3871e900f039c35482e1022249e41604803a6e2181a3fdc22b24791fae3d493028fb70cb4125474380a207da358c2df05e23f5232ec7490d9918de244800b07ed)) (q (ReplayFast.packedGroup 6 0x382c54e8be717d61d343a047218b8e37747578ea3041e186c3904e0b85da095c5f74c998f061dec70e80410d4e046c0908189094a388c3b38e0b05da1d342138e17079615bc2b986d1195e3264458840b111539ee046824b06721dec0d182ff07860caa649c78d036a0a220fac77301021dec3c48c9303ea39ec74682d305c6397476080f3031239b48e54e7b885e3bd401c8ec51f1217a42e3870d1f3a12a41ef882b23e2223474941f5992602042e387731e06109c0fa8f0f1dba00e425783df105647c42138b3f111a3a520fac0810b8e3b143bd87891dd200e41ee882923ca3d2438f80410bb602043c687830ef606ac0fa8761031209ac1cf811b01e60d4c21686231cf507d6762878303563ad416c8e5307da473c1a882f305fe188c134808d1bda09242f3820f04de07d27a4cec509be1c3474182d305c6394c75a8f3381e63c860c491ca9e1f10b42978f030102171c2b685710ade15cc7908f0f19ea33b466f8f33257e100470880471e923bbc7b28d6d08b20894a2d4f498aea145c7718de91aca083c9ea4f338a5e3c6c27885751e253c6e7b28d351e353c9e0208783035603cc1f6802d011a3c9692783509e1f12bc7874f219e061dcc2b6856f0ae6137c6738cf519be12bc2a88ee319f2115c3268cf69e071dcc2ed93fc99271dcc0408f031d8a109c2178edd1dd23bd42978c93084e3b7453a85c70ae215cc2168ee3086a3b5c95f8de1041e182444e87f703d200c47088d529e1f129c7774c938ade15cc6494d119a0215446884f038102087c77b4efb8a5e34d277bc5c71dbf00e4a014ec589b231ca6b0c05727651dce0408d370b8e1dcc6e4842f1b3e00e41ee882b23e210b46d6888d8b8e087c6b047738102171c76f87731b9e22346d48d97084a36246cf82591b7a00e48a3488d9dbe1dcc6e78ec5010234dc2e383cb0fd220c44468dad0856367c778c03907b9223676f8d371b9e3b141e5888d248a19fc31a87491b791dce76f87729dd715bc2b9808f08393b7e30b86191b52365c6c4477381023b7c6d88cb509aa12946cf825f0b8e1dcc1ec4edf8c6202043c6877b0ade3b7c6cf8dbd084a36a4297842b0d2a36b433f8cf69dbf171c01c83dd10661fdc10f944c9d8b15c42b786a70d5236c46368d8e9d8715cc7c88f5f1e763c5c33f8ebd886a338a755cf530a5e3e4274ac42d1e6d3a4e2168f6a9cf71a7432c4773a45a20b2394c7290ee5398e01181229c9315c42b985e70bca366a451c04d114530e661c8b069c5315b42b7854f160630da6e2c64d074130e62b6856f187a152461c4dc381e6046a0fbc5e7009a08640fb48018b8e20026dcc5710ae6013c0268d9b9e564afc6fd4d858c46092a6bbc2f51bc134de2b885730bce17946c292bf1b4534d62b78573086a337a687c5710ade341e2678e4899e313745554b3f8ae215cc2f385e51bce4afc78646378b36165431b4adb8b8a08943044a758ae215cc2f385e51123378495f8ed690cb138c09048638ae215cc6f892bf1e35208611293f08fcf00f46a046838ae215cc6ff92bf1e6119e62b8856f1a6917a62b885730bce17946f992bf1e3d158625784a715563bba27cc6230cb113ce2b68ce88873177c9fd43ef8a5e0ae21f6c6bb04e703cc16740bb85fe473a05cc5d304e5020656d80bb0ac23e847d984d11f1a02047b884211e9a14bc0408f7108423d346838efb01762b6c2b08fa109be370c01b84a507b620a442a91ff14ea2cfc09584d11f1a03a41e38d370ada158c2b7848b0b361aac1f780b9082602141f684f910ca33d40e387e687db2b6c25280bb0ac23e842688f8d1a0e3bec26f8dc3006e3ecc1ed882910aa03a424583c710662cfc1f783ed001e1abc2c9859b01023dc453a8d370ac602144108437905a49144178877086e156c2ac81bb0e8e10ea21bc1c723c210ea1f7cadb094a02ec2b08fa109a23e346838efb09be370c01b83db10522154074848b0b3602047b891ff081a10847a640819a0e3bec05d8adb0ac23e8426f8dc3006e3ecc25283db105221548ff84d11f1a03a421b80811e9a14bc21a848b0b361032040cd071df602ec56d85611f42137c6e180371f6612941ed84371056212c4148855106629d459f812b09a23e3407483c71a6e158c6cb8e29087213cc2cb83ef07d6122c007853301021f9c0e381c308c113ce21c8d071df615bc213878d08aa1dec34a8adb017615847d084d11f1a2cfc26f8dc3006e3ecc25283db105e21dc4148a75025603a41e38d370ada158c2b98cf109e6156c68681bb02da02e43f344f38ade15cc67b845719bd10e66838efb0ade109c7e285cb1b2e38a430c878d08aa1dec34a8adb017615847d084d11f1a2cfc26f8dc3006e3ecc25283db086e13cc415884b105e21dc414885501d20f1c69b85630ae617a4678888b0d5e1a0c2bb84390ee619e468746838ada158c2b785591a521d1c33c87728bd313cc2cb85e907d6122c29887730aee1a0c22f443795b602ec2b08fa11f6613447c68f25086e14bc6cd8f4c886f3c944178877105221548ff8a75167e04ac6838efb01762b6c2b08fa109be370c01b8fb309a23e3407483c7094a34dc2b1848b0b361abc35584f910ca218c6cd8f4d081a104c05c8437010a22443f385770376156a678cb3f15b602ec2b08fa11f6613447c68d071df60f1c29784831e9a) (ReplayFast.packedGroup 6 0x17a469b4a758d060bc401a8de30b86087c0f487f31126358476b84cd0d9d1f6e6f185c310521f6c01a8d611dae13341ef47db91621fb46f185c3020216ac2cf86010ee6087c01e860303d200e476b86cf094a478a301c2df05ce34dc59f82ff23a104060808d370c062cfc732806d0c02171c11187db05ce1a0c53a8ed700724e823edc1011a6e180c732877b0f1218043ed8ed70e3229d63bd87891cf61c7a3edc1011a6e180c59f82231ded04067328de300ae06c43c482b502020c3410245e99b2e3c341e582b5011a17a4132880911160b0430a87da8bd302346cb8f0d07961e0c0d58ea9069e09740f287ed1116185430b824b04d23caa080ce651bc64ad40808de300ae15c42b785c705ba00d410f81e90fda20247a786a10d663a4c251801500f116662e3821f111a4d440f441019bc61804080406d8c02178c2f385e50b3238747328de300da04063f3877280db179c2f285991c3a01b42f18de305ba0b9469b8101167d166611285e70bca17a469b8be7167e33c4787806d0b1e180416e82df0ee616643418e4916ee29d412f93e097cf0b4c03645e999e214443bd87890c0217a438f47c7803a0b322f4ccf10a221dec3c486010e2e17a403686bb05d6179c2f285e317ce19763c681b51bc63aa417f82cd0596007419c91ef040d17a62f285e70bc618043b985990bd21a0c8e782ff0f8d17a60188e4919e23c3c2c7859704be079c3f988930cba17a2678c06d0bca179c2f186011a0e1a0c678877300820b7c1768d3701e6046c0c48be71d5133c62f285e71a0e33c43414d378ae215cc7594d078bca179c431870d0bca179c431806d036215c43c485730c022cfc68386831c161dcc26f82d31a6e4afc1878f67a39e375a705c5e50bce2cfc172806c9a6f01b42f286010ee60b4c1718e471e663aa2683c2e700d933c6178806d8bca179c2f1860100da218c69b8a7517ce378c6b08e1d1a0e33c43b94d078bca179c705868300da218c69b8a750b1e165c2b8856f005e3c943f988931ece341c7494f6789721b3a705c5e50bce01b4431870d1c153c9611281e89a6f17942f38d371e4a129426684b71eb71a0c65a8e929e4b382c2f285e700da218c792870d0d053d3e17982ff1c8e039c15f4f259a6e00dc2c7859725c134de2f285e700da218c705858f0b2e18043b98cbf0e1a00e47498683096a4b82649d3ed03d101b62f285e700da1a0c633c5111925180e7088de30203015c199406d9e1e17942f3858f0b2e178c2b8856f00da3a4c1ea92711d8a32d426a86b91a6e29d4251803701ca00741ef92c124ea20a40a08de31ab2391c4048c6680db3c3c70585e50bce178c2b685710c02180c03681010ee6138464f85171935040623d81b10356040c0a08e1d1c22378c95a82ff02023c92036c6031e1e3d3c03647c797ce378a036c5e70bca38742ef8f0f0b1e1804018822503d21fd43e787c700da002c7a693fd0ee53d3e70585e50bce165c2f186011c22378c95a805706660bcc72380ed057e203c3e78f4d0ee6138496480a9023d3d3601a811098cf319c95a4f25879e1e340da81411c3a384401f8de303b6015c991802d011a47ba6e9cea9257e3772301cf2514ea11ec78785111c16163c2cb85950ada18042f484e50206166472480392662374c3018829105a215492286dd0c6a2aec64585470a2e1212792cc851e1f17942f38f251e1e1a0a792c4bd0bd13c3e25285e50bce32d474984a70bd13c0e01c92e09d67391c95f8dd69c17382c74ac7890c021dec38f4e938ae215cc6f692bf1e2d39ee26d877b0f124fdc38c4e0b9c1634dc01a85e70bca2cfc111858f03d21fd4418858f0ef615b42b887890c0214ac38c84a509b60f7c53a4e1d8ae215cc6ac92bf1a79382e2b685711932137c2954dd38b1e0f7264cc60115831dec5604c938d921dec3c486010e2d2f9e2b8857307fd2cfe2b885731cf24afc6ed485d8ada15bc5af8b610a922b9a3f4c2252865166639081f50ee602042f185990b1e179c2f28683084e2cfc3f48de31bae49d4023801b00b22f9c69e803128661fb43fa87c7106201ac069885d1ba6021c3d980ed1bda372c6398eb314e9217602087830356188c134824b00fa06241a747e9810217943c6877b0ae215cc95f8e4705be087c216869d1e261a1c5c1472181021c842f381f50bca1a0c2cb85e30ee603cc02087e9249e171c079878303560d449ca82ff1bc6374c6ee927504ae0bb402c8be703ca1fcc4498121094a1b3a3f4c0410102179c2f286830b32178c2e380f30c46324c134808d1bc6092c93a833900b237745f38d3d05da00c40f487f510620484252842f118629d2390c0810b8e1dcc0798dbf03ea1e340da87211f2e01042138f59193237fc107811b024206242528fbf0a5e1fa4134828927451fa67688dbf1f2e0f343c181ab1c660d4430d8257059e1a8444587e90fda21740f380050915326602080f30f0606ac17f8c931e4a4e52390c77301e61e340da872105fe47449ca85ab19320ce48f782070022493a64cc77305fe4e543c181ab06a2324e17f91d10b6209a473d47c3a3ca1f0a5f3c20f044a34f2390c77301e60c4c6498041023602c46df877301e602042e381f5274632640798dbf0f061dec0d58041084e046c0c483510ece0b3c350842f17ce3ad41e6872097cf15b42b882ed04ae)))) (q (q (q (ReplayFast.packedGroup 6 0x33c4445443b8c0202141fb8df10ee632fc6f68171086e1c346ed82230f1a1dec2b78425085610bc6f38de90d2a37cc6fd852f0cfe2f0a21bcdff096237ca0b8c3f71be218040428773197e37b42e380bb079201b40b88dff0d4e10dc21d8de100720f7c4148855111637cc30a8cf11dd637ec6f3872107de375a21dcdff197e37b43c1877b0ade1374212842f1bce37cc6fd87631cbd10de64c817187ee37c430080850ee604342e3870d1bb6088c0b893311bc105c6300808507ee37c43b9870d1bb6088c26f878d0ef610ac2178de90d2a37ec33f8bba821b01040868dff05be0bb46eb8ddd01e6493a086c1b10f121c346ed830f05a63d9a042cdf3020202ec32e8de1007217141ef882d248a20cc3e8882910aa47fc2418ded0d0634cc2b187911bce14bc243848b0b361abc209840d010a10d46f4842d1bf610dc0868171087619f43a386348f23040432e8de1007217141ef882b23e201b421084271bd237ec33f86048cbb10ac2418ded1be602ec6f48efb084a379a31bc4350a5e337a241c10107ee37c46878de10b8a00e46878de10ae215bc1ea92711bae120c2688dff05c21aa497044839a1e37842b8856f07aa49c46eb8cb5256637fc35082e125c10fde05d877b0ae21e24300851107ee378431b8101090634f40a08acd159e13c46f684d50e2d18de2b885730ee6372c2128ded1bce13c466e8435085637a21fbc0bb0a2201b43bd87890c02171401c865d0ee60fdc6f68c7309b21c5a1fbc3c90ae213c425489b3136a0f7c414883510aa18dc1fb888b008e1a9c3598dff1e4e375a32ec65d1be51a0e2b8856f01d2039c6f68c6d1bad197601c80bb0b8a04041ef8829106a01b42b685710ade19746768cef07ee1524023804f165234f405680a900e9197601c80bb0b8a04041ef88330fa215b42b8856f09e237b41ea92711bae039c6ec865d05ba4b0232ec517020a322a2f4c00107bd120e05d8c671bfe10946f385710ade177c6f9883b0d0637b220fc791036a0bc417582e505ba107c6ff8ed11d3a39ac02b82ff066616ac5f3441f85ca107c621870d1ce9107e16e82e505d617a420f8de11d4639d472086bb0905107e3bd87890c021c7c2ef803f23c602ec16e82eb0ae215bc2b984d50cba1aec20f8ddd1d823ad402b82ff066613c416685a900461074757821f0a5e2efa20fc6bb09aa02ec20f84831bd9107e2b8856f09e2120c6f987bd083e33b42978de68f7b37cc2b685711c0237a2241c78d036a015c241465d9cba394c278865d084a392a32ec5710ade1972341c4f10cbb14bc67645e985ba0b94175878d036a3a246f88ebb1cb2015c35d848385fe07fc165833923dd04062528aab094a040465a84831f7e13147ce4483899612fc7d64101820210e625f84b31f0504067c484ad1f3903ae2b8856f01d502ee08086830176387401885c700da180424184390bd23c943f482f105ce34dc3908b3e8bd302ec70e82250b8e01b49a944838062171c3fd825f113a1fdc40044398ae215cc6cd41019a0e3a4c1e680bb1c3a00c411285c700da18040808773087207d424184e11122230c419882b0f921fdc8f888010c0e1fec1548db900d5120e300878d0ef6040405d8e1d044a10e40fa86970ae215cc24192bf1e561a0467544838c021e343bd86971bf61a045dd4101890612940808ca8890702ec70e82250f7a509c59f870d0176387411287bd284e2cfc6838e93079a00c42e3806d0ae215bc2b9886302821f349b58d3705d61aec2f492bf15262a3454884830c1222544458615081632b22f4c5e9017638740188de30cba0bfc2d482cb1dd60cb419c8f0d1c2a15fc128927b2525341e05d8e1d006208942b8856f0c020f549388d371a0e1a0c65a8ec5094a13443b987cd0282218a683c5710ade0f549388d371a0e374c25284cd093a4acc71c88909ba702ec70e822528661fcc44982df0d52171c3674d078176387411285710ade0f549388d3728661fcc44982df0d52171c21c86ce99e3185430b8cad9dd6379a448c5710ae6224253ac18901e6048a21cc6010ee615c42b984a518e63a4c53a92bf08723b5c2578f1e887318043b984a518e63a4c2b9857114ea4afc21c868309623c7a53ac6010ee612946398e9314ea1a0c2558ca99556218a53ac6010ee612946398e93008229d46f084af1be529d6252933e8fb7134465a47bd81d2039c3ed8e930d8a34da2f4c5710ae6374a1e5c2250b8e0b94a13800b0f79040625284c5095a3d6a05dce1101763c4c06f8e1101763c4c2b6857308f2384405d8f130f1a1dec3009412817738446788ea90d0e1dec22a86010f1a1a746f185e9020216a403685c7043e09747758f0d01761dcc01a82eb14e902ee1e585710ade15cc7628e930176325c6548cad03ca102c24193be81770b641718d3701762cfa678ce110d0e1dec22a86010f1a1a742f481010b5215bc10f8cf10ee63b147758e931e3e3c342978bc299e338446f18057020216ac3c881b5006a29d416e82e51a6e2cfc17f8be785960ce41434a7580da16623edc5710ade039407484a31d25180e0c493788bd304042d686830c0638442f446038ae215bc35386a91d2649c469b45e99bc6015c34185c3020216bc2d685ab0b5201b430087db14ea1dcc10f803d0cf2180c7758e931e1a0f34445861b1c2a023401680e501e6) (ReplayFast.packedGroup 6 0x1ee27b9c05925492e7e15282a1173d3b4e3dd88be97872f0c51382ad14091ee603587b9117d22ae072811a9107030c141480f910622ac34442c1865a0b04769880e9ee31de43c387189edb0de46664bff97c630041b78c1a97f32fe41b7835717fd2fe65fc836318191f0e019804d03ee1f0c0354f678ce63262401c80307b9313e2f38c4e9e9316842cf8f489de3070477847c785fe1f1c1994f5b855a3002605c2ab1815313e0198db9009a20a4419882b23ca1f248f88c4e9e9f0a743034f4984fa080c00d82489e671e043bc87689e4f0a5c60c4f258b46167c17f8333003a0b4211dc6b304753c6e29493c89e1f071c9ae4efb8f024e9a0bac1c702e93bde13291c6912f0bbc44b4ef18a8e4a6a762c5d327c11f3601a87cc845b08b4a134ec383824f0a75dc55727051f761b187dc91a349244684dd39bba374a6b9c4c11ae532962f68ca49043174c41047bd8a921ef2759c5c71e49120e01a84829c5305ac7144437896610da754c5c525cd3a562e592029d2717049294e7b8a924ee2732c5d31de1397e3d7925e900300c4400433184320cc2724c369279538e62698dfc9c1707049a348c3878e230a40ec79d103926ce23389b29c0309a49d14df789b24aea6f8c529279d11be062846e9bd715bc8ec4085810a37da491c25d04a243fa1aecdeb06ba266c1ad892286bb0d741ba890e9bd7263c4d583691221379e12e825121f5377614a828f124d37666ec828d0526249a6ecc935051625526e9c8d70516236a6dcc5c5117d1d1e25c87469b5f086c9dd4d9b89860f7a6b9c5cf07bd34de046826500a6015c8e38d35a66a0912699c0f10245342e01e81209a0f1be49c94cf1839e4f1a672c08d011247ba65fc48f197d295e67a8a5708b2337a65fc15f0a7d32b63c387810d8e4b32654c6250839329630e85d50b7932662fa840298d31e3c3c38571026a1434633c05d036d30d64f8851914a52f9e17582d920d52f0e1588c00977f2efc16e82f1225d2efe84d82df20d12cfe59f82df05ba424a59fd06705e244aa568cad1227e0bc48364ad185be0b748584ab98d7e0b3a47ec573018a06da47dc8fb11fa16f2555c87510b12a4e28c855321452a4623e854d213d2a361c89282950319ac2de49b3882e22769c0858b0336067c2a088918f021ff241dc1d70f621622410c03918d11fee3bc87810ec51f6e3c6877b08ea1a6a3dec155038205ea3a3c03505e22ae2240cf591b2e38ca1f4c6a9057d04362b6856f19ea2cac2aa8cf88203040471080bb021a10943c6877b0ae215cc300842f08561a541f48f6b1f123d1c7dc867f086a13c468543e989021e343bd86010d2a0fa42b885731d8613c42978cdd186a3cda240c5710ade12042788cec89031e343bd86010d2a15b42b78f911ebe19fc2ba8d28821b04340808f9d084a3d047108f830a5e02ec1f484251e8210ac78d443781d236ba080c10d01760f2403686010202171421b877303ea3b143a384811f4e3e0c72c80390d664a3c30a86171dd63d02240c7470c0210dc3b98ec503ea04043008773090202ec04287e70b8a00e41ee8829106621543e487bd104235a46a284f11bd512062e280bb010a15b42b887e70902226c418803907be146428a8cee8903171403692910c0a1a0424047bd895212ec7c447918312023413293788e8f180421b8773021a02148e782ff1d291c8610f92908d5f03a40738e528d0715c42b7843b8d72128a21bc43b0201107e672851719d105c635d82f6820304342b6856f1dde05c4080841f1aa605045668ad115a61b7456b85471de9107e2b8856f083e3ba435c84a3002a3504042441f82e2107c05d810d1dde13c42b88c8682e3043477780bb0c021dcc7628ee909e23bd42b685710ade33bc67685750a5e3b8c2108edc821b043423f81711e0202ec2138edd085a3b8c3ed8ee91a6a14bc77a4171821a11fc2e387db1dd2087c04280bb079201b421b8ee302e20404074803504be079c3f686831c1e108476e80870f66011c02788271aa51a0e01a87db1dd2097c0f387f50f9e1fb46cb8edd0c2e222c35086b31c8200d43ed8ee901d21a0c75182eb022605cc77a46838672099416582ff1cea0b945a84437821a11fc10f80bb0c021a0c3b9870d1cea10dc0038edd1b2e3bac707861504b24ce221bc5c71ae622743fb83a320f2096413182d31c1e3a8c21b8e408d0702ec10f803504be0e8a33ed3fb0ee519765408b38890308946be447f89b62aaa0b8c60102e21dca21bc33907d9043605d87db021a10dc0808037090211fa241c2e503d112062e283df105647c403682290c0e356c3408f5f085a3e4223fc10d0fb61c3474144378b8a18043b98cbf0e1a3a0c7a482232881043605d8601021a10ec3b981f50e1a137c74b8223086e0b4c1718e671e663b3221dc21f006e171408083df105647c40368608886f1714a20410d8e1a04321fbc88b0c2a3baa086c21f0b8a01b4300810d02e21dcc01b83df288e20aa0b8c4df1555043605d8601094a04042578773008200e40868e8d05a60b8c72e8a751d81043625785c5079201b40868171111615c42b7847f090232920b8c82907b9043630a86171dd63d1a042c0bb079201b40d887890c020fdc6f880850ee632fc2e38ded021a05c421b870d1bb60c3c11191cf1bae1acc21d8de1007207d40f48dfb0fda)) (q (ReplayFast.packedGroup 6 0xe4c5ac8297043a086c3c0930f029e2bdc5eb8bd50f3222f454d414f83f61e043bc930f028e029404d815903a60f0c1c383931f962d6410e821f0f1e1e3406193351a663c94918814e8dc3115c55288bd1839053e3c08779261e18fc5f287630bae053c7ef463f83a61e043bc909308561d8c2eb9047205e13247ef41fb96b20a5c5e9814702b22d64054877903a60f0c1aa821d0412087c3c081fb032a424c22a8421031a1ca461f8c3b0f3207042a493050f790656052877903a60f0c9188fca831b1de40e983c3073e030c05283551f96167c3c0909308561084370818d0e5230dc2a790471fe6175c31f819506760bc416f90fb1fa91ca65b985408dc32fac2aa81c1208e40b49b185d7104213340ca41fb828e05645ac80a90ef2074c1e1839f0ce602947e5821d0412087c57c93ad16122bfc22b9231031b1de40e983c31f96167c3c090930842063431f854116063fca0c6c33b02ce2c0c82390090bae0b7c0ca417f83a61de47e580c30c7e4f120acc1470dc22d640a38c19043a086c1568fa1181206347ce81fb018616942cf878f0f1a073404c80a303060e340db815902fd06361568fa10ce6300c22b8f33181a02a40c68afa8dc31de4981443f8f021de42a987630dc230aa0fdcafb0f321e043bc930f180a22f48ec418d831a0dec9384195a092037c8db418d9c1621fc934887d108e1e0432d8ec30f7a06540a8843f180d05fe9a3933482fb05f40c6817e831f15943948ec282b31e3c3c691db275606dc99a815903f600b20a7c2dd2015052e0a7818f0295288e0c9817894373f145c1414797861de40a383bf078a497c91f81b9039e3ecc50d821b043a4eec80d8fd70bae176412f901d20220bc47b34a1b9f660d545ec8673178616849368b8316c62ed450d8bc5152e2bcc12f825108b204149b1905f249e2f220a3cbd91786302c7d98c4f043e082410e81470bae28949ae81e114462c1c5cf8a2f155d28962eb821d0412087c7d982a3055e288451289fb173e4784517c1051fbd28962eb8a238772167c0c1863f173e3fd231fc7810f1a1de43c3923d0501051e627821d0412087c5ec8c0b17863ecc31f935d03c2288c5838a2f037a0c4c1948bf7173e2abc0948105028e3f8c3e982df10220bea511cfb30b46060c1c283b906520b2c5cf86b1144918fe627821d0412087c6058bd91786168c15182af20aa27ec51083b91f66288c5cf91e1020a3f8c7ef8fd30d620cec31f505597b22f0c1c28a22944b413431f8ff8944728945108fb30652288c1658b9f056e1ac48064c4f98162f0c7d991150bae177c9368b8316c6097c128925515e62f642df8b9f152e0414857908f1fc2417c6278f4920a949562d083851a9e49e482f511598163ecc2d0926d17062d8c12f825126d60bc416e911524aa45029b5d0b320be0b7c6a7833920dd4d8e2aa8e0b24d605fa605cbd917860ca4605535d97da0a845224fc596a20aa45044c0b8ef20f0c0cf819b0b46167c3c08c0b0022004c00a8205059a3f12936d26d16b13f161a793349ecf133441049fb9ece0a8c4fd4f6793f20aa45734bd994723f145b18a2f052a2f62605c78f0ef20f0c96f819f00fa02cc141801b050d2f0e4628bc316c6302c51747dd8f2a1f72658d29b00c63d9a64bcc97148a1164658523f8076497c7e5923f110d4d4e15482a31429284e50d8a13269f115c50c534780be08129a2d0c72033406410a8fe8a18f08ac10990c68fb307143ec533d8116494a99ccd4f070a01f2974d20906214b9e5be8d37951604145764b9f80764af469b4a3994720aa414882a3140d23165cf88c5054e0aa450752e1807648c606183b924614b7606180dd007648c66a092308a031404153829105462db296ac73f0da14b169608bad0516317a960c29105462dba95dd265251f49ec94752b385462e6a954c16706a54a6e0318202a51f2eb4946c29f199548f602f923ca4f70a8c1538b9a8c7f1e043c687790f0e18fc14052798dbe2a5c0848bbaa4db0aa4508524f870e353a8e3c0c7238d49265dd82a114c9483e02687b89867069c907828296e7059c0af839e94732dcc50d828b14712dce14782a116e51406665828d18bd101e6198501080d31a652d82a117592e7e5cf88c51435101e339878f0f1a101c936801b249d30ce3398c688a0319cc3c7878d0a02326400d80cb24910bf617e8c329a6f1e3c3c6803b00e634dc974527580ae01541884abd80222af2938cb51055a2f82931c32316ad495619c8d4ea4a7060c0594fb380823eca54dca9b052e2a0a849c5a10b3e424a927c06124934cd4925828298d332641ff801b019631a499a833f050548c603c878f0f1a006c92b9231110548f61828204a467072c83444438886018c2015231867e4cd2916cb59055e28a2913cf5b16b141e60ea85a10b3e498c83c522181ae516a90bc1d52589483e19f8093266947de19f824aa3c327ac1578a82a3b32a0c1568aa09f8b3f1451451c7811a0a0a8a3d2ef0b0144ae0c4811ea1f71e3c3c681890d3d424e932907981c6031433a506da5aa495440e50698f3a4d3c40e5067a55201aa7e6c52908f13f2e0e9925e9f8f013c3dc4fc5853a2f4a7e0c46b01c53ece0c491f49f5f008c0594fa197a60a6c6004309820a06ec1844f9d81520e827c6c0f909453de60848b0093f70abc4fd47b98066) (ReplayFast.packedGroup 6 0xca47a44bcd8d322f2c5ea8bcd025219345ed83b78f2a0eda60ec17f1839288e10e8fee918317b43094825843a3fc23dfc1550f7d208e08381c506ea155c4608823104a1f5c3f08a22973f2e7c60c510b86da242a883c3d3079e193421850fb861a0c2c0998202a1c71e043bc908ea1731e5408285550af941e60d680e2858b1e043c382c520f20c426aad1111aaa438a857c36d14411b6632686d8a14b1244285509382be4972847c64d0ec50ede0e38519021215441db4b9f82fe2e7a83cc1a506a51b663c087790db21d8a82ac0410235414e30e8658a093189c94050358f021de43b3457d837615f4440887f0fae49a4511ca2302912a063378a80a05f3de457c85bc95f70dec57d502da14e1a048524f798a4a3de2808c6d70e353de62488aff8a16141c09a840295f30f541e8850694e7077c1ea86c50b79258628b8c1291eb305c22b8c0e91e723cc47a85bc92bf257c4b085bc8dc308740fd4407807601e20bfc6691832489c80882b50ef219a433881470f0e05fc30989592532101c60b85290dae1c5a203c14720220ad44ac92990ce21de43398c0f16b219a460c8aa30c2605fc7e583130f0e1e6422b83290dae2fcc38b81290a2208740a642b583ba076c441417f82fe1de480881d307863f2c0a386690cda19c43c38b590c262a8c4ac895718222f8c20385bd021208741948bf302961b8438b85150d72141c609414b82520c4c3c087870a221c34293814b18261f4c37382b491a32be454e8aa7021629ca0bfc77920223f2c189866916b22a8c60c8c1718222f8c3cc851902fe042410e8f0e90bf477428646e18ef23f2c19487810f1a08747bc88d109ef087c816417f8f321de47e583130186074c338867302fd0ad6408885f056905fe22a845701c605fc03386e115fd0ad627b938908f60ad4363502d84124382808c66918063062804d011051a4022808cc51051e2922805c64918a9402651a82a518a123f628688fd0a0d3f56048824898ab11d434c4b759faa2dd4146828b17412dd662a829f16e93f565ed8b65052630327e3c10915dd3f1660d828b175d3e7612f8f9c9f43071c0948a1e9f3b09448854c2b98560a7c1458c5098572dbc1468b9a96db094412f910e828f051c615861116d93de610f90409ecf087c1048ff49e932d64600829317a530ae6158475028d3c9699192f09de309447ff4c0b820a302a5b6c6490d312d3e23886989467008c00e80d0943f4bbc2bd4a0f969e283c50f829f051628ca50fca270526287a507cb4f140a281c1468a0e969f2d3c15082ab052a2f425a7cb4f054a0a3c5b64c4f946a0a2c5084c2b828e19a46158c4f05420a2c51a4c4f9856051c6278a10996311c4650c1d72799313e334828f16dd30765ac8c1d145130ae5ac8a29028e19a460ec29517a5302e1bd936297fb2ff4150828b14612ff6504828f16cd2f965108b51052a2f2a096c12d09ed1d562aa8e0b06f61d525e4d1c72669280e5018af294df2f241508a6e96332ff45f28b1897fb04140838ca097cb042459d4af997ca3de457c4be5820a041c5f247e38fc610425fbc7790f0e2c1e194871894072c1c1508a0294db29b41508c3c953749ac2be4147828e2ff46348c18880f32c42034675a6ba286a0a3ca25028e1de40e983c30b42167c5fb8a9b0ce92ff65fe8c03a45a0a8c9364bfd828e1de451281d307862e7c54dd2dd15352fde06281d308d6424c01d842700f201642264b9fa5822d6414b8bd296071e644644aa585be402a54dc1d3085a424a512ca25251e3062517c55506ea41b2512ca25054e489a512d2b3244d23f609884a0919304a40a6487d843e21f245ec1a50621229e0e08365260d058e2a0853b02c64ab243ec21d2069211e1b592328fb31e74984881c8b3b167436847bd8a023e8460c41478b4e051a3a9cc33036d1d0e05291da8d631e5c3ec465b8bd60fe231fc7491835110e09b830e85fb00e40f44195807251620c6c6190c72227c45391fd0fee47e40f341598bd61d0a0a7c45716c1051e0a3814f04be09440ac818d0412087417e81950b42167c9409323217106360ac81470b42167c0c68443175905fe3bc81d3078602640c1817e8887053c148814702b2094412f825d16de1de40e983c31f964b84061809b01521de40e983c301a61e048498455085610842218c33266a15041c38aed17562ea47788bae888716fc2cf81ed1e92110c17e91051f8e441a21fc15511921d4a0acc14f24f64a340ac42fd9ffe3d247fb4159829e49ec5d6414f828e16842cf8159029e063617e818d0ce90bf63bc81d308da162a0c6c473032a41e20a7c77902b2051c0e983c316b20874104821f029e30f40c68393160e10fc17e85a10b3e19d4062877903a60f0c1c98b0717da1e3c3c0878d014a4c3c2358c2b1a66424c085932320a50bf6061877903a60f0c1c98fcb0f1e1e043c680a5261e30ac69992310c7d06360a78b59041205640a38c3d043631043ca82fd160e15540c685a10b3e19d4062877903a60f0c052846b21264c8c5f68aaf21f60414829418d829e30f40a38b5904360564620879505fa2c1c10e8209043e074c0ca909308aa063217ec77903a60f0c2d285a10b3e1e3c32d91d30132028c0c18bfd17da05fc393867511fa476c8ee82fd17ed07ee3588fe305ba40320a7c1590ef2051c0e983c303f6))) (q (q (ReplayFast.packedGroup 6 0x183c2de53bf828e475a832c2f105be41922fec5fd08051bd637a850ca7370d049cd53a18cd204949d08284a77711c42c653b98d7e0b2a9dac205060e1e4a9d6c28523de032c10253a78036031c10281248d7b1b0435e8792a7471bc43c986c10a1d4e86063824aa73b39949c1845e989f4a942f88c4f00c604929c9c5f304094e261948204a70721344164e898d6e1ad43c948138f4e1eda2bcc7950aa21b2c39388130af13a167448e85036d4dce37586e90b794dc63d58fcaa6d714a441d53678f3e1d8a038c6ed0a1901be038800100dd4d8e021940491fb167c2d18aff11fa128400e8402a6bb188420e535387fe41e42fc8792a6874f7401692d900ae0a22997c017003e01da21dc4ed08761392991c3d3079e16cc2d2865908614c7635c849a9edb2ffc7b68c7706e6323a7b6c36b1ed94c664ab895900594c562d58c4e9d33167c2d48658944328845f682af16a11016202805d0ff92f7e5fc8bdf1d322fba974c38f24fd484e3c087750d2d04de09b8d0724264a6c974530f8f021dd434d53098c22183c933530782020202982c7a70d3904562e984b701d24f9a087c115000a043a5d0c5f10c252e5630f927295d72bac5d083691729366e0178d9a8e8f17443a348978b92225a93cc63124f1429637890a49ae700cc6b94eb380623aca37cc72f2639110e37c8442a53717f494d52b38d164aca981c1d50b154bc606f8698984b005400e80788bdb17b42ec8612954f2a9c614851718492aa6289851915514bbe00b801f00f14b8602c8c98a5bb233495584c309524282592ccd1164a1524667528da51a4b7462f829319954b7614b82ad18a143969f686d2a063015c818487590ea20b276fc5d31dbd053e0a78b6298c70a4c1568c629143212c450863aa08f411c112820d21c945962fb8200901f4594115901488231e64407841091eb23d460c51aba082083c7f8504b8252287e0e08107143d40de86d820d206d053e0a78b5a9fef3fdc873820d20953fde112820f1fed1f162e887c4895b12b425f91bca2c3131425e84ab213d455699780b8a08f3fcc1079046a2a3131c9154f6783ba09b23e1c2710f8524ee10e8f6691df23bc49d8517128141d683a907d096a41da863c0b9265e399280cd0c720323fd6111820b1fe9431e11090c6a07b171c2e685d3235540c62fb8202a053083ca1747c384321f0a7eecfdd099a12dc8b04fdda2aa12e48a84fdba0523f6c7ee84b51fc540a681484cd096e40f2814d031097240a23e2c20d0f893ff635486d09fcb3ff41078fe4a5831a9c36850cfa19e40941078feaa19f083411290cea56717b42ea8612a51b2dbc5cd829b17594a2680a820d218549ee677851515a53fbe93d82211fdd49ee860820d2025436686c93669fdf082c7f750b7844a083485b50d9844a083486c47c5809a00c43e281e8a20b441412b9170a4631b1491852798b9646b2938d027232e45c40198db9265e3aca936c4fb0a5517d63c385f515fe41e20e2c1cb038a2b4a935d09f096a4232549c1071525206620b844c8e87026c3a143379c16206419b44ff89fe04e2904d2090565497602881f8a4ab155c98a524f833a1622925c36106c62c9a8e2c6870d0a4712924c2eb213548fe01d92bca4770e4432b9288a46303fc25051f9873609b289ad13523f148b62e981948cb7014432d43fd807601d2032c3fd00c9489e3c08779247547e652491f914b544d6a359134a3f30a6c51a424d84da0f0c046819b0499478607a84e2a36f1d3c1c05137a4be0674187513598be0a64665512f86ea10fa88ec4550299445616c912ea21f447416f9184a1ab03142264805865e2012837c2df20dd09363c08265069e0932816d02d05ba43523ffc0310ffd124e249850aa1df323c64585471911435689a8681226d0936313824ca0f317d41ff485f95f2217a590c35706da0dbc590502f833a41e27e2c11b09d53d2607991ca9aab0db45984c698b961ee224bc7810f0e16dc36384970059022e0458089036d1d4e3c7878d04fa09fc3a94c03980631a250dc78f0f1a286c7ea924a989f01742014bcd979a0a3c6274c1d8c4e0922453c19b26310b1e0158029058e4b323e9c5552686205c3f088a68f7f1efc3e94a1f8a32154c50f4bd588e24d925e6ca3505422dba54dc55515363b0a50dc627048d280e216926484c3041c5bf425584aa098412990f284ab43bc12a914a916b09f445a494784be094482f457d8aa615f246cc8d90552251a33aca1b054619d24fdc9fb140529be53782a3055228725cfd35324910bee28c8aa282972e7c60e82fb0296305c0bfc52908ed052e5518c1d02fe1de45ea817f1e920bec60e8329179a35545cf8c1718222f8c5f98477021208740a54d55983a2e7c17d932d16c12f365cf86650cc6051c996895e85f7307417d8aa302fe1de45e68bd59f963d225e6c17f1e920c4c3c38147173e198c3338665179a144428b8957205e304a5e6cb9f26c20d54332866302fe051c5f18bd310221b5c05490e315fa42e47e2481192b2255c2de42fb954630743bc82fb1f9605fc7a442fb90220bec60e48118a32304217dc17f173e19945ea82010626071c3318c1116b22f3438a870b250235545f98be3025204240a487d310222f4c0f782df05f52f6e10490d4979b304423a8699179a2fcc5f181290c9a0edc7e24bd582fe) (ReplayFast.packedGroup 6 0xc33f806f0ad6159401f83e7094a133c7c385e319c6215a1f3c45f007e000c03785c30ab6223201fc00300de170c2df855b00de00fc25284cb07ce3eaa01fc06f0b86000c33f874910e221242b58565045221cc425846501a600fc2128d5c807f00fc9a6445f80061884779806f000618842908ee71092146c33f856b0aca49f422f85ab0d8a214ca0f8e3f0fee1fa46a848498006188433f856b0aca21244268ed49093000c33f806f0b86156c2b58565109e0f9c22f8849106a500c2df8d56909f146c001867f00de15ac2b284a5099e33dc424845e909b500c41c884d08bd146e03780030c4219fc2e1855b0ad61594433845f109e21ac28d84a5097a21a4446c3e70b7e35ba434cfc90a35219e7cd806f00061884776867f0b861d2443884251e7d188695b884b10563992001c06f1e2a000c77f8621098e3eda310c5c31dfe219c7d2845507b220a441a88552806178c79493831f1d000e78a88690006109c4464003884e144403785c30ab615ac2b3856527aa0f644148833105e20ac41a88550fee21dc42594030bc6117c33b80031e8a22847858f390ab21cfc32c8e990c42507c7828d5c8007000c03753d5898e000c7a248ab8ad6159c45548699e2a21a40374aab95563bb27e4c4bd1de521a62e184271f92219c77984bd10d13f2677680031e7d3c562178f149f574fec69c4f15884a16547a84ead8086478a434c56b0aca21a428d4e278f52161267bc83510aa500c2f18f148007170c2b5856500063f241ee40038ad6159c2b28003081e3eac41f4ce39096117a450c24f04d63d1475684c7113f0bb441046218b62188479c8f0b1e7e38e46d3461b8ad6159c043861b082921c630b8f2f23da18d2428cf2f10e208a22dfc2250cfe15ac2b2845f10a2226c306455d8ad61594797845f109620fa2adc55b0b7e1572421c56b0ad2159468486670f4e1a522eec7a70dda1c5a2dfc5dd0bb2115434c86870ad6159c2b28ce319f626cc67b451b8ad2159428d455d8ab617642ee8fc30b7e01bc2b585670aca010c2128fb11e961d247978843107e47fc43b884b113e1574230920302d6034c127825900fa389a2adc55b00de4f5477c85d51dfe3bcc3a4856b0aca1a1412f88a108bd4f562ad93d500dd21a6434884d27f94f56779888d0b4649f42138efe911b3b6c2cac56b0ace1594343845f109221448ff889b081a1654446539d9096118293ec56b0aca19fc290845f1dce2124427883510ee500c1148ed5099612f46ce8e391dd9156e93e855aa70713ec7ca8431082e3a6a95bc56b0aca501293ec56b0aca39947e4c82b1f57212c9fe4f958ace15a46764f0585e23aca74dc56b0ad23372455c839106a2104414840f00060f72433c5690aca13041ec85c190ce146a2adc06f0ab63a6c2ea85c111550af635482df057922ae2df88bf1af600e493e45c1905e21dc2e08d7b1ade131c11445c1905220d42d185bf0ad615a401988ab0b82130426384cd1f363e1c6dd8e3927d63c722e0c5bf0b813a6e2df8d751f62131c2e0c0d70b81156e2ad806e9b9b1304555c4c71f3508a62b385650451156e2ad86852739156e2df803911564f84732939d105220cc8ff87f7106a156c2ea8f8f1b9a3a6c5558dc69d37169c2d2856b0ace00f407a802d00fe103c0478f509b9b15ac2b4804700b20fcc794455b9cca20cc3fb8aab1b8216fc01c88ab1f1600f4732882f10ee159c2b28fb11b9a131c2ad8f9f02d6477a6e6ce65105e21ac2b485650982146a555c2a9115922ae25a83df256e178e2b385690d4e12122e0c56b0aca11849c183d88a43159c2b486a70962148455584848a43159c2b2874909621562114c7490ab101be2908e9b00de3f2411485c080df4f54782806f1afe00fc2908e9b115637342b585690aca17649fa8f95094a10bc7d58fcf02861474434884d0d0a117a2e0d3d51e0a148474d88ab1b9a15ac2b2842f1f9e19fc2e0845f10a61fdc241406f8ad615942f185211d3622ac6e6813f10a61f2406b822700dd4f9604787fc8a434f547828521109247fc2178fcf1e5e10947ab4f2f8ad6159c30b840c8a431484a008fc880d701ac3e488528a434f946bf856b0aca148441c884d0bc7035c2304521a7aa3c142ec93e51afe22ac6e6856b0aca178c33b845f109e21ac2b485650e2a3eac0a085208bc7178c30985f11e5d4f969fb8849106a4f949ea93b31e09500e2b5856928414fde2b5856508c2034c03d53ed8446120a2f1c56b0ad20fc42f186129f2b10bc7e7856b0ace478c21284a5099e3d5c7ca8617081a21147dec5670ad203a42434871a3fe21c2455c8ab1f9e4f542178f0491574f5478294031f9217649f68f57008a478c2b585670c2e1034421885b27ee21c402285690aca129426b8fbd1f2a156c243816b1155501633f845ea8074f5478293ed1eae4fdc42494018ad615949fec68708bd4fde2b5856723fe103430b842f1f9d4fc62b5856519c14fb69ea84251e094fae02783f2a7c315ac2b293e0a7cb15ac2b4804700b20fcc79753e19cca4e0c23053d58ba615ac2b28e65273a20ac425846105520abc0ca539d8ad615949ce53cd8d660afa9e5c7a5077d104e30b841283e3174c0f853c98bce515a3ecc45d08b632520e5c1cb0fb14f1e36a86db1501192e1d886ef0f25190e321864a8bfb018c2fe53c38c22)) (q (ReplayFast.packedGroup 6 0x2f3c1ab8bca86670ccc1348bf48747008c009811a86670b0419982691c190cce1d783b3156a38f419782d918890b0674f826b1d3e0ebc1d6940701050af63d3869a817313ac295400781723bd41fa833301020af405c8ef5000e3c7c7088d7110021fc492284251e8e3a4c160400786661ad404080b91dea10947a382bd085e3ee41fa800707450cce19980b91dea10947a382bd0ada15cc2158f6b0b323c7c21a842f1f724f8c0558685184516662b88573088d0fd62158f6a866702e477a842f01723bd421581958f1a1dec34d40b9817235c42e982bd14bd02e62e98039057a02e435a94588173174c01c82bd07ba0654419821b04121fdc7468df30172015c2f983330e163efc16f8e5c857b1cbc31082bd1ae2166477a85d30f1a06d42b885731c020a2410e92bf1e3e013c21687b901ae3daa15ec573057a3c7c2b88c48857b0af41fa93070102083c03685991dea174c7328829105647948f881590522181a1fac66b1ed60af42eb85991dea00ec12f8fb9084e3d1c21a8e65105220ac41a884b07ea37cc2f980570c2601dc33b80d308c519ae2b6857301be11e4348872e857b0af4310c2511c450af615e859984be0b062178fb8857b023437a824f1dea0af472e83391b0a1cba15ec2bd1f7e1884335824f0e5e0bc41608d84857b1bd47df824f0f1a06d40d18dbd0b3202043978623011a06247008d4f26f20a241968339085e10b472e8ef501c64bdc73282f31052202415e476f8ba2324c9604599849e1664397c25f1f711666046806d1b0a10bc21683391dea3dac72e803905be166237ac25d1d81188607480e70c411ad610f80808cd71aa435386219cba36fc7c445bf8f1a1dec2cac69708521a72245c6a70915156e2e3822510024d4469f4543952e2bcc0828b828a471ebc34b4521833a497a28dc86f10c114263df814889331b7c36b85bc88930ecc338879287f74b3434e4003800621341fd44478be20ffa1fdc4551c4e000a01fc38f26a9000e9f8803f000611549c043bd83a60ef201fc03f0a4106460ea8586807f1ea4001c03f0a42064401f80030aca115420b851b032f123c674419190e600fe22a803f0b0a148c00185671366339a01fc9b31f29000e1fd803f0ad2159456e803f07f6159c2b285691a3e000c0c88b41194e04240cb8d271bd63cb46988448832f1cfc2b483fb0aca00fc0018ca7021206445a085671a3e12940cb86e30d6e4cea0cbc0030ad2159422a85df0bb6175c4218d250d0a3bfc6e38f2d1f1e12bc7db41918ad2159465385690aca111c66b83ad020e05ac25286c90ee2065c0c8876f023e1124693837b0a8511262b48565139e27442b38d1f0ac61cbc9e3864b0f2632ec37e83191b25111e083816b0ad215944e789d10ace347c25287710ac6065c0c8876f076a111c693872f278e329c08f83231a62364c37e8792888f1b242a1837b06ea31ea1fdc9b31f2a00fe22a803f033e0fec2908527240d0fee2238455082e112c1fd83d1007e26cc0d9856300063a2425285650dda1e4c39b85090862176c4dc85bc888f00fc0d681a700061b243b8819703221dbc2b287870f021124286852715a64cec9658b2d19fa150c1bd8c8a807f126422a8869093200fc2ad84fb088e219a2adc4551031150e2ab937b24a914262ef91e3002e16f224cc5bf007d106e33783fb08a100fe01f84550b0a148201fc455007e21a2037ce890d721ad40d7850a807f01bc20b803e80df000c22a841b0d721e1c57c866b0cde01bc2de403f8006177c2eb84990a123b6c01f8ef88a13142479786211e9514268ff84fd9052399224cc0030bae176c7a885951f85106e3c385090a16111c2a1406f8aca26cc4dc400388aa13f420d85850006115427e884f083622343bb87e510d601bc2b5849919b5000e22a84fd109e106c44687770fca21ac001855b00de15ac8f18011008a161c0ce850d254a1bd466d47e590a61f92446c56b0ad23374435c41b1366213a37acf9f098a370224ccaab09823f2220dc56b0aca338442784fd0ab6159422a886b07aa21cc24c89b915021bd41fd87330b7a106c9bf46f59502112c228841b035a1bd42de48738ad21594677486b909e105c22a851b109d150e0d281ad1122150a434c4170ff914262848507035a1e1c2284853833a161a427c52109fa115471344fd909a159c2b284fd19e919fe225844d0f0e06b428744fd89fa19fc22a8853109a21a442784a524d921a627e867f10cf115428d4853889611343c093768a3714ec29e878126f913f62b58565109a01bc42784fd0a3515760b3930c89fb2134427867f0006156c037872f0a7615040d484a50ad215942b58d09093213f439789c7138a158c2ae870f0ec632943c9484f909a159c2b2884f10a6149468b4853909a213c2b5856510a61494681485388aa19fc42788530ffa112c0d384fb0a79214e33f884f0f024c6c426856519d1213e2b4856519de21362938f950cfe115444e85271d351cce39987370b79212633387fc8fd31744258874d05da4b0233fc5690ad619fc20b8cdd0a4e15ac2b2867f082e33822aec56b0aca157468146f1818a114233fcf950b7f159c2b2852719e915767d884c709963be49fd8dc08a43159c2b28cf48a37344c3658c9488cb005c014811c88bf004c73143e78bde1bc42de403f8cfe1572001c51b08be) (q (ReplayFast.packedGroup 6 0x250a429c9a1004e00640598915138e06f449980cf0f6208f44cc8479079e0f4c218919b04d6195c8bf899d13ca0d8442949c980560f3c00c83d518dd266632889c307221b743b54933819e1ec411e83b30b6e16cc1e783d50e7e1cf448d800702f619a43d7865125c6484490284e2837b32541328ca482f706f44e4817b12660abc4cc49c9a4d221fc7058943055e27724e3c027003202cc11e85b7005616cc9438bd504ca0e4465281690e7a01dc49c47b1879e0f4c22a84310ca21ec44ee845b138d1ec622c845d139101de01085a50b5a00642b683c503ae1ec403b86131276081491e8c92994b0f4c1ea938d0a76069c3c091ee992b0f4c1ea938d0a76066c3ba83c293b715244ed4c93860e0a024eac7af0cd208f41d985b7004216cc2d693551086066c0cf81a3271a049439e93b4923f067c97d491b9236153c2aa89d49237247c2a3891a98f71bb457c4c6f82361392631c6ed0a4e2be2204c3d307aa1022067c67307a20f4c067845298a716dc2d286e2989b46e48d284b523813126333844a988b057c9c64c23885a162a4c4c3d107aa04a409589888edb033c3b6498993120acc4e54bf586520efa5e8c3290dde0c340ce9260979f167c2d5860f05812f2e855913b05c2470a5ddd1d527152dee51482ab180108ee1ba823a964308ec590940a96e74574171918496d74214178919896d3074c9304b41852e28d2250c6bd09410d0e5b9834325152c7e5cd829916dd2c6e23a88a896272bb43ee8b968fc707042a487e296231e7c38c871f0dba14aa2fcc5f90dda5072495c059080d0a6e4a2892b053624d2579c61d0c3e1e4a56ec93511ae0a644954ad396f6282414c8b6690cf219c1e14abfa1520b7c8354a4b855a292a55ad2990b7a188c8f74a7f963229fc0858abe95571874311931094cb4e6c1dd879294bf2ed422c8bc484733b948f5823889271bb42494a378daa1b6c2de49cf871e4a7a37ac7ab0de9260e5328983177527169b689c520fe130484349c5898613148b949838556334a450c2af05622e7244fc7792621227610f820921cd225e37783109123318c629829719a5223644682950526292a446cc53055628da439c289024a21be0a390528123188c048486b84ce4e7a434c21f0412434a1b4c5b106d1219e0cf828890c34904861464f8f421a7204ec09d08bd091e327826c8123361412380910511214e76f8e650546455240dc0c305111fa6326869a8e97188c1348d4e821f4b94087453f82961a5a21fcb59145201a45514381a8aa36e2120c2410e720d4a1b4c23f149d0cbe3d1858885df18449b942db840a4a8c02d91ee84ef0b7c17682f120c507ce0f982dd05d644920f9d08705b241c20bdc15306d205ea0f2c54f087d06be904922e831b16842d886e2810706bc7d181e51d6e1ab470f808304a60ea42158f6104b2173410482710d0a06320f2c1a103520d540f28db3031607cc0b98f9883e707cc17783550f0a0ebc3be83ad16222c4c1ac87690cae09da0f9c1f303ca36cc16d8e431ca90bbe0f28db306aa0ebc0d081a9075a3e640c5817304772c6c590924b163d07ce0f28db3075e0ec41d98fa905de00d42e8823b1c621fb43f987f7112606bc7d1874b112e31d44c18c6f189a3dfca0b8e5501ce1aa419781f284771e141aa877d0ecd07967cc808304a6079427085df075e0ec49ca8e5505b21e143be81a1035216241c0823b0e9e10bc7d143818106094c1aa87850efa10bc3b4423b8dc6328c65986b90a8a14fc65741e5875e0ec49ca8e5505b2020c129804506aa1e143be83ad1f5207947bf80f509ae048c7cc87670e9a31d4640835901622fba0f9c1f31c3d07967d483af07624e5472a82d907521e143be83b3075a3e642e883550e9a1fa43b38c8118de313445c8c7503de1fdc1ac81e4835f020c2178252810706bc7d183d704762184041423b8702214c72a8eb7035e3e8c43385db0072174c1eb83b30106380470f832f04ae08ec7bf86b909b21b8a1c0c8531caa3adc16c88670072174c0d78fa307ae0ecc39f80831c0238c470f87f3065e095c40d823b07023dfc0b580f509b2472a433cfa910a6395416f81af1f460ea41d783b310ce380470f88611d9e3ada430c3af075a09aca03485387ae2ad20d7c3af0762214c7d481af281a39520d7c8691c3e172c1eb803904b2020c0d781eb0fe6206c430816b03123adc7cc832f236d21864348e1f04b2172c01c81af03d61fc4922863d0e7e218475b874f1f3106be0d781b3034206a416993f31d0921a601c86ad1d6e0ecc1d794351e7a504412782d928463e62433c3d7010521861d783ad0735214e42984c71f31214e4298e1f28221ab4127889f1d6d214e1d783b104b2208417882df1b664e5472a484f856e445a168c6bf05a100fe0e7803e81e303c4090484d8cce11a434e48438f5e0efa40cc39127951f963d78fca8f7f1714a2d4771a2ca4a8c34e472f8b3e16ac37146f586521bbc38f46b59fba41d2335c5a90b620b3c87d4621a4620aca303c0ed27990fd6832912905ba4242199c6ef06190b06966869684a73c241298bf5075e0ecc5b58253156a38f45fa83b107662da415b8b6684a70ea46bc82090d5a3a7c55a8e3d05b2093c1298efd0b9a07943f8924507660ebca1a8ed90c2e3892129c3af07660eb41608333281e38345fa825317a2) (ReplayFast.packedGroup 6 0x26844b8806713b61c5438989bf12720f444ae846f00ce4cb449d92d725e619a422a895b023a25e44dd8847038925c600c802100f2148419489a107a20f54159895b023a276c38687150e2624e449d82ff25ae25c429489bb137e23dc4da879d0cd204ac88e869c92e300ac1e7801907aa04847ed81fb12f5242e4728069127114864df8521121624e415588e492bb239449c806911ed242e290897107a211bc4ae894f25ae19a499681c592b604740158021004e006498c89af13760714053932b122a264c517835b138641b483485491215257600c802100f225724c4c265273525c6290895f853e24e2290c9a10f5601dc96b8521129d1b9e328826c825b1b9c096495b91ee257c189937112b626824b3c2cf17a1257e01085a50b5a006403a895f25ae24e4193831f1342259c4b4c6131275259e18987a724be06744a7898692bf256c03b466182ae054c330495d88ea40ba4adc32312f1253e377830e8a13159c0838508817b0eac05e49298efe1d9a096c47d025924660e391468b77239422c845d135e16ec4df490b8812115422b910713b123560dd81c311a923ee82c82df20c123e61c286b08cc326dc6228914874b0e941d589c68b670f441ea8969056625c205ec661017904762888c7b0a2223e448589d1279e144401583cf00320f5463788f9121624642d985ad0b4a16dc47d802b079e00641ea89cb023a041c8e4908d094e4222485c5111252272448549298a224f3c4dd492587a20f4c22a8457122f43544d7479b837e1e6c897490b91ee14544d8441188ae197c20848f9936a145c47b48ad8dde1c6a432c21d04123f9a416c10512290fbe0d58792846b00e42e9823507dd0bf62e982fc86171bbc18546f9a3ca24a2358c15d069512362b4856709190c26885894e84771eac93f412784762c82091c12706aa16dc01585a50b660f3c2d683d307aa048c1848b0f071a0e541c986f9059e253c4af895d13422be4169923320da11542a2843112b61d8427143098b6e16941e783d506121b8c0c484e486130f3c1ea84e306aa276c033802b00320484492897b12b6273447c8309071e262418986b11341048e2db802b0b4a00644e48123105a1b8c4b3482d879e006409389c913b600841e98979105a1d849118430905b006401581230b6e24944ad891711f20e2c08282cf157d0c262db802b079e0f4c18482e705a644e48d891a7059e399419683391052266488843098b6e00ac1e783d30aba454c1678e65065a0ce441491fd0611157688c82df22d10c268ac929321e1049e1e7830922de39944148833105a21543fb924510ca2a6c45684a51216049c1ea918707a645ec015918b07de157488f92190a75242e1ea918707a645ec1e7916f0e7e102474a918b231a14bc32b895c915b0f548c383d322f60f3c8b785b70056169400c81230dc6420c39f84b71d2a256c32b918c90cb0f3c015801907aa463c456886521050c264bc8a9b0b6e169401385b30b5a0f4c16c82eb1892399441491fd17aa242c184836106da102403b89a112ba092441d895f0a9246bc949910c97ab02ac5ea4c49879e00648938dc321152f5695c89da95f30f4c1ea9133226214bc8964a9b93b602a495c49e5906239924f0c0310b9a38ac0f349db879e276c815821d1271276e4ed807712de00ac01080270032278498c828b1271278612780ab11ca275491649dd8f2a2a6a4edc939104a0aac156829f25ae23944df895926164bf40538993122a0d6c132821d204127561558295138f01dc4b7499d8f560efa4ccd1fd2525259e49289b0917f172c45f494385be48aa412c209104924fe2e981e692671eec1ef492d8efe1dd438d49298bd649723e0c1590f823992492c3cf07aa4aac8d3891ba15212dc8dd49038a224b722ddc46907a20f4c62441278a52272203bc90300ee16ec4d081d3024e227e3d583c2824f049c0e980210b5a498410282651105157648d899912490c261bd837712cd049e01080c3024e0a242d68b690409049e0e98779113e0f0c494875304fa0f541e9855d024e074c3bc83c306aa3f2c189878700560084499926102722be42938511080e24ec483892d11e224fc184493380560084930871515f204e2494c0c3076600841418b69050d227e0e980270b660e7c125889f0785240e2dd8077134210249418387004e16cc546824b26221e3406193350f4a3f2c0e983b3005616b40b4923d036d236621680e28b7701dc4d080c3004e029c9e28b690b7509de3d58cf083e709dc0f94853860e08120dec02b0042009c00c931882f70f4c1ea89930aba26da067c391250d01de47289a102f64a140de8c45076616dc01080270b6616b403b86690f5e00fc8e9824b0e7a4e848f78205060e4baa03bc0b1188a033c429932308f216dc01385b300324a1c1c292530e7a01da429c8d912511ec62928c7a8783073c1c983c0837b073c9de417b9342033c2db80270b660064059823d122a271c3d881bd10a624cc39e89031236001c0bd86690f5e275432582650b762222481c93318a626644e6894b079e0f5495c890300d240ea499c0210b5a1e9491d881907220f0c3c0819f27120a22429c9a1004e006405981bd019e271c48a83cf07a624cc42989431332195c23c84309333276c4f0494380560f3c00c83d50f5e194497189c90e123f1249fc93f0a92)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6fc1ea81dd046243f20a8c1bf07aa0a340ee8315037e076c0a88389062a06fc0ee818f04f3097c880418f84e20f520a8c1df03ba0d2c0ae80b7122207bc01389a50a9e14244c2819b02a20d343ba8723062a0f541d581db085a162c89090fd219a269c17c82790f2a063a18ac1ef037e093c05b81df03ba0dcc1be84c10d62244214dc357062a213a0e4c3d503b6077482d8271209d06fe05b83d51bb206fc0588912837f072405b89c10536055c1ae8153037e263a1aec0b7039205ac1ae89c10536055c1e98817118e06fc4c789a70e4e39243ca85550ea20b7c4ba41bf87aa07743cb81bf052609b449889410c624a5a1e9c7e1016e07240b5835d13820a6c1e98ec3134d0f4e3f083d505263b0c4a0429b938202dc0e483d30536267c14983d485370f54137829a87a702dc0b5835d0f5a02dc1e9851b0aae268c23884aa8a3724d40ed90cd265a0834997902287a702dc1ea826f05264cb456e41c9839207be4a483d5016e0a4c4d541c983be07741a5815d016e07240f7891106de24320f7c0b703be07741a5815d039207bc1ba895507aa0a5405588e083df24d41ba8904839302dc1ea851b039207bc1e989268a3714241ea8985052624ba0e4c1db0a1202dc0ab83d303920c5c19590be87a7077c0ee834b02ba009c49a893d120a1e5c0df83d2839302dc0ef81dd069605741ea81c9052624420e4c1db0392434486681db03be07741a5819b069a1dd401385550aae153c4e988210b1610a486441c9816e077472681579bb20f5205bc3d503be00a40ed81dd002e02dc05581570392249c4b281ef0a3623e448485a5129a0dec082811b209d146e05b80ab03920f540ab892703de077c0ed89530a36253415b90bc82af02dc9b080ab02ae077c0ed85ac8393072405b936101560f544a2828b12c514260ef81db03ba0d341a5877f11790e2685a825921a1072614883d482af0f544c6829112a102de2d985210b6e02dc47682af13c502de2db932f0b66148494385350b7623ac05b89d7004e265c0ef890112fe01a41928363200614b415b898c816f07241ea80b70aca077c0ed8509120225fc034832502ae3fa418581ef1319055e4bf890107aa0eac0ef8029002e1c2c19481fb131a040c08d81290fbe0e240ab89968b7716dc14b83d48b6f16cc29083d511ae0a744a245b39ba60f522d6c329061516962dc85a70b6a16bc479453593be14d44be81df03ba0d8c1bd899511f2247229ac8e9003e076c00b85a50a6a01cc7f545a5928201a447f453592820f5400f801703de082c106898b00e614b6194900e8a430774373451b8a3625344b983671301146e28d836306f2254a28dc96506be266a284c1db12750dc63ee894886b70dc4484835b12a50dc61ac8371121d13064aa89ab06ce263a255c5290b090f564b682b583b6077415a888900eb007c0ed801700ea0f542d385af0c25102628d853487ab24ec49b43d383ba09b431881e487a3465416f91208717077c0ee838b259d0e260ef81dd07121ac2123c39103ba091a0b3c1dd0cae09b2013c167004d0f3e27d9374874b0d3c1a583098c564a02159c52500e10716a2780df244a01540299200838733f4596854f19e906f62f385c7041e18220a4c037029105ee3c387790e2d053637585fe8293361c1ef4123a5562334481891a823b095c40240b580321cd439c93c280f3130425591a080ef12f425d84a7234500ae2a685570aa634aa013c1df03ba1cec1a94021930622845258a14803325e447b8019004e07140108077134201e43cc802b025204ac14885b28057071c08e895b016a451c0848103029a242c96b80d300ce1eac2db802b079e0f445b48fcb059a1c543868b3f07ea2b4449d804f0f7d01e609189ba8043257c0134019823a276c00c802100f1048e09185290fd6318c2d6814882471ea408e80210032276c90b8074816b0474010801908aa02d44ed8123032201d205ac455038a256c08e83d107a605ec09187a918c614a44da83a511ee23944d8812b08b6070c4d789b3089a4c7c4db80b50a122452091c9bb024607120bdc45502f606f422a83d107a6245a0dec1c508ae26ea0bdc7a92605048e49285ba804f05ec091802682f706f408e81c512b60f441e983d50566318c3d8867f130e26c44d789bb11ee04a43cc84570611048e0de811d12b60f4c1ea852d0a764e3462284090eea066c2c5817b122a270c4dd88f706c242e2013c027023a048c0e2895b0a4214a44dd8959136a23dc3cc85bb016204ac41689188a4304742d28122804f00ac0108027003202ac98c41bd823a048c0de852918c614842d6cc450b4b0064015812112b60f3c1ea89b511ee26c44db810908fa41dc844909f0e1a131c850452188e605262948915003200ac0908c6312b604741ea89b511ee26c409588d5020a2a440a489b702f61f54204866106c249a492a89c2837b06f44dd4309821224620dec1bd0b4a0c2403b89a125ae14822d2c93913aa2392290c7ab12b6047411d92e9151a14841aa8907129642e4478430988aa256c08e9233015602a4184446f8f4e4b8a0e2c021003201e40e28939108e11bc01085ad040a16944b445218f561482237c8e50f4e00842d6820525a6148423789a08a43047401080191f9601e429089da908f275449c45218e2a24ea237c29312dd071608e85210652) (ReplayFast.packedGroup 6 0xf0c66a48d58ade346c1bc8c9c857331cc75a8eb1085610842168ea31d5e3b34257852f1cd20ae49b48e3a8cf3235c058856d0ade236c23e88d51d6210ac2108ea30cf23aba23ec56d0ae215bc6188c3708fa30a246ac76911b623542b6837911ba152c64f48dd8ada15bc65548db91ae1da40d181ab031631cc058856d1d6a3d7c46f8421085a3aac3a78263187d235e3b481a30356062c63980b1015215b43f188d71d6a237c46e8c2911b6347246fc56d0ade30dc6958379195523762b6854b19f9235e3b480a90fc615b446b8ce891b70de464f48d78fc623542b6856f0ae6152c52b48d58ada15c42b78d271a5611f468e47e38ae61f8c2a285471a0a116453347e38ade15cc3f184591a211f8e530855114d51da60d181ab031631cc05880a90f061dec2b685730ed210b4213864d085e4f8c3f148d38ade15cc7028d008fc715bc7588f371dc63d7c29784af04ba309a33cc52f095e345a324cf9705be394a2dcc5b91f5919167a0852f1f0516e616f8e588b6704ac48c45a785e23e5a283c3e11b9e0b7c6c743e185e20b74735438b89da19e427143719b7e390217cc2f120dd091e32086490b79072632286530f61071e0e381050aaa4e6499341558f0e14440aa85070c22338456589ad0a321b9c2488cda82ab338466e8517159501f6132818700f901d601b83da804f173c26387491c120f8200bc0750f4e005c33380270d3601d432885b2804f01d42348017802e238c013815508aa4d944cf4155935a11644dc40278392238a00bc017004e0f5414b88d6804f0f5414e8017802e235412382f90b6626e41ea802506e207240138383052a24c2013c02506aa263c013838b134a26ac2d381550b710dc601283d5121e0e0c14c891085f3091c46a8017004a0d5446988e911be009c473815506e2236c17c838711da23742dcc79527ae0bc43f14371804e239c2a48155004a0d541c1838b11c223b446e879d03964f5c17487e2848f235400b83d511c60a54482894107aa238c14a85b3137a16e412383712692260246ac8d50b7316e41ea88e10526235a46ac025071e16ca00bc3d5002e23ac14a8944802f005c1ea826f004a16cc1c885b915ba0a4c470401791aa005a2dcc3d504de0a5456e4017802e25da2d3c3d5053225d200bc5a70b72005c37185290b0b1eb42388584802f077c00b8471177d235653d89bc919b175c37148c78baa196228acaa715522ab428a8c30917b018463348a18f324c4a04bc0970c5a092244bc0cd0059213e1da8c2b054a030c5084847a53620b622785fc88b7116c9a74817809e035c8338d5a89af097c9164121808a03d426b8120900b17cc0ed85d70e0a4844744860d8c5616f2305c5f30c251026306858f0c1505be017816e825b1024096401980322ad23f5c019146d1f8600c8bce8fbf00649c742ef80320bba1b4c01906d1126600c84988e67006439943e780320f9a160c01905810fee00c83fa8fab00649a1415b8032056a3dfc01926111ec600c93728f2f00649e146438032190a3a1c0190e851d5600c8a808ea7006465640bf803202fa3a8c01924711ce600c92988e4f006477d472380324dba373c01925991ac600c8a4e8d5b006493b467f8032499a33ac01923b5198600c91dc805b006401645bd803216f209bc6ef0a4a04da304c019242218ac24c45ffa16e3f922ddc7810d390fbe0d483ee8b6f077c0ed88968b6b07044ee4079897a01e211ac4af0469049e1da812680df15c403741f1807207c218ac75306290a36374828c89571ea425545ad807224fa249c525092516963d58bf48b171ebc3db45358b8e4fb2296c08d1311000e0018daa8a43000c770451b8006358a284c0031edd13160018f688983000c72744ad800639fa24bc0031c310f4e0018f748757000c79a438980063d721bec0031ef50d960018f1086bb000c7b1435b803209bc1ea92d886af16e424b43158c4e286a147c24f18050a362d58f7884630dec85c41ef849e19d20dfc1bb1815063e3ca875482cf099499c41518d5a3bda05bc4c5095900960ee81ef07aa063c012823102ce02dc12f81be804b0094058815082cf059c054802482cf009405b928503ba059c17c83d511b60a744b141ef804a02a40f74279818a1ff20f7c025016e4a140f7827906ae25da13cc1ef03be077405b92cf07aa0a6446f41ef804a077c0ee80b7259e263c4ba835f0162255200bc029002e046a0e4c29907a9063e0ef81dd016e4b3c4c8416784da195c05b4025804a02dc32b8f67004b0094128815187aa02dc0a888db250637620a8cddd07a9009605b83d5004a4a0c0a88dd2804b00940b380ab004a077c0ee80b7259e25541ad90eb0052005c4a682dd023607220b3c3d502a2255414c88da82a3059c05b402583be077405b92cf004a05441be898e82a3077c0ee80b7259e0f540c7828f11bd009605b8025250607740a88365016e0f54146829104be26a40dfc64d2201063e94180b682a300941ea8151052224820a8c3d526c20a344884025849e009400b80b2816f009400b81bf049e0d740598151037e0f5405b932d031e08c44c8418f8b4e16d40df824f0cb20c540ee8278816f0d740c781ef016e0e244888555134d0e260df837d851a0f521aec0a9037e02dc17cc3d5051a0a3c470418f87aa06fc05b8151031e0a344c7418f862a)) (q (ReplayFast.packedGroup 6 0x15b42b882371a4e05d456f42378ada33f428b8ad683d707ac2e685d11fa107ae081877b0f061d8c04282371fa20ae46df850704be36fc73580e7006a029c252882103d63c1c3fa84cf0f9e3eb408881130282360403d80ab1c52306a15cc1030572029a11bc103010a029c11b847b05731c54273423785e200d415c8ded1bf636fc6eb86a9119622e43fb8236871f1c5427642b984120ae21c6c5710ade392c6368f3a8573029c1788035094a07a43f9889305721d249f782148573029c25286d2842b15c42b78e6718da3e42042c0850f1a1deca0a4085810a06d43c68289071a0e3c04083a707d610b410a80a7094a15b42b8857308f2034c05580a901be4a042d4885d07fe097c7958d7d00a20ae21f5c42d010a020410a856d0ae611e405580a907d621721d3c215074e3804213840b1dc6386c128922c881706d42b681a30ae64f8c34380e3015602a47088c3904a215cc70b8ebd1c290e9e2b685730862365c1d393e30d0e02ac0548c3907d7097c1288e2e874f3b8c7ce922c871f02043c1877b0ada15bc2df842b085e1d8c1c78f7704be1a043a48c411a5e34b4058854916990e3e215842f084a06d42b681a30ae64f8c34380e3015602a47088c3904be3d4c75e8f2a871b02042e3838d1e0e16fc2b68573085610bc7be8fd127c6471412f80ab015230e21c6c21f014e12941ec803910661fdc2bf85ad1c66097c7008fd085733f4478085c328b507860da856d034615cc07193e31ac905d628b8cf282a7487401b82ba814f0ae40a980a7260e085404040eb9d0a35b409f8db6814f0ae4053815302ea03ac23a870b03da06d43c6828903c21dec0d1925f111905d605381ed03c2054c3c681b50ef6068c385925f05122242053c1530bae0e9c053860b0436376a053c0a701d611d403d40eb82ea1dec326878d0d35029e0f08153014e06d40d881a303560e9c38480eb023e0e341c783251d090e9e3858152871f1c2c1c78d95028a34ea1c7c1410286352a1c6c1e1014e29e215cc1e1014e15b42b78aef177215245db41e182a6078425984a705720e3438485df27f636da1c6c1530572177c0f084b30cf90ae62b081e182a632d405381e11dd2132408f8db085234f246dc41e182a632d42ef81e127f636c20f0c153196a11fc21c41538ef61e0c0ba8763084e054a0bac0a702ea0ae459e41758ada15bc01581750a8a152c5a541758ade15b40158b470aa22d120a9c0a70ada15bc0a9817503c20a4401585530c9a34a2148c56f165507862a2854b0a9a2d2c3268b4882eb054c2b6856f02ea15342a98cf482eb054c0ba80a70ada078422b8b2c83c315b42b78573166a15145994175852205d463981e109960e3a0f0cdcf1efa13240f04291896212bc7be81e188523c1a0bacf971ebe131c2148ee882a7029c15c8b3d0cae19340f0815316762c041518aee82a71e0c3bd80a705722cf43b3864d0cae18c42b685710ade15cc27985490382309c68a8d0111a634643cc82a7164a0e1c66083a702a60a4421e817515b10a463cc856f0ae2345414888af110a160428b8ad8852315bc2b98d010cbe1e643c68689055202ec1488a6103da206c63042b9814e15b42b782b914fa2ce215cc56d0ade15542a78d1683c3029c7ac80eb05e20b7c6d48f491c9503ae053856d0ade327c64e8549162d029e075856d0ade078405385510a9632ac0848ae0814f03ac0f080a9014e0ae42b6838d07d6102c659810915c9102e2b6839318fe042456443eb854a15b4521810913e90e3607581e1097e02a415c83550ada15bc2b98545071a29ac520839305ca293452b9232871b029c152854501d60ae42b7838d02122b1c15c856f07262b8a1c6ccaf072631f20f0c0a9014e0ae420583eb081603ac05480a7057215b423e838d0b3a0e4c65181e11779167663c81e117390e361c682a5147d0e361aa82e505ba207440f8815246e0a94533838d148d11f65318d1d072611f2205c0a70ada102c64f81e1177111f61528cd08817029c2b785470b3903ae3b480a70ade11f40758db1081636a4297859d993a07845db440b9b2e109c6c482591b910fae2b78a611a360e4c1528cce81d711f43b4856d0ae215bc2b98dbf263a126c0758dcf0d4216c46d18eeb079236a42838c9b193e327464885d10a8e0fac205859c88fb1da405685710ade1f8c6d8931d1b9e0e3e23e838e8fc71dcc25884a7095e373c6db94671b3d19e601a90288c9f173c781447d9b9e12c42638db11a1e367a1c7c4bd1b6d029e3b48679071e152c05382b90f1a1e0c3bd856d015a02a40588a2d187e11f41c98c09056230f43268763196a36c425f84c91f063ba421594670c9d1da60c482b8871f029c2b6856f016230da053c679057215bc2a885450ed21f8c05388d518760e3c66c48d5872a0e4c60347e38ae215bc6918395185d1da6657839517d1029e33c85450572029c1ca856f1829029e33c85130a8a154415c83550ade30ec053923306462b8a053c0a70fc519e633c856f19cd19e633c8769016230b23b4c2b9072a0e4c60280a914560aac5ae46798a8e13ca15cc56f01621da433c82b911aa30b42a38c2691ab15442a28c3a857306ac0d1818b015a1da446b8679057223542a885450ef6068c2b78caf06d60f0c66c48d58356068c0c580ad0ed2235c33c82b90ef623542a38ca306d6) (ReplayFast.packedGroup 6 0xa41b8860f010a01ec97782470fb500a601381b103460dc43bd8789020202ec05381b503561c6c307802909c206547428db701d620941728a84832b040405d83710c1e00a4042878d0ef615b42b881e111de091c215869a80531e24013877b03620c3c0d1925f0e3602142b6857103c200a40ca82411a9623bc33b80270b7a091c30a81eb1d2d09063c4802703620c3c65b4195804e06d40d881a3035606547424029810a029c2b8856f087613940148dbf0b7a091c3ed80a70f12009c3bd81a324be4f440da878d051206ac5078241272e04321b8c101036a1e34144877b0346009c92f80a70f124f441b84195814e13848e7819486e3043415cc0a92269065605384a51dde39642e982d3266104062f981db0176009c053877b0f12184c33b871b27a2021424c82470c2a040423a8195257a1dec0d1802724be15b42b790ef03323a5c6a581eb84be08744f0419983320c941908ac483332a2c1918b9a81d706d40d881a3035603aa0cac027014e1e340da81b10ae21e242b78011002a0f94102820308760c348f7824307d904062f980bb0c26076c0428247032902ee2eb83e2810b009c053877b0f124042013c0a70ada15c42b9808503da4afc0cc810110c602ec04085f306e20f8c30980270d223c4c2ba81eb1c3a08745d541eb8fce0e3a013c1010ae215cc04292bf06e23cc42e880a7094a15bc7958749004e229444986cd05721a9c7238c6d1e2d009e01381010ae215cc04292bf06e23cc4795874903da02ec04085f303320f8c30986770ba218d421286171e19009e08085710ae6021495f8f2b06e23cc40f680bb010206640538ed709c60e2c01c840b0d42009a0bac03d023504060cc80850ef61e241b88717010a0dc40cc856d0ade17cc1f1861308fe43bc0ba808505fe04042f9939506e206641f1861308fe1dec08691d3065505d608081eb1b9602141b885f303320f8c309847f0ada15c42b785b90c9205d427883a719d907ae04283710be606641f1861308fe040405384e31b7e104c08681eb1cd60b640c48ed083d706240f54413810a0dc42f9819907c6184c23f843c87c7029c2d185d9071504060cc80a70202020423e80850be60664053856d0ade0f8c309870b09ce11ec20990ef08ff1e0c3bd908e8203066404281ed0ef61e2430081010e2d0e3e1c7847d8e1613b21c7c3e51a810e366c087491af90dc60f6870b260d0b866d2841c833302140cc81f580ae101a0ccc0850e2a0664053878d0f061dec2b6856f0ae607d42678425085610bc34a8763021a02a49f18f7d1ebe3cdc7458f7683eb021438a808103da02ec0fa80a7094a17141ec882b23e21c8210ac0a7094a0f64417889310661f4417086a910f61b440b5873f021907d638a808503323c1c6a9808103ea0b7c17882ed1c821dcc92d8ea283eb0894018806d285d06660f68709260d02160cc80810e1602120ccc085014e07d426d81990ada15c42b78573042a0dc46448cf519da041428b8b2b085602a452b8f6486e3388405386010f1a1dec2b685730dba0434212842b085e02a434a93e31ebe14bc79b4215810a04041078a8a83eb0664042810103ea1c340424199810a029c300877309c204040cc81890dba04320fac1bd113620c4732806d014e040c33c84e505ba0dc20ccc08100da171c0de889b113220c49228e651d46066478081f505d619e20ccc2630e9e480c31e838c810b021410a838f0332029c38a84e301ea0104054811a821b15b42b781c3021a15242a38b3083d70b7c1768e3a83c308741048d3c833307ac10a8199010a029c252856d0ae611e49f1871500f607847be8ee31bd2138c10685cf1b7e11f499841eb83d60e3c0da878d051219440d18a0f1f664d5223ec5d105be39046eb8e511a8a21940289220887310e45f4443d8ada15bc877438f842a02141c780a688732fac2a38bee882715bc2b8850718da169c6d84215885e07aa0ccc1eb085e021410a8de30e2a3cc42e88ed7014e12941ec88330fee00e42718dbf1c8e08240cc42158b3202120f5c0850ae215cc10a81eb088e3cc20f5c21503d6021405384a50ba210e421e85991b463cac6e587491e2e1a9c36688b123fe21542128f0d0a5e104c006848a887b15c42b984471dad10e610a80850ae215cc21c8749088e3caa21cc5d1014e12941ec882f11260f5c10a80850572102c38a84e2881715c42b98dbf088e391a15cc5d105be3ff210ac1eb010a08dc15c840b0e2a0f2405384e3071611ec6df86a1042a17ac6fd8de11bae00e4013c2df004d08562e880a7094a08541ec8f011c820b7c36888b11116185c30c838d9dba365c70742158ba220a4417888b11261b4416f82150c2e18641c68d971c05102e04281eb046e0f2405384a51bfe3f4478385eb24f20f64414871507161a8420542b9810a1c540f582370792029c252838b0d420ae493c87491bfe3c1c2f583d91052102e44586170c32120215cc1eb046e029c1c586a109c611ec2528fd11e02085401c8942846f1dec3c18763014e15b42b882371b92372c26e8f911f4e13c415c8174846f029c3bd87830ec615bc11b84dd099e373c3a48cf91b6214bc1f5c4251b5108de3bd87830ec615b42b882371b9e3eb46e581751f2e13c415cc2b9074f151c67742b98ae215bc67642378ade1d240ba8db71b9633e4212864482eb))) (q (q (ReplayFast.packedGroup 6 0x2f600392048177001c34f40a7800e1e4a043c007036d021600386bd1f1902063d8871a80eb001c0c0869e80d710d4027806b08c5003e00388bd0805001e007800680db11745d940518b56168c309402fa4f6144c28c8ace8053190434d402780224e12007c087005e003c0148773004e02040369307042e014418c8035285d0146053805109b6009c0148081260e003c3b9813f094a01d475488330fee14d203ac2171aa6171c2418e110fda1be476b4027814e129401487730102009c03a8e751d5220ac8f88029004e1dec3c48719260e009c03a8e75005202040368adb041e352c94880bc80eb00a401380a70ef61e2407380518052009c3bd87890e3d003e0148027014e1dec3c4802f00ea009c05d80a7094a00a4040802f260e083c08087cd1c6e040c2e3856f0ae231b474180e927ce03ac3c481b103da0c3c35d82cb0672381c1e68035010a352c73a83d91c2220a44198e7923ca1fdc028815903ce08cc00741018176009c3c481b1005200bc98381ed061e02042e3806d014e12942b8877309c23cb48e78e751d0638dc1e383d9046a1acc41483f71cf902ee01480bb004e1e240d88029005e4c1c0f6830f0102083c2e380a7094a120c17293e70fea03943e786830d5e1aec0ca40e789b61c6205ece111cf10216014808501771dcc043c029004e029c3bd87891cda1c62042c0270052020403680a70ef615b42b88789005e4c1c10c871f16220e0426d8abb05ca39d203ac4db0e3d00be0148027158100a6017842f010a00a4053802f09ba009c03a8087017635f2043c0870052029c01784dd00ea02f4073810d02020faa086c02f010a10946af4101804e04fc2128e7c817b01d40428029014e00bc26e84db004e0e3405d87491d3a04fc6e740bb9b9204fc74b40758052029c01784db0ef61e0c3b18087099e15b42b7857312d602a4215842515ae01d43a48eab14ae3dda043c029014e00bc26e8027010a133c26d87830ef636c47418d69027e021c05d876315ad021e01480a7005e133c26d8f970e9210bc7c84085814e00a401783e51a82133c26e84db0b32009c25280871cf23cc46d18f171bc60ba401a808504161dba043c0a7005e0f946a080bd017604340428101010d043601a80270052029c01784cf09b6129474185a71f2e37b47c885d104161d2487281e8817b029c014802f099e137426d8db1017a08da080c0e70052029c01784db0ef61e0c3188763020210947ac41018e8e05ac08640e78052029c01784db0ef61e0c31887630ade14bc67c40878176021a05ec02f0852108c01480a709ba16642b785731b4636b431b8da8817710bc0174087810a00a4053802f09ba136c01384a51fa2372474b86a705d2174496088b110aa109421b8f52810b00a4053802f09ba009c252842f084a01d435387491b923a5c7a988cf086d01d60178425085600a405384db0b3215b42b785731e623df47ac852f086a295c68680a90aaa3322017c029004e029c252802f09be134c03a8e751dd23c1c3538085007a174417386cf116220240438dc301761d340c48ea2817700bc0148085007a009c03a80a709a63ba473a84df1e0e0b9c35384a50ba21b3c4588809010e370c0b588b3248a22dc43c855f0a5e3b746cb8e0f0202109c78040879cea06c43c4830d1c824bdc6bb8606810b00a4053802f09be01d478380271cea0b9c03a8d530052029c01784df1e0e134c77486a7004e39d425280310ba208849fc407f815201ea03ac0750052029c01784df094a174c03f933105ce0b4c1718e6b24b63b4203fc21b00eb029c014802f09be009c74e807505be0bb471b925b1cdd01d60178029014e137c0138e9d09a63a0c35384a50c9d00be01380a7017613ac6df807f005e01d41f0808500ea00dc0d880270f1236fc18692f7014e12940438e6b1bfe0bd41ed80e70ae215bc4148809057e1a8461284a2810f06c401387891b7e0c3497b8029014e12942b8856f0b9e48744178893010e039425186a10d9d021e05384a5243a20bc44988330fa2173c01b85110f1a06d42b685630ade15cc0a98113027604f40b681730d9e1b4c14486a50d461d143a485b503ca319405e8d0c80eb009c6df80a7094a36546e78d8f0b9e0b5ca2583d8805f01fc01380a7017613ac6df802f00ea36546e78d8f0d520b5c8a840759b7e009c03a80859d3a38dc2e7821480eb36fc03a82e905aa39aa03acdbf014e12942b685710ade01d407280e70946351473586a1027e173c90e810f105e05ac44992d512d501d603a80a7094a3514735813f02a501d605384a500ea1aa40424075814e12946c0813f057601d2042c5cf243a5124417407f8362009c3c480a7017613ac6df830d010a0f24252856f0ae639d46cf8f071c820ba407386a9034606ac6a9804f027e201c088832d0f961f3c3d988b700fe232c780935d1dba021c3a58e0e8357039c0138e7505d2021497b8de10bd6014417a83e9101647a410881f8834700d46cf402f805e00dc0198d3a805f367c0178d52832b3d3407282cd0d5d040612c863c81d703ac6ca82e31b3103ae17282eb1cdd02ee3848028810b00a42cc8ed7004e39e405384a50ba600e41ef88330fee021424193311b460b9c26f8f30810b009c01485991cf2029c0d885710f1215bc10582211bc6356438492f700ae0c349538d908053) (ReplayFast.packedGroup 6 0x2cc9bc8015210a2dac17282dd229605c489143e1848a015c12e825f232e460c12783e122e21094227834c87c31a1c10f8e65071f0e3c415424580ae09141f0866907fa1a3c23d92d3024a11fe433847d109e2e6a23ec29f0542292223dc6910e96188c1d980250be61c9c177810087fb10b41fe4449a29a0bc483943ed81e60fb221ecb9b054a28421fec05707c219a498243e180ae093c14780c307fa0f821fbc3f70cb10f8601283e087fb10b402b83fd051d10ee3bf87750e310ff60fa92ba87ef0ecc13e85f306a10fa61fb918487c321cc14486530e721b5481a43a58cb20d463d8810e857b0af423c424584a2097402b92f9084e43e4122930b25f622240cf85fd26aa43dc1a889230d22379c21a8a51054a330a1a8c677085e43d401c821f0bca025a122c057004a093c122805725f2093c2168de7069b4f8c15ed2871785091655593111106051c82985f70fd640d204bc5c51005015e04b8057057a30ac0e987110785025e02b825f04a2097415e824f012e44047649049250218ac0884097a012380421680971bcd015e02b824501c2227c615424580ae097c128825d049e10b488090492012148c51c4057985608ec02b8c2a82c3279444d409784a2097c12e9101250e093c5ec816126ae3fec326821d01ae287487e8a190aaa27e202bc057250e094412e8a390d324d549ab88a91c02066c3c08de721fe3fec1a8864d043e035c5068a1d140e28643e989f880af097c12e824f1256058406e936101b20f0c3bc8451048a025c700805722fa460c8bc889d086a47345da424584be094412e91011bce43fc87b84270d0e087c87c84351769058601d824f14724d5c92140578076015c940808d0b520584122405980b20ff2161c80d0e3a176c3d842bd857a0ef46154161804a00b4103816105860e9215ec24f141e210c51c42b381e600b2084c2b3021227b408589e68213041c08489fc856727cc51f81051401095633f876280ff01fc51442498cc2143a00fc01f062601ec9b893b31ac201544a78cb6838f1ccc29d41c38eee1e1c34d4155803a0ff200fc01f015601ea00fc01f00f501fe21d8c0e803f09549d98f7300aa0acc00e815502064fd42ec842501ba1c5400f86130bda1c2c38087110b56139c1f484a302a61e142a0401fa7ea095421593b30e2a071c06e842f003e02a42ec8d6100a6102400d8249003a0554081860f0f4e1c2c34d802909ce1e043c786e70ff629cc0a9849502d20d341aa807f02962db40e183db04be2f2a12acd6127ea17649d9842b00a610242178425087a136c267807b015602a406e82bd07c2007400f801b0e1e1a6c3c0878f0ea6052c29d815304aa0cec0b4443d88564ecc00f843d1ac2014c204807b0c1e4dc4946443da7ea176430987a70052020221dc459182d00d62e8803518ad108e2e685d12165104e25593e2857b504494090490c5602f2040c4990101055603d93b30152009c9fa8f7308564ecc00f805700a61024055842f057a064421187110e021c2c2ec801b0492037421280a9082605542f687bd07d20eb40a941558e16139c388860f0d3600a437386d9029629cc24a8b6d07b605540e18b3f086a4252211d3710f7a183c3d3869b00521e1c24c871a857b10bc05593b30856014c02b8409057a1c3c38a8fcb25190af638787151f961a6c615814a8053198c0144249a73e092460e85a9057a184a159c2b327e9104e9d9805300ae102400d842b00f6104c8288209084602ac5ac442384ba094412f908120ba21ac84c4413a76602a4013440b8ea61a6a204c1250bda0a220e5cba71756145c54541c7832201ea03fc07f1ee64ecc02a807100ae10ac03d81c717b62eac21593b300ae2f6c5d78aed0aaa46ca0e3d3b300ae10ac033840919e62b3c6778b29174e382c2aa888110fe072c3eb9269198e4dc418981c7190d1026205851715ae1024545440b975633f4204c21b0412430438590dd21ae1d2421790da8397086c0e54403946a29241498a1087ef0bc484043ed83560b321f5c62908390fa60d493b300aa014c7b993f500e2139c042853907dd0f9e508845917450f965fe8be487c70ebc05a80a687c34dc43de43db97c62df41458c46879b2afc17882dd2271070e2ba81c287933234641845719150f1e33388c0874f087426b438fa3e210220d1c1cd03450e361f3885e8647146408483230f3a0db42be438b8baa2e821b8c05f00b6021a17bc0ff0d8a0bda196c22526650c3e2e285e525220a8c3024307a3322dac2669332836306c4182c181010d0bae01e80ba85d30ba417590a1098e4222175c4af09624242174d26b21590b5e1d68307060a085c049808685ab1bbc58342d181c2065215fc3ad17a206d40d5860c800f001c45e42bb800e4c02140c0071009071600381c48483001c3044237800e4ee2119c00715e5086600384a0842f001c53240f1800e03c210ac00705a108460038448841f001c9d141f9800e2ae2045c007011507ae00386bc83d3001c74441e5800e4d4a0f0c00725fd06de0038b94836b001c32541b1800e34ca0d5c0070d7d068e00393aa832b001c3a840f9800e03e20b9c0070e4505b6003935882a7001c92b4151800e0a0209ec007240104ee003872c8227001c9584111800e49ca087c0070d59043600392108203001c90d40eb800e0542073c0072469)) (q (ReplayFast.packedGroup 6 0x229c1a788a901c60d4c16380c103be00b21ebc01f05a2093c6e243858f420e821a7c7750b750b563d582d4869b3e74342868704a2444a19fc011267a0dc216bc37103fd0b4600992c485471dfc19e8310851f097c778401380260a3c151930b00f50a8e1478013251e01ec988888303a619c493092b4851f0a8c168828f0cd21934291428f85460b44009828f0f4a4c441eb92650f0219b41a68d8a85a3004c947930b012d0a8e00982a30cd24c2c04b88a9085a148a151c28f251e004c1d9801f049e030c988888303a60f5c3c387790f0219c4437923d16d205441438183004e251c1688d3705460d3a168cb7d05463232164c01f049e09bc3d2875b05530ecc14291ef00b610d2137ce9910de4eb20dfc05b0409058e23182a1054627da031c01b00c5004e00983b3003e093c04688870076101c6a08c3302a5004e137801f0a5a004c3d59261065222d40da4013837e09bc009816304fe148c147416382c606fc092828e837f007c1278163011a09bc0619265278a2f2449d8455070e2a2c5d78b7d15da06fc2398baa82c709bc009827d0a460a3c13e827b003e14b4046826f0766093c0e9926505521eac9b88435014e0b440dc801d004e0dc437486ed0856108419f816909da058a154c3850306353c04385a9268d09be9478013083a1a62027cb9b24662eaa009c01f00261d843ad875f049e0974311826f07aa0ecc326865305520e1c6c2801b0046031c16b8787009e1ce40bd8bf707720b2404384ff0d8d0b5e13783d50766029c14483810bf60812154c0130c9a093c5e180a9049e007c1cb8339002619345e186530ec21d6c3af862304de0f541d987b1014e1c6413e832b0e860c42009c013086e19a4039c42d1151004e12784f9028e3a6423084370766007c1548433039e0e146c280910026006c0638073040a0b5c6d7443383de0a8415189f7064a093c27c814714de007c1cf89fb068204143d580a70dda29a4219847b14d910ce2aa87408553093c27c81470b463a641d9801f05520e146c280910036008c4b382048553118c12784f9028e07bc537801f073e27ec1a087ab036a029c37682a9086611ee1e281b910750aa6082855508fa0aa45e0847b172111f65058a1708f70c643a0446393d20aa454b4461886e093c061887304fa2c6c12780c310e610dc5018e9916d24ad221ec66904de0f541d987a70f62029a21bc01f049e0e840548096886b044c102443394320aa45e2441d812e11d494743fd89920ba21fbc2e9099a4b0a09cc7350b79018e008806281f31b1c07c849102710f860f584ea87af4c443bc8fca874b1fac7b84145828a3f840a19042871f03e495643818dee1bcc2de434f965e041456a434d8f3e09bc1ea86fd04221faa183c629014d0b4637e8707014d0af60488284854f09bc1ea83b30c4609f41d2425d867e024c6c24245963229fc56641bd8eb61d7c05341b98e061c4c0534171834206cc071416f809a056e06b8c6882b341ec80d814122cd013e338804e829317ec4294145828a04fc85340b38f3e1d9204bc47d087901ae102815b0cea021a031c01d0fa9006601280c3003219a498588a702da1d2a02bc4c30282366c0a4883300161f240b7404f8f0e1de40a3861d20a61fac38c404b811a18b495093d3083901262ea862307ed007e02b8025049e0974128825f048a440404b80b30186012486882890412051c39c80c305121e040468d3521a24e2c069804b22e2010c215801f114e038c813834f039a1aec6e1919916d61f12025d0d12716034c13785d302b2483c813404980ae02cc069809704be09741288245220201248b8842b2306358481393c124ca00c4212844f22fa17f48bc843500d60a9c661404984fa030c06983b30ba607d481393c1009203840259179009e516c252830700820b4402f81b0809709f406183b300c60b44183404983ea4f0481385d304fa030c069918301c606e41eb843308a24dd427785d31d8e3b2c0b88e650f72464c8c688291056002c0258049079e2154425918908c2118c2578487091215dc33d85310a661aac92641719cca464c4158575273902ce04b825f04ba0944122910100ae093c059938b02e20af433481250d2611fa0b8d38b230605c48b8801f084a409c8be80d7069a294462781bc82e34344104938b04de174c0ac9027009a035c3dc41599ee61f048bc40b3876609ec13e923f2782056421591711dbe02340598171060f0a041834159a47e4f048138159230506f621a917882b3035c508409784be0974122805704de465c10f83812716434404b80c3051205648f28895037905660fb8159204e4b848bc409784be0974122824f00ae0e049c590d1071e10ac8b88039232e179c10f80970cee0af21c7c25d04be093c8c1869906990e061c0825f04ba091402b91970b8e087c0fa902700620e3c8b8842b204e465c8c1881722f21094416438f83ea409c8cb85c7043e0e3c069846b07af1ee42fe804f22f10e3e0fa9197043e460c3439027232e0e3c6dc438184be0974122824f04a244041eb83810d310f5e12f825d048a093c128910107c20e06215917100ae09ec8cb821f076648fc1c04307860e42121c0c3d7204e465c046842124e236e48be9193105221540598171210a0b9416e914b22460bdc8c484370b2e0e020b8c08d027a061402f81948167) (q (ReplayFast.packedGroup 6 0xcee96183f725a20ba218ecb1518ee0dd46474127824e2baa18ad1910ab645da00cc0ab00310b163d387e0853f0c5457d8c0c8033004c00c8b588347432c106901e82c319a48b241598412087410d8fe882af0cf416540a386e2080a04cc099014600b2014c21d04123fca00cc02907621bbc0d1860f003204ec0ac81570f021a2c346902f0b6e1fac914415780521bbc1d880190276068c307861116d2055c1a841598dde0ec409d860f0c222da43d393af25de0c741a887bf0dce05643349031183a0b140548396803311d43d38029034600640a5c01302961a6a06cc2ed17c50066307861116d21bbc3d383b100261a44345823302020c74817842f084e02a42db932d02c21e5c00c86b7035607ac065831106261c5442384e301b20a7a18ec7a70dde0ec4119868b25de1e5c0d59275080d068e23a829282ff0e840d1839881b3144468382d0805311d43d380130526184430780d9075a4d847e5870112ae00a40a58351013602a41cf40d981b205fa149c7a70d3a076e009814a82ff004c60040d988ea004c06c87a102961fa206cc4750152004c18d83b501b211dc0bf8511053d036606c92d30152004c18d83b50526036419f80a900260c6c1da82fb06760c741cc8209217d03663d381db0ee24c2c334881315564bcc8eb816701b10cfe1da832a85270a4c5ba8af7145e2f5a19dc0130a221e9c16886ed0e36203407385d70dae183c408431b864e0c6c54f42fb98220bec60b4339a356089410690e0863b306c1ba8afc862b0dbc1b68b08861f0c3c111822120490c3e8a48225201d0b465518961182d082e1d4820b05a10bae35d86e685a30ea41068d4685932d5c541831d16a50b1e110820b1fe10aee0f6820102270ea408942a1980248cc60b429f98362a8c6008afd10463042147c2eb058e127200cc68f0baa1a4496985f300310a1e5d78bab0aaa2bb212fd32515dd07be5768a8b175e2df41188baa83cb2a2c5d78b8916fa2eac5d28129076d05d62a9855115e9059e3d883e282c70ebc0434159804a1fac3b241478a8a2d1a07cc0f91ffd04e612c82631ff503e612b902681d7440c12c919c81970ec42de8381035643ea03ec62b014d01263d387170f161e9c38b85dd0efe079200fc36b06ee0de4593401380260124065807d1472231400f80eb06524acc16440eb803e012403e80130196231451c87ab24be067c95991ee803f012403e824f003e004c06588c50f5628e41d985d5002e188c27c87b102e9025e0d5879680fb032c009868b0092007c1278097061e0eb403e8e5f24c20b4419f93928127024c8fb40d984964e842f993a681970124009801f049e0c3c1d980d90e2a3ecc0758b6d128e025c1dc832905760a3c0a0816325f62224065939281d7093c00f80491f66004c380870b0766005c046852d0222051c334866d0e7209f413f88c51a9e059c9e283b906520ce41c3801113f607bc18a80f914de3aec5cf40d9861e0ecc12780130092007c09c87ab24be01f40b181590c060a8407580d90dfe14b412f80a682b3012400f8013061e04e43d5925f00fa058c0cf83b3003602348e38159050e496c5e840eb8092007c009830f02721eac92f807d02c60ecc1278603054203aa03ec19f0f56005c308860f0cd24bec09282bf00fa00449c94139861e0ecc12780130092007c5e1829f0cd201ec672860301d604e406c42a1910e0aea14fc29f054a0a84544429f809227bc14f89e8812f012404b430f80922f32168c3b3022214b414240c787660a2414280bd018e4e6a145c339059616c46a7424384860ce41c0831084a307a41f0406b8c5e16f2024c24f003e004c024806b0516097c1d9825126210a2e03583b30092004c00f930b0cd20946296811082eb1d6c95980a6828b17541a6406ba58a01ac127801f00260124380868b0d1e02a4326839f07c60f54145893680d711d4054806b049e004c0248c2b11761c545b684770cc6007c1dd93bf028a00ec4958c25275e05d4977838d128e0f6c69b828b1562317428b8c5a828b01ac1278013009230ac45d870b03a6007c1dd93bf261e038c453814521c60e7a0a2c353058e077c0a2406b8092004c00f824f0a5a5044824811080934dc461580c30766093c0ab8013003e012412881cd0132060c051806b05124b4c12f406b8be60dc403540498186175455592b305124c44296843d00910946615824f003e0944947425f828e2302128c475070a1eda0b0c60f07c6043c1ce4159880e03620a2c0a5017d045609f8114827314b405e40eb84be05140ac40d9851e094409f894681831e1c3bc871a81370ebc05380e70271004e04d807b003e026c06e801301b24bc428083ad080e054c0c18c2501be0b4482a80eb0181036600992c5049e007c04d803b1a82101c977842f01b2037c06e8013265a0f5c1d687af0fca22a40a993bf07f619943318183017619341cf833b07b6058438684990d720c3c14584f710d2472462c430f95162eac5768a931749058604d842f12560fd45688b3f02c20c3a1ebc01318550d3e3d88716869b08cc32c42eb8e764aa2128c25f04a243ca15dc03b267a0aea168c09b0026093c06c82eb27fe0306009834d128e150c1458c4b15660414586409b8136004c5e6409b81520b4462a82d10c9a0b441eb80131c02007c127839f03a611d4805809b014a) (ReplayFast.packedGroup 6 0x90412383bb1112020411c830b129e03dc3354239814a01ba109c1b50149070e03781590396110c052406f8032005c162819100de056e0e1868d02b6084a0e1c6110032005c16287a71026070c34d92a321f60bac38d42138f4e006400b892d0e3606d4177841f0401056e34681ed0752184400c8017058a1e9c37d828103d2091c1dd810f05b61e5c14392fb033e06b472f833309ea4e5c8fc406f8f4e0644037901502b610ac8b3915b24160b1a0add0c3009a084c8b38019002e0b143d3824f22a6056c34682390e360bbc15a83071032273c0f74239810618443d38019002e19dc0f482390f2d056e8a9916702b6456a037c7a702b2072c376871b08862df43088019002e0b140c884930d1a01bc1dd879705960ad45c48b6f172e0adc71a90bb048209c487444938032005c16287a70d360ef43318080860f00648618213089108e604186fb093a0c1c878886104724562224cb1f1421107e11f82da862f341c18b43b78cd20eda163d0c3202a064412782c70b9a124c451402f805e107a202c61713c10b0e2028446832306442728019002e0b0c00c8017003e13949598691078a161c0cf81a1089247bc5074169803a05a2272c4e50323007c1e2819108e62f0a0c8c01f078a06445e144e5803e11c400f87ad029513862168e26856328445cd82b11759135e315873c899f044c051438f8a0a0e3a161c64105850a6e5ab8b5316a20a6c5aa44a1870e2d521f3c3e7175512760ee824089272e8c22c8baa80d71dfc374806a8893188c3d386110c1e0bbc38d82418482091a0e0c6e503810fb60669320858f0b1c94442cf901e088c16742db8be60b6a1deca8b175614645d24169803605a41b843a18bb2182a192d0fb25450c5e9a3850c861f0bb48a242cf84424102145d01d05be0bc480083ed1fad0a1e990801d0cd501c68ea934700e1091e38286fb021e07a446640a5814a0c5c123420b803228ea00fc01f0d920a1c0098b59182e2f8c1059295101e0b4417d86ed0dba1c7c60d87ab18022ffc392830f07423052105c01f00262d641058c1712ae0a1c2eb828b0032183c21f9015202e0bec36b86dd0dce306c08685470e663052145c01f0df6175c0098b59182e0a1c30985f30be24a2416882fb27621b7460a8c1b0a8e405c10690c4850f058c0098be3064a2a8a0b1c01316b1040623586f0803f007c060871d28c6058c0809015050e0b3c00c8013087d0a1e0b1810122d240548b1871d0f6a0304496801f26ce459c3a4828700321e9c00b843f0e3606d412c87b121e218b414587290aba43ba143c7b50c2617cc9448bae82031c74a3180c1125a007c0808163125a4d9c1438013087e407480b863f20350e8665f83a0850f00640b1828700260b44376871b0f560d4e7ad8c18863f17645d0428796b20064496936703962a2c5d58baf175a14643198ba522d6151c1438cbf1751091e545831917110406167860f02021ba41234317864a0c5c5614163925a030400981630f5606d418f832186420c9418b8a9e86432a0c18c8b52859f10742ea86590c2617bc0de40d981863f5200fc01f059e004c06c431f953a2d4418f8bdc859f26740cc40a598d62adc18f8b7c803f24b41de843d059e0294054801317c6446c00f8dc308910b3e1de819884230d4c167416382c60c8410840d9887e403c06c901c86f71d542254147805615440a3436f86de33341bd8b22880f23ec16e82f121d90fde2d883f686df0dbc6aa40dd85da4922031c07b003203741d6806281bb01ec06e840702a600ec6a0849d0f560f0c00c80ab0925127603d801900c7101c0558062892b072c0f7449398660f8a248c025031211921bbc01306ed122e00c87bd03b6206a1eac1870306021a1bbc3d5124e0a5c4b1435381ee0d4a19dcbc3024a283a174c33b05d2132c1bb448986561ea4377871688ff2a5423f8a708903206c1f1447f950a2a1c3ee8a9888fb004c510447b83b6029a193c013166d058e5f08a9d064e2d4207dc0fb01ee058c1654321864a0c84550447782120abc12244638026086c9164457875a2a340ed8462860f1894183441f883e2b321c2c1db26221ef21b6cc970fb228f422b8a428423498c541406383b6018c3de419986da06641c28c7682a3084491e815088eb043c0de802488c706f4941446188c22e0c504829d16cd11862308295055e312a230ca45052e28c222dc7ab0dde0f6a21ec79f0ecd10de5dd93a488674ab4091431ba5f24a843b642c986360b2220ec5a90b42184a18dc31b17e20c7c550440399d62e941568cc487fb1dfc3ba871687f712bc8dd43f78b4619621f1c01317a63c9c5ac406d9426297c509845b00d90f86945811287b70ca489b43d785da431a1ddc7a707c50a7e28b85b2803f007c14f428b84ca0a2a1dbd3dd0fbd0da6009853e856b16841b44267856a1ac20abc6c302ad07060e09214848f0ebc12341f1802607c212ec26704b904c60988492875f006400b411383da044a10bc3ad042d0e762a7879a8473172c11c436386c615e20dbc61d036d01ae00c801700d50a664468b9d142a0a645b8439988060a541558c50870b0c9c55b438190520f7a1bbc4b307fa468a1bac21d2025025e3d381df0d16025a1b6c19916f90d4e07d808686a31e9c38c434d97ce420c16e911e862b0c54811433f8cc2142a035c6e700d5))))) (q (q (q (ReplayFast.packedGroup 6 0xb1e61f8c370a9e2c1215ed03520a504661b5835f06f232f208bc119022e00b215bc01520a909fe13f8fd4856b0ad41738b72856b0c3c5b942b1965a2ca428b8a76851747543b6828a8557428c8e084b923710a8e217806980c601a2135c0c908a1099e22f92ed067d091e01680c927c905360a684748483138c12884a280d301a438a8247279e02ac32b824700d2175412087a910764acc305839b065606d492782a28483091c03486570e164a1c1208267004210b42554247815602c4034865704d600942ea824f0626191c21680a1015e109c1c580510c161c54385837b071a4f8c1238494838706140e142478346082410e8246853708749164251a3c213b209ccec504a501a609c806904d64a1a034c26b00d1063e5d78b13175501a609c823b0c8e195432b8025027218c418985a50f5633c41e1819f04a201a422a93e3050210dc0c78511069e0a6c22e829518bd0a6e4f88c350a2e126420d8a54831f0a6c22e8cff15aa2cbc1188c8c80d3094401280690a22063c1a7425194b20aac5d5418f8d920ac415a8251031e2cbc1578aec856b33fc1578bae856327fc52e818f147501a60f7806914b20aae1578cfa80d30a6c155806905621e544648f0f18d6041458e42b199fe2c0c65c42ab855e2b5214dc9ff14ba27c41188a3a82eb05d40e7428f8d962eba09cc26b015604e414d424181620902133c4a5023e271209cc1390e1a13841334139851e195c133824f0f5214a4293937506560bfc155824102720c52155c1d118450a3e24482668273047c0f9813919090a0e158828314b60ab4524426784d202c4055842d0caa195c135824f048244d497c8267051d0a0e15782ab1995099e97c85fd04ce4c5414142a5882e4a2a14dc93b05610846180830304220fbc043428fa7c6460480f855b22e90a2e94d81ff22ca016c229428194222eb422e8baa8193032444b427380b61142138c0dd04e605b212fc777125109466468a3b055e2df2107c20f219d05b60b6910e848f3fe41eb8fec84734e548e886c3275108460438347042108de33a831084270f84101420f85b20bb48068225227d01e6293840080ef01dc03c4139991e155c58a407780ee083c2638138841f01dc1fd91a6839f097c5dc41c1959a2e940348a5280f3313403c91a9095246f20afc15f0a7906665a5854b168905be398823682cf059c1e8416d85da44520b3c2ed05b244f207dc0fb059904e6258919e81bb03741f44127842618e2087c55715e103e65cd8a11054a2d62007c445001d031e0038087001e03240164015802a3eba037c08b26f1007e00f865100de40640b14083a0f21a5a00fc06f169e007a037c01f00de0f142ea868b0f5a006400b86510c82059c15e8a0e80df01bc063819880df007c238801f018e01bc384881301f21eb434d87fb14f6149c3088529023e020c132810f0d6a127c147839a821f006414c408382b2007c3d6869b00de1c243fd8a7b018e020a07cc019141d031e1e2801f824e194407c801f0f4e006400b82c527b21a5c03787190cc61264063810f196d031e00f87a70032005c16293d90e321a5c331849900de031c087c4430a55031e00f87a70032005c9a282c527b21c6434b86630932031c0f240f9824e19443d3812719e2210c1c1839108b6007c0b78019002e0b149ec86990d2e1c6422a86630932043c09c80f8824f007c009816f0032049c19d81ad129e0b249a28b58824f1e9c00c845b24be067c0e781250382049a09cc2271fe9049e4218355002600649a28b5316c22a0c5028ae7025215941f28105046203542508b6481f311fc07c812706322e2c5c383631725043e3d3925f039e007c6d78697018e05bc0f740f9971e2e0418c8a94818f006400b86630cca0e92048c34509ad01ae375806a809f04e407c401f8f4e006400f894f0dde0f6c0d6812502b5007e00c816d00320244087804f0d16194400f80c7141d013e0878019009e19a40ad404f821e32dc04883550f4e05bc34d845502b2013a087c0a5021d0706009832107c9049e5c28b7917020704574410f8f4e497c0cf81250122094400c810f0d1609ac00983e5087e0a2a087c7a724be073c12886110c1e05bc00c801700de1bfc093868d021e08e2093c7a724be073c0b7869b0296489c11c40918f4e006400b8843024e1a2c10788890c4602443cb420f803219445074127908632dc12886110c1e1e9c00c80170cee01bc37f801304e21a341dd810f014e08dc399815905360a04444938b024a0ad46278d83035a1e5c107852b094a02c409382468503446c569427190860064409815a84a3183c3d38019002e1c2403781910d1607a4321416d87660eb40ad4065826a01920b2c52504a24e42048c6510032210c138809102da069c0b28125273d09c64448a0e848f452c123900e80cb03340324247848e10148a742478b9600cc9ef4083810609061b7831c80fb504403e8d4e847305640f74213a48e0f720e1c1170302001c016416f82de1444328801e82df1444037c06f27b220320adc399089101be2c2806e81ef40741788fd6818307ac24d4083a28a42fc807914302de452a037c019002e0644162815b00dd02065c08b8515d20cdc5bc406f80de1e9c040892d0182084a040c06f0c22006400b80810dce1aec18580a481031bec0e180830c22006400b82c50f4e) (ReplayFast.packedGroup 6 0x6249af8173003e1c549aa893b01f1012e6f88073030a060400b809f022e0dc402081c303124d7c0b9805b09be137426984a50096109c1fb815f028a01bc02f844c80df4f8c86c806f02da0ad48e8832901f101be87782108097016c26e84311be201cc0c28181002e027c08b83710082070c0c4935f02e6137c269804b03b609aa025c4a500964f8c03793d3212609c45f180eb03464cca037cca907d602f40dc929f1eda0a42011c0410045016e2108073038a137c26e84d3002e010406887150e1e1bfc02d8fcd00be01bc00d8abd0386076c229406f802e010404d80ef00de00b204dc073008204f4011c02300df027c08d405f802e01cc0cf81ad01120334037405b80e610b400b860f0d1a184400f809b04aa071c03e805f033e06b4044805b00df045c037405f80e647bc109801b00be04f2068c42d1f660adc0c2935f030201cc0e284df09ba005c02085e1034203447b8843b253e04cc09c862f0192038a099c017011a00b41b8801f1785034626f8fb30ed6134c15b815f030a4d7c0c08073002e0104381871301a20234016813325be0caa099c371026608dc043827f0121034615b8fb3030a4d7c0c08073038a005c020815d01120d6c06480d106e205c20aec4df09a60adc0af8fb3030a4d7c0c0852900e6071400b80410206021c04f802d0cea0dc411c815d03da0c4c3b585250a5211540d4876b0a5206ca0f6c76b208e083c12d843883672df40b382cd059506a68678bab175e2a2c5d38795053d068615b8073002e010404f81c28273005c7b8843b08a618bc071c1a91f9901ce13080e31f7601cc0098f0904a6010409c84a5096a0972071c07304a63c2413083a903e21fd44188013008204e413984a5098e37447c9407380e606cc0d0842b01c501ce03983b3075a44d2039c78f0efa50540f681f700e63c2412741ed875207b403191e70e2a007a127c24f0cee09843c7877d0d3610ac12982ed0b5a1fc492284211d8a3ed4928863b1eaa1d247a1426187620eb40318cb727e60984747826f07521e3c3be83b3075a351c0a991350b2a094a137c0ab00e50986385826100c61c24055819084c30ecc1d6870b00c644d41d481ed16ee007a12ecdd11f09046608c825d19022fbc1ac8c7484bb1cfc5ef836706e631c20aec15d04720d2a0a2c70f0dfe0512108d1b520660cb48cd41ab83560842123c2471f8e2ba2123c10504c1081e3d58329115907de32881f70032005c320879683ef081c345868f03d207ac21781f6840f1944039c3b3075207b41d6807283ef01dc2718302836f177c26d8eac830f004c10e87fe822b0884172811482a7179c0f887ef23e21fb48f285d30412004c0fb8f4f114500f601e91de824f172c0934075804e014c0088075030a054a0a7c01901563062007c187001e0f52039c48b141d0196031832901460eb40098677057e00640ed80730d221c2c08887150c1e187c05a858d068e10fc04b8be305be0b2403f82fb05a24e1c103813100ca4294123819d015a0e7c9aa40738146076c03940a383b6028c5ec8bc3029e47bc137819f24c1053e0318623118e053c0b8c93b02c5053e74c8623118e028c216801316b22f6413d83b3178636bc43e923d029e4a1c0eb825d010d053e009830a814710b431880130152018c57e84270146188c7008d4f24ca4c5c1878b6516c62d5c1ce8b5e814710b40318171114e3a6418080a3029e24ec0db81588147076c180931103a6028a0a7c0131506018c0ed931103a6034c74c8b630c6202a42168427085e2bf4792827926ca0b640dd8b5b16c2053c20890d7233644243e19032869f137c685407b80f6007a17cc6d505810ae63df9212831729ec1af835126522c3c2c187a3069e062c3b5935b1e6602c438683c105f2069c8f782b8869f4ca42398395069d078601d80df03c10d7e216932886a721d41ef43518162004c0c49329085a2c3c3b587090e1a0d261a48b58869f0e4c5e1434980c636ba1a3c79707f90d161c78086867b0eb402080ba8423084407d433b8b46167c3e34337867a0e7a071c06301c50c861c180fc863b0ca40f241b7836e231a124c6ed0491073e05581da821f043c0e7431980f60642139c4af03c5081ea148273040d0c2e60c8a2908ba305a128c3710291075682a8251023d036e02080a901b5038605580190f79036e06d80e1017505be0ea80c508da038a059c79f061605bc0594315885e1daa188c7810a5a4c42048c1ab0122029a187c01306a50c2e3bc87810ec90c1e1048a228607004c608430180320e1217fc621245d0be61f7834900f90bc617c914105ba42ca176c5d323590a468b69181203e432c1489144825b2fec6088bf3182604b460a42dfa0720b7c80242e197c22d441568bec81fb063c5be409581fa025429b82e085d72a9482642c7a76e0b1a16ccb650aaa2d82166c35f06f22e620d1c2cd034502160428a3309450b36131903685972d7c5b0854716c9096612c90f484b73fdc2ff825b219d0a1697d81bf05090b2682282df200d0b162b285690ad634220bac21b06e9043e0ba810f178d01a6214865100d106a63d8835080eb06a403a411982322fe2159c5af058909fe313827e83bf077c15942bf802e00644b141e5814a0792121c7ab057d06c60ee8242833711542094199808206c203ac19b00e9051e32e81470331)) (q (ReplayFast.packedGroup 6 0x12cc7de415b99de119c66e40ed8e12142204ac21903fa377c0fa8d5080eb2ddc0184055a80607f46ba4037890a121c2c9800507bd00d635980ed091900ce1098ea8806300c421582268063089c1058031006e00cc25280351dfe3bcc2658d9d00aa1fb490f912b1d4101568ff8421007b3cbc76d40358066129401b8227041600c426384b5041e37347db8f87006a1fb441a91ff03fa3cbc78e80951e8900d690f912b1d7d00ce01e80370066096401a82270416108402a8fb704563d1202ac0310b9e0f7c4178877105247fc10585670aca08e42ac8f510e9a186c76587911c5900d601e80370066089c105803100aa056c119825110aa01d42f184210452487411b8f8f10660f3c3fb8df9041a00d20adc03d006e00cc01885cf070101d610580311e3a08e47944055841600c46dd82391b8d00f6113820b00623bfc02a8ef2806f089c1058031006e3bfc779803d00ab2144029c4211db500f601b8d511de6096401884bd099612c47768d9d007a3b9a01bc259006200dc26384b5041e37346b78f87007b4b1c01e805500a6056a01bc227041600dc7db80390456094a01bc20b006201d401b82391af6082c0188037047207d46fc803b04b63ca4127821884b709649a64075844e082c01880390472371c6bd8075289d0966113856b0aca004c239846b01563082129c4211e8908e62e7823884a307f4127c7bb243908a601885cf07be20bc43b8227045608a47c38f451e3a02547cd42438842357211cc353045108de10580311f4a36d479f8037099a08aa119c4cd0ad215946b981411a4108ae7388f2e844f00c410583d3098a089c1158521045221dc41781e284571314113820b07a600c421288510755089e10583d300621d242e484c7097a132c290835d0006479c284842507561a0443842238ad61594162848f1a0508662b585690cb5025627d844108020b1404a8583000d08562b58569107e47fc41b88290bd20fca109c7bb2805084611182211ae9082e018820b085a109c217849707561484262861b098e47fc41481e2841f131c2668dba8417004c2168e0104d215ac2b38427089e307c98b874a806300c47e7842d06f905c679791ed02e107f62b5856927d500c61be80310fda47fc79781fc8063082c01885cd002647ca105c0631afd07f62108f5683f320f479741f180260b82017c02f1049079e055830283af075c0f3419d869a2f8a04dc19d0136458402641c1990a07040fd419d81360aac02684b12139003e0ce800e83db06741a241e1833a0782059c19d016506ae0ce81aa812306740484085833a021209ec19d027903060ce80c0829f06740a740c7833a031a0f5c19d099d05a60ce8168822f067408b41e9833a0f5204bc19d012d079e0ce843483bb067416b41d7833a0dc2003c19d000d07360ce8232838f067410c40f1833a03c20e2c19d0429062e0ce81f881170674045415d833a07aa0a3c19d03d104ee0ce813a82230674088410d833a043205ec19d017902ee0ce80ba814f06740534087833a021a015c1471cf600ac68d85551a2d04b626d933e819f0b9c026405fa50e0f141c381d719624cdc197818b019e1c0c09681db00bd04b63868329070e075c78d818b0a4e0574288801313f63044096854d182901be0ce806e8387162423c41bd85a20a820dcc52505fd04e633492610272247a0d9c21d1fbd033606682af168106c6031893a8353004c40041a38026018c14d8fd8808b01146e14153a34a437c81f8153237d06865668a7102162a120cec3b3075a038203dc01900f5066635c8e38832b17cc192418789f651a20bfc26304ae417a05bc17f2209026e04d80b7099612cc8dd402180420edc14c40e381c64c120bfc26304b105ce0098b7b16b101ce039819881b701cc06d407580e601d20b8c5cb24a105963c5825082bf01cc0ca415d8f46455a06cc01901b1056e0c280730609053e0b284ec829b0a1c951414588ca099a09ec041038504e60ee8242826717c416141178bae127207cc7eb26cd0386070815a81df322c64183c908b2082a075cb7d188e0a5451d40d980c63804075862304d2036407788d9033a05fc32981cd072e03e408b827d036103e607c82690c46036409980ef83a62362075c0ef2506188c13480d901d603e4099c32b032103ae077865304d203ac15e811726821cc421e4117851207f415340f981de38041d9865703b61d2c39881b901de1d2c3988e010cae076c00983b3017a0d22077c269014503ae2ed826909f207742ed879f0c461d5c3d8940f08f503462528432819b296c62f82951759026e05b82aa809b013410e809a809b004c066842b085e108c07580631fc6426c2ec80d10c16415c02680d7030d03ae04d80ef01ae03aa077d0b1085e42cc3408013029e034452d40eb8856426a068c0631fc6087400980d1084600c40f387f1248a42cc33b80eb24a2425a075c0eb084a4242075c0631fc603441d390b281a303440318fe30456089c858907d01c71c540fb40d1802610bc066d22d2121026e0318fe280df02f4088819080bf0e5c1cf83ad0379016e0d6830d037d012e02091f500b6137c00b8073008206040c4818526be027c0b981c3022e0dc46f8804b0ed640d412f864d0ca609ac9f187f9029a1cac398871504e23fbc5be404b89ba012c03981850302005c04f811706e2) (ReplayFast.packedGroup 6 0x12bc6e084df007a3d2c2208bb0807b008c74881151b82010411a93691cc100de019802d0012008c2b58225006e00ec7a28103085a3eda01dc2250ace15a401d84af118620a4415885523e212142cb929c8077118c740403788822e8a019c0070046019c0048033059e0f3c80c40338012001c2b480331d0e13ec5d34033805a001c0188033006a3b7c17282d305c636d472b8eb90082136453a403589a2061a019c02d01ea03fc76f82e505a63632016c009004600c42b4800b001a3be47398ef3044a00b477384d109f6061c1e7849f1bbe04bc71f82f5171900b6005800d1df2008c11285c7001239cc0168d9d006603cc71f82d3006a50b475940338062002c0068d9d09be00da016c2e5027e03a425993e6801300c4004870d001500260118007044e3e7c0048f81064e12bc7cd4009800e00c40048db500823752004c0070012001c461832d10520b748f28e5722be0bdc17983311bdd008e0038031004600b43868d6a805b001c0008031005a1c3478c402d800e00c413a870d06b9008e00080231a9212b413a8e768047008c01685c5000e000401880631ad6355c1088d6f00661fd441881e304e612942648d671a721ae46fe4033800e35ac01882fd09060b4c1718d391a86353402084df14e900b60008f230a1209d46ba4023800200c400580231886148413a8ed48047002c01881b71aa1002e003835d08563bb2003c007005a018c0118d4905ca050c00584c30ad21594009821b27b61fd4436851e8047008c031802d1aea1c2c018402d800e002c261814100a5008e003800b09860c9a005c0010076002c290802304ea3542011c00b0062008c77c80070e1639cc11082e50a42004c02393da804706a40058007028215a42b287f510da147425f8ef28017001c21584c50ad610bc212800b07a60eac72d88450415001e0168033005a001c0c2803d0061001e01680230062001c01ecb770a4201040188dd51b863b9c71f820d0079001e0398041006215ac2b2818903020094003813d1baa03c403a8ee70a423bcc22284a700f2340a039c00100773b542158364805b0004018803b0d72031c02084d9255e01cc043802d011602242818ea703124bb2016c0410062136435c92af0132005c07a8ea50059022601884d90d724abc02080010ad6023c04693690116140c7228e13023a3c2a043c1d125d901ce01884d901ea021c03981852395021e01884d90d724abc04c801701ea37dc020800101120324016822300ba12ec78e40738062136404381a500e5021e01884d90d724abc04c8017008214440008565010e07b409a85030cc205140af8f1d013a062470984bb1d4e095c614409981ea010497684910302061404c80bf026a021a063c03b0006031c06f82130ace15a42b28cef032e33d206fc0df0ad6159c2b4816f025a3372063c0c71a7203b401d856b0ace046c096ccdf091e084c66d411b8002368400184411b4e10b46e3810383f222fa076c0030ad615a42b2815a818f000402c8da0807715a42b2803b0b82078a04ac041003a046c02ac061003a01040c08185018d014e2b485651a42078a01dc4a909763e1a004c4c91f3500162168fa4800300140298001007a20fc41b80948003014c21080550076000441a882901da002479f40ed907221042b585671156164420640099ea23d142e584bb07b1000602984210ad6159c2b481fd04320fcc1f880090002163c1ee882923fe103c6ae81f51bc9014e02a83d300c6014a02ac03b000a15ac2b38569085a109c290835d098a0eac25d80550b22163c20691fb07e101562b585670ad222ac10a83f30012103a029c0050a42146c2e58ed303f9011e3f691ff007b10b4210803d1dfd00ee0238053000a00c421684211dfe3b6c797883f106e500c01d404780aa014c2b585670ad207f41f983f100120004023858f07ba20a48ff840f104e090c0294055906a13f2029c055106a20a402940558062500c0764053800a39942904005800a002e01885df1d5a10ac26a8388800b002c002805308560d72029c005001b010c0968030800b002c00280311dda014c6ce84df0019014e029800b000a3bb47de8857106e083c2b58ef906fe018c6a84053800a1294006803309663bca006c00b000a3bb4290800d006a215c41b82191bbe014c11b8d5080a700c42b493e900771c2477c400d820638fc07980368017001400584a7098a10ac779400b801621644208857106e00142b58095085e10ac1e984c5084a396c1d5400b800a00c42b585670ad23ef42438485001a002c2cd859707f220e4420841500662ddc0298520806f0cd4019cd9d0856000a002c56b0ace15a401984a9006e121c2428005045500de2b5856910ae216c41b882f07e20fcc2c785e8806700cc2578f9b006612bc25b84a5006e00d442b883700a900de01b81fd106a20a46dc8228806f35bc6dd803b006e4da4260403781be055411c4033806620a441a885503fa08647de82328067159c2b48033006d08e61a780308067215c41b81fd043200cc119c23300ab500c10c803100aa1c246e085091bea08de06f92c880ab083c02a403390ae20dc10c81fd006200cc11980630e1235d2119cd6b03ea37ba115c00b0b2624cc1f94229841e3ec2113c70d0061084e26184bb1b75083e3848030841b211401a40798f5201e496d811e8417))) (q (q (ReplayFast.packedGroup 6 0xa465088f4805321f418385d50c15008e00d801500c61eac1518fcb078a00869f181748037194400c801500c6004c0ed80e3078a01fc0ba4015803601a400a83af06ed006e03187ab003e1a446d7401580d2006c032883b0392005200fcfcb078a11e200dc70300d2019402f801588ae2d0a007c0030d31002612381a0800b114c3b683ec8007000c00287a7000e0da2001c00508e210ac00187a708aa006400b868d001e00540048889024a069c0cf81e1003e01bc38080b500f9002600387a70032005c308860f04aa018c037877f016a1ccc004819f037e498400d819100b606e4636852b009613aa00dc60f06261c5418b8119002606f200ac0070f4e006400b86110c1e0014346800f08e210ac001801b0e2a04443808309016a1ccc00a80ad013e217c011806300420b6c19480e08047138c0ae82408043030403b802f1749005600b81110e66095400a8abd104e080c01081c5073e004c163816700522d42010c329141d006e002868d0856184430787a70032005c00d80bd0dfe02d4008807a8037006418c400f8e121c2c18c40058856001c3d38019002e02c405780a10566003c308868d00421c2c00281170df6043439b801b0f4e039c0a6807a80371e9c073813b0566006c14240218042003c34680a1015e02c4238842108d210ac0018063000e008c01586ef0e024a8c00f402b8f4e006400b86110566095405383bb0e36217c399934b04da0e6c10383b9254600c42718077005600a45d24023800e1e9c00c80170c220acc12a802307761c6c01b826d050a0ca41cd40378032005c00382b30c221e9c053873304aa099411f80910f2e1b0427180770056059c64240238c22006400b82ef047e01aa010c0070f4e006400b800f0c220acc12a868d014202bc058842b0e2a02f437f80b50e66018c00f80110036081416d816904ca2674011401b85661e9c00c80170cea0ccc09c809123f10046100814d0195003e05080af016211c4215800308aa003c00387a70d2e006400b85e10dce05ec00882b32426198c07c846f00361b1407082d522ca06c45be832103e5006e12480b88023006400b91df0bc2370c3a9400f8032005c00382b30f4e1a5c3318499242603e423784710006003c00883290dea16942958383035d00468b281b103c9003e003846f01c100263d38019002e19a497191ef077601f2001c46900a6007400d8019002e000c19a813d004d000e02780030e1a1c54215846908e20124029805d00c20074008801900b20c4c2fe80070f4e002427d852505d2008400781e90d2e24ec3fd8bbd17722a3c5bf823115dd008600c83290041003e003876b08560ba4238845512760cac1899357159a2e2c5dc810f048e3e82004c04f00061c5423480070f4e020a001c04f007a10ac23485fd008e002402786fd0f4e00dc210804900a6018400e801b00320164003801700ae063439786e3207a0ce41ff88fd262e13d4033816b0162000c02a824b001d019e215846908e2012402b85fd008e002400c80590672043c0a94057885611a42fe80470f4e00dc00c8007002e1b7c160400f801e0672029c0070f4e32649528696809f11a42fe842b0032016400f404988d217f42158511009e007c7b98048809f006402c8511009e00f6234842b0f4e006400b803c809f144423485fd08e210ac00387a7006e011c3d38019002e0b0449d86df0779012640685f9003d011e3858f73003d00f6024860f0c221a34952844702221c0457f8733003a071c04a814e80770a343cb4037828e1ae433385f4806b006400b8aff067e106457f850b035a2122019d15f09cd00c600c801702ba16f4399862b11120212016c2e5019d008e2c181d8801f2db402780b700ae05fc0d1400180020352006c75d0eb2029a005c3130026002c00681bb020e003c5168a1f0aa614642bd819310fe49a40bc83550b4a42bc513400f80162da40078019001a004c01183231801008e0098b61187a0ab4604400f803207c2006c00b002627ac5b4801300324764557400b894a0c4c009800b001a2ab42a989eb02d6004c00c8aaf11420ab443f8aa124d2074c468817d0f560d541e1400d80260c4c00584a502d6076c0068a2d003230f4156829718122f5c0e980c326220cf45f580d919ca1eac1e181ab042e1c0c37687010a2a40b2006c1070376287c2a98519032615ec43f926902ed002e5418b6120962d4a004c0070f4e1b6c00c801705f1001e21680070ca20a4a003c7a70032005c30781f70d1610bc38a86ff077607343a5809700f6016c8f78194800b175c0a385bc8007060c00740018062000c000870900150006003800906ba001401880030bae00042f88613000600c4382800700120d7433b80190d1a005c08681470f2e18a400981711e7d00261078002800300040018007041e3c62001c00100060d94004842b1da90026004800100063c7400080031cee3c8c011800d1b4213241e5400d800e00040018f19006200342688e771e46008c11280f51dbe000400182e31e423a9a006c00100063c8c01d80228007008c0038009005a0d7428484ad001a14840198003071212bc1934003800e0d7400685210062066401a800301ca13241164033898a00b60048023000e00b401980371f3e00ec7cd4037806600b4004802300ce00c42b580371f623a447c58211022a) (ReplayFast.packedGroup 5 0x16940da800d24de0cda00ac00500c600541948dae802b002c00281b10516005400d83910f56044c1c182a48037002c00281b123aa005433787ab0786067c00e8450802b00140d8800b0516080421084368023001400587ab1099001600d87ab0022497c0cf80150016018c002845125360562002c00b002a004400d806302b24a6c21080048037004400a800b003e11a400d401fa5f21eac1df84370a5a06d200dc00b002a4be43d58011077e018c20e801b00de0d046a7401b80164be43d5801104ca0efa008c01500161eac194801b00224e2c21b801d88420a2a00dc46901c6483200ac00b0ce6199c008c0cd0016018c06281d31f81002e00a800b001e1eac00d83bf002a002c93783c5003e00841c186110032005c159806302b24a8c99086ef17a20074013801109ea1a340ba80ef043a00b407b40218032005c03181db00de0ae405a839e803f002c00a80030b15006e00580150f560ca400d816100061a6a00dc00b002a1eac00d80030295006e00a800b00361eac678870b0e021c5419480190566018c412802b0006163418380ef015e007c8af80350562041408584e71599007e0fd80d7028227c200dc7ab19e21c2c3088027023e0e8c0018019002e1a6c37380af03be0d5a005c0630f56002c678801b0652008c38a801f004e047c9c980ab004220ec9f18306803f006c011870b00a21c54194800b00c6007c01592a30c1617cc9c983a100e20cec00e80d1005213b40e040298f5600a411d402b843a08247e9401f8036008c38587150652002c3d58cf100c6007c1228033191a07ec1e6814115a9007e00d832900161eac67882af052e007c11d802915622c2c0828c468053073c13283110551007e00d80230e161c5400587ab19e2018c08480210b1a4f8c183860b06762efc00f402380161eac6788063005200ac0118477043e06ca015c0ab001500a60d8801b0652002c3d58cf1004e047c0ff802303a6030c19e40238036018c010887d26d64f8a010c7ab004611e41dc8f1a803f32341578a3a8037018c3d5801a8017018c3d5800b00373f2c1e2801f0041002e3d5801b00460ee40ed8063001624ec38a84810385002e3d5801b00460ee41948063001611e423e8f1b00521bac37481490dfa06fc07d8ea50dc100a600d800b0f56008c1dc8013087e11f419481db00c6029c0ab81c30e1a1c5410f82ea801711cc3d5802301a6115400980a90856036c57e800b00521c0c37e84ed03cd00a60ed80a706220f8a011d2870786074c23c401b8652018c009801b10fa1c2c18392a30c16499419d847d087e0b7a00dc01326ca23d200ac0630026005400d80230146)) (q (ReplayFast.packedGroup 4 0x46055800a801b072c01d83bc80130ca438a80070032006c008801f22be02cc09184e9001a19dc0028008803f006400d81f3000a2df200cc01900371c2c4ce4019933a1c5400887ab25be0752008c00b0032007c42180070e161c54194801108564d8c019801a803f007c003899c803f10ac9b2831f00321eac93f801f04ee08f49d2899d04da1c2c18a822f004a0db40028080804b0374002806c803f00644ce870b0e2a0ca400f81f322be026c273800c803f1eac93f846080331eac93f85d9004a2674003870b06520484215801f008a009c08f939300320f0c205819f033610240b684608043010405d400d974a00142014007800e0a8c0054009863a003401085290e1a002408f804d00be008e5be828f174900869dd8bac801b00345d6401b803622ea00fc0b10015003e003800e803b05940a881ea80371de41264019a6c61094021842b0bb20f1c00c82790ffa04cc00b8131019100661e3844a802300440fb80158006204a008c7a7000e4b8a006c03f0017002c0028162801705cc00c8a24800b1eac031800b000a06c4008801503b6003414591d51b5e006c1e1819f0842114200dd1d503b60ee400d831b02022f6200dc28b070e006c97c820103ba0d0c15d401b8c5a024c1a081d6801b00540ed80050f561bbc16a832917a2) (q (ReplayFast.packedGroup 3 0x4a40958023171204dc5d3400380060062006c01b0032002c003826d07720e441c187af007e069c006888f2426115400e81b108e203f2006c01b0032002c003826d07220c4c3d7803f002e1c2c00988bb2416198c0028715277600340f740138032005400d800b04da03ac1c187af0cee004c215868d003e49640c5840707ea0bc430c8039024d007e2348a328037038400ac0190016194400a40198506006c005800514220a745b78019047a09dc1948b7d078a2064140818e80330014005801b14220a745b7823d172e2e2413b8aed15162df405281290031006e00d8ccb000a2eb200dc3b50505006608283610001) (ReplayFast.packedGroup 2 0x4400a80190016006c3d7803f0002210c1e28819070603ac002818f08aa4bd41f340018032003c00d8009000209940054001800e0c4c00c800b003600fc136835507060e441dc800d0042000c34c870b000a006400a800b003600fc5088b9725ce2bb45458001009a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30918 : (runProg 6 (evenMask 217) (s30918,get4 s30918 0) p30918).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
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
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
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
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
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
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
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
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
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
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h24 h36 h70 h76 h82 h84 h88 h90 h100 h102 h110 h124
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s30918 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3519,Z6806,(R u1 Z3 1)⟩,⟨(R Z965 u84 84),Z4761,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z1813 u100 100),(R (R Z5363 u36 36) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2647,Z6298,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z206 1),Z3760,Z7121,(R u1 Z206 1)⟩,⟨Z1174,(R Z4920 u76 76),Z1174,Z1174⟩,⟨Z2089,(R Z5541 u90 90),Z2089,Z2089⟩,⟨(R u24 Z2872 24),Z6471,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z455,(R Z4110 u76 76),Z7442,Z455⟩,⟨Z1370,Z5081,Z1370,Z1370⟩,⟨Z2224,Z5818,Z2224,Z2224⟩,⟨(R u124 Z3106 124),Z6564,(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨(R u70 Z702 70),(R Z4418 u90 90),Z7715,(R u70 Z702 70)⟩,⟨Z1525,(R (R Z5231 u84 84) u90 90),Z1525,Z1525⟩,⟨Z2479,Z6028,Z2479,Z2479⟩,⟨(R u127 Z3254 127),Z6655,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3615,Z6834,(R u65 Z27 65)⟩,⟨(R u18 Z984 18),(R Z4785 u90 90),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨(R u102 (R u70 Z1954 70) 102),Z5393,(R u102 (R u70 Z1954 70) 102),(R u102 (R u70 Z1954 70) 102)⟩,⟨(R u113 Z2732 113),(R Z6334 u110 110),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u102 (R u70 Z283 70) 102),Z3811,Z7162,(R u102 (R u70 Z283 70) 102)⟩,⟨(R u24 Z1194 24),(R Z4941 u76 76),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2134,(R Z5569 u90 90),Z2134,Z2134⟩,⟨Z2912,Z6495,Z2912,Z2912⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4178,(R Z7584 u110 110),(R (R Z509 u76 76) u90 90)⟩,⟨Z1405,Z5137,Z1405,Z1405⟩,⟨(R (R Z2267 u36 36) u60 60),Z5854,(R (R Z2267 u36 36) u60 60),(R (R Z2267 u36 36) u60 60)⟩,⟨(R u124 Z3123 124),Z6590,(R u124 Z3123 124),(R u124 Z3123 124)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4516 u36 36) u100 100),(R Z7755 u110 110),(R u79 Z745 79)⟩,⟨(R Z1552 u90 90),(R Z5267 u84 84),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u113 Z2526 113),Z6135,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3292 127),Z6680,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3665,Z6875,(R u70 (R u65 Z66 65) 70)⟩,⟨Z1058,(R Z4821 u90 90),Z1058,Z1058⟩,⟨Z2004,Z5416,Z2004,Z2004⟩,⟨(R u102 Z2782 102),Z6412,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u79 Z331 79),Z3868,Z7336,(R u79 Z331 79)⟩,⟨(R Z1260 u17 17),(R (R Z4978 u76 76) u90 90),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2150,Z5688,Z2150,Z2150⟩,⟨(R u113 Z2955 113),(R Z6520 u110 110),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z580,(R Z4238 u84 84),Z7632,Z580⟩,⟨Z1482,Z5179,Z1482,Z1482⟩,⟨(R Z2345 u110 110),Z5978,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3183,Z6612,Z3183,Z3183⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4586 u36 36) u100 100),(R Z7845 u110 110),(R u15 Z762 15)⟩,⟨Z1655,(R Z5300 u84 84),Z1655,Z1655⟩,⟨(R u49 Z2542 49),Z6159,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3328,Z6702,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3718,Z7081,(R u65 Z129 65)⟩,⟨(R u24 Z1091 24),Z4884,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R (R Z2052 u36 36) u38 38),Z5489,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u63 Z2826 63),Z6439,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u70 Z394 70),Z4006,Z7389,(R u70 Z394 70)⟩,⟨Z1298,(R Z5047 u76 76),Z1298,Z1298⟩,⟨Z2182,(R (R Z5764 u36 36) u100 100),Z2182,Z2182⟩,⟨Z3008,Z6543,Z3008,Z3008⟩⟩,⟨⟨(R u79 Z656 79),Z4300,Z7677,(R u79 Z656 79)⟩,⟨Z1506,(R Z5204 u84 84),Z1506,Z1506⟩,⟨(R Z2374 u38 38),Z6002,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3221,Z6634,Z3221,Z3221⟩⟩,⟨⟨(R u18 Z875 18),Z4720,(R u18 Z875 18),(R u18 Z875 18)⟩,⟨(R Z1737 u38 38),(R Z5329 u90 90),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2593 u82 82),Z6256,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3456,Z6746,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3553,(R Z6814 u110 110),(R u1 Z8 1)⟩,⟨(R u24 (R u18 Z971 18) 24),(R (R Z4770 u84 84) u90 90),(R u24 (R u18 Z971 18) 24),(R u24 (R u18 Z971 18) 24)⟩,⟨Z1871,Z5369,Z1871,Z1871⟩,⟨(R (R Z2671 u36 36) u60 60),Z6306,(R (R Z2671 u36 36) u60 60),(R (R Z2671 u36 36) u60 60)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3764,Z7131,(R u70 (R u65 Z221 65) 70)⟩,⟨(R Z1180 u88 88),(R (R Z4926 u76 76) u84 84),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2107,(R (R (R Z5546 u36 36) u90 90) u100 100),Z2107,Z2107⟩,⟨Z2880,Z6476,Z2880,Z2880⟩⟩,⟨⟨Z475,Z4126,(R Z7470 u110 110),Z475⟩,⟨Z1388,Z5087,Z1388,Z1388⟩,⟨Z2237,Z5824,Z2237,Z2237⟩,⟨(R u124 Z3111 124),Z6570,(R u124 Z3111 124),(R u124 Z3111 124)⟩⟩,⟨⟨(R u70 Z714 70),Z4444,Z7721,(R u70 Z714 70)⟩,⟨Z1534,(R (R (R Z5237 u36 36) u84 84) u100 100),Z1534,Z1534⟩,⟨(R Z2503 u110 110),Z6112,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨(R u127 Z3258 127),(R Z6660 u110 110),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3632,Z6842,(R u65 Z31 65)⟩,⟨(R u24 Z988 24),(R (R Z4789 u36 36) u100 100),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u102 Z1962 102),Z5399,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u113 Z2743 113),Z6340,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u102 (R u70 Z288 70) 102),Z3823,Z7166,(R u102 (R u70 Z288 70) 102)⟩,⟨(R u24 Z1198 24),(R Z4946 u76 76),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2138,(R Z5574 u90 90),Z2138,Z2138⟩,⟨(R u49 Z2921 49),Z6500,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4192 u84 84),Z7596,(R u15 Z518 15)⟩,⟨(R u124 Z1427 124),(R (R Z5151 u36 36) u100 100),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u124 Z2280 124),Z5863,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u63 Z3140 63),Z6595,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4542,(R Z7765 u110 110),(R u79 Z749 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5272 u36 36) u84 84) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2530 113),Z6140,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 (R u124 Z3296 124) 127),Z6686,(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3689,(R Z6880 u110 110),(R u1 Z89 1)⟩,⟨Z1072,(R (R Z4849 u36 36) u100 100),Z1072,Z1072⟩,⟨Z2022,(R Z5424 u90 90),Z2022,Z2022⟩,⟨(R u102 Z2791 102),Z6418,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u79 Z341 79),Z3879,Z7343,(R u79 Z341 79)⟩,⟨(R Z1282 u90 90),(R Z5008 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2154,(R (R Z5712 u36 36) u100 100),Z2154,Z2154⟩,⟨Z2965,Z6526,Z2965,Z2965⟩⟩,⟨⟨Z588,(R Z4250 u84 84),Z7640,Z588⟩,⟨Z1493,Z5187,Z1493,Z1493⟩,⟨Z2352,Z5983,Z2352,Z2352⟩,⟨Z3194,Z6618,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z767 15),Z4640,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5311 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2546 49),Z6164,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3359,Z6707,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z158,Z3727,Z7100,Z158⟩,⟨(R u70 Z1112 70),Z4891,(R u70 Z1112 70),(R u70 Z1112 70)⟩,⟨(R u102 Z2059 102),(R Z5510 u90 90),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u127 Z2841 127),Z6446,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4034,Z7411,(R u1 Z415 1)⟩,⟨Z1304,(R (R Z5059 u84 84) u90 90),Z1304,Z1304⟩,⟨Z2186,(R (R Z5770 u36 36) u100 100),Z2186,Z2186⟩,⟨(R u127 (R u124 Z3045 124) 127),Z6548,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨Z669,Z4320,Z7681,Z669⟩,⟨Z1510,(R Z5209 u84 84),Z1510,Z1510⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6008,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3227 u110 110),(R Z6639 u110 110),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u18 (R Z888 u17 17) 18),(R (R Z4734 u76 76) u84 84),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z1765,(R Z5335 u90 90),Z1765,Z1765⟩,⟨(R u49 Z2606 49),Z6268,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3465,Z6767,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3572,Z6819,(R u65 Z19 65)⟩,⟨(R u24 Z975 24),(R (R (R Z4774 u36 36) u84 84) u100 100),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R Z1894 u38 38),(R (R Z5375 u36 36) u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u124 Z2684 124),Z6314,(R u124 Z2684 124),(R u124 Z2684 124)⟩⟩,⟨⟨(R u65 Z232 65),Z3773,Z7136,(R u65 Z232 65)⟩,⟨(R u24 Z1186 24),(R (R Z4931 u76 76) u84 84),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2112,(R Z5559 u90 90),Z2112,Z2112⟩,⟨Z2897,Z6483,Z2897,Z2897⟩⟩,⟨⟨Z483,Z4146,Z7482,Z483⟩,⟨Z1393,(R Z5103 u90 90),Z1393,Z1393⟩,⟨Z2242,Z5831,Z2242,Z2242⟩,⟨(R u124 Z3115 124),Z6575,(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4474 u36 36) u100 100),(R Z7727 u110 110),(R u15 Z730 15)⟩,⟨Z1541,(R Z5244 u84 84),Z1541,Z1541⟩,⟨(R u49 Z2510 49),Z6122,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3262 127),Z6668,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3639,Z6847,(R u18 (R u1 Z38 1) 18)⟩,⟨Z1025,(R Z4799 u90 90),Z1025,Z1025⟩,⟨(R (R u102 Z1971 102) u110 110),Z5404,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨Z2753,Z6346,Z2753,Z2753⟩⟩,⟨⟨(R u102 (R u70 Z293 70) 102),Z3842,Z7171,(R u102 (R u70 Z293 70) 102)⟩,⟨(R u24 Z1202 24),(R (R (R Z4956 u36 36) u76 76) u100 100),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2142,(R Z5581 u90 90),Z2142,Z2142⟩,⟨(R u49 Z2930 49),Z6508,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4206 u84 84),Z7618,(R u79 Z551 79)⟩,⟨Z1464,(R (R Z5156 u36 36) u100 100),Z1464,Z1464⟩,⟨Z2301,Z5883,Z2301,Z2301⟩,⟨(R u127 Z3154 127),Z6600,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4564 u36 36) u100 100),Z7811,(R u79 Z753 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5285 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2534 113),Z6148,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3300 127),(R Z6691 u110 110),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3694,Z7061,(R u1 Z104 1)⟩,⟨(R u24 (R u18 Z1077 18) 24),(R (R Z4860 u36 36) u100 100),(R u24 (R u18 Z1077 18) 24),(R u24 (R u18 Z1077 18) 24)⟩,⟨Z2028,(R (R Z5454 u36 36) u100 100),Z2028,Z2028⟩,⟨(R u102 Z2795 102),Z6424,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨Z349,Z3886,Z7351,Z349⟩,⟨Z1287,(R (R (R Z5016 u36 36) u76 76) u100 100),Z1287,Z1287⟩,⟨Z2165,Z5734,Z2165,Z2165⟩,⟨Z2990,Z6532,Z2990,Z2990⟩⟩,⟨⟨Z618,Z4262,Z7646,Z618⟩,⟨Z1497,(R (R Z5194 u84 84) u90 90),Z1497,Z1497⟩,⟨Z2360,Z5991,Z2360,Z2360⟩,⟨Z3200,Z6623,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z788 79),Z4680,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5316,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6234,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3420,Z6712,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3742,Z7106,(R Z167 u36 36)⟩,⟨(R u24 Z1130 24),(R (R Z4904 u76 76) u84 84),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u102 Z2070 102),(R Z5521 u90 90),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u127 Z2850 127),Z6454,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4056 u76 76) u84 84),Z7429,(R u65 Z437 65)⟩,⟨(R u18 Z1308 18),(R Z5069 u84 84),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2191,(R (R Z5776 u36 36) u100 100),Z2191,Z2191⟩,⟨(R u127 Z3056 127),(R Z6554 u110 110),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z684,Z4348,Z7695,Z684⟩,⟨Z1514,(R Z5215 u84 84),Z1514,Z1514⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6016 u110 110),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3239 63),Z6644,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z934,(R (R (R Z4741 u36 36) u76 76) u100 100),Z934,Z934⟩,⟨(R Z1786 u36 36),Z5341,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2623 113),Z6276,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3491,Z6774,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3596,Z6826,(R u65 Z23 65)⟩,⟨Z980,(R Z4780 u84 84),Z980,Z980⟩,⟨(R u102 Z1901 102),(R (R Z5379 u36 36) u100 100),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2707 49),Z6323,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u70 Z275 70),Z3795,Z7156,(R u70 Z275 70)⟩,⟨(R u24 Z1190 24),(R (R Z4936 u76 76) u84 84),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2121,(R Z5565 u90 90),Z2121,Z2121⟩,⟨(R Z2908 u88 88),Z6490,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z503,Z4168,Z7573,Z503⟩,⟨Z1397,(R Z5112 u90 90),Z1397,Z1397⟩,⟨Z2255,Z5844,Z2255,Z2255⟩,⟨(R u124 Z3119 124),Z6583,(R u124 Z3119 124),(R u124 Z3119 124)⟩⟩,⟨⟨(R u15 Z741 15),Z4504,Z7732,(R u15 Z741 15)⟩,⟨(R Z1548 u90 90),(R Z5257 u84 84),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u49 Z2516 49),Z6128,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3272 63),(R Z6674 u110 110),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3645,Z6868,(R u18 (R u1 Z45 1) 18)⟩,⟨(R Z1046 u17 17),Z4810,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z1983,Z5409,Z1983,Z1983⟩,⟨(R Z2776 u38 38),Z6406,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u15 Z315 15),Z3849,Z7305,(R u15 Z315 15)⟩,⟨Z1248,(R (R Z4972 u76 76) u90 90),Z1248,Z1248⟩,⟨Z2146,(R (R Z5616 u36 36) u100 100),Z2146,Z2146⟩,⟨(R u113 Z2946 113),Z6515,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4216 u36 36) u84 84) u100 100),Z7626,(R Z562 u76 76)⟩,⟨Z1478,Z5174,Z1478,Z1478⟩,⟨Z2340,Z5959,Z2340,Z2340⟩,⟨(R u127 Z3165 127),Z6607,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z758,(R (R Z4574 u36 36) u100 100),(R Z7833 u110 110),Z758⟩,⟨Z1644,(R Z5294 u84 84),Z1644,Z1644⟩,⟨(R u113 Z2538 113),(R Z6154 u110 110),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3322,(R Z6696 u110 110),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3701,Z7069,(R u65 Z118 65)⟩,⟨(R u18 Z1083 18),(R (R Z4864 u36 36) u100 100),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z2039,(R (R Z5466 u36 36) u100 100),Z2039,Z2039⟩,⟨Z2801,Z6432,Z2801,Z2801⟩⟩,⟨⟨(R u70 Z380 70),(R Z3984 u84 84),Z7380,(R u70 Z380 70)⟩,⟨(R u18 Z1293 18),(R Z5037 u76 76),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2172,Z5746,Z2172,Z2172⟩,⟨Z2997,Z6538,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4276 u36 36) u100 100),Z7662,(R u79 Z645 79)⟩,⟨Z1502,(R (R (R Z5198 u36 36) u84 84) u100 100),Z1502,Z1502⟩,⟨(R Z2369 u38 38),Z5996,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3210,Z6628,Z3210,Z3210⟩⟩,⟨⟨(R Z810 u76 76),Z4700,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5324,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2570 113),Z6246,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3437,Z6737,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3747,Z7113,(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1142,(R Z4914 u76 76),Z1142,Z1142⟩,⟨(R Z2081 u100 100),(R Z5535 u90 90),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2862,Z6460,Z2862,Z2862⟩⟩,⟨⟨(R u65 Z447 65),(R Z4096 u76 76),Z7436,(R u65 Z447 65)⟩,⟨Z1356,(R Z5074 u90 90),Z1356,Z1356⟩,⟨Z2214,(R (R Z5782 u36 36) u100 100),Z2214,Z2214⟩,⟨(R u127 Z3063 127),Z6559,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z694,(R (R (R Z4384 u36 36) u90 90) u100 100),Z7703,Z694⟩,⟨Z1518,(R (R Z5223 u84 84) u90 90),Z1518,Z1518⟩,⟨Z2475,Z6022,Z2475,Z2475⟩,⟨(R u127 Z3250 127),Z6650,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z941 u17 17),(R Z4751 u84 84),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1791,Z5352,Z1791,Z1791⟩,⟨(R u113 Z2634 113),Z6287,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3498,Z6778,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3521,Z6807,(R u1 Z4 1)⟩,⟨(R Z966 u84 84),Z4765,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1814 u100 100),Z5365,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2654,Z6300,Z2654,Z2654⟩⟩,⟨⟨(R u1 Z211 1),Z3761,Z7123,(R u1 Z211 1)⟩,⟨(R Z1176 u88 88),(R (R Z4921 u76 76) u84 84),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2095,(R (R (R Z5543 u36 36) u90 90) u100 100),Z2095,Z2095⟩,⟨Z2873,Z6472,Z2873,Z2873⟩⟩,⟨⟨Z459,(R Z4120 u76 76),Z7446,Z459⟩,⟨Z1371,Z5083,Z1371,Z1371⟩,⟨Z2230,Z5819,Z2230,Z2230⟩,⟨(R u124 Z3107 124),Z6566,(R u124 Z3107 124),(R u124 Z3107 124)⟩⟩,⟨⟨(R u70 Z705 70),(R Z4419 u90 90),Z7716,(R u70 Z705 70)⟩,⟨Z1528,(R (R Z5232 u84 84) u90 90),Z1528,Z1528⟩,⟨Z2498,Z6106,Z2498,Z2498⟩,⟨(R u127 Z3255 127),Z6656,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3616,(R Z6835 u110 110),(R u65 Z28 65)⟩,⟨(R u18 Z985 18),Z4786,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R u102 Z1956 102),Z5394,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2733 113),(R Z6336 u110 110),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u70 Z284 70),Z3813,(R Z7163 u110 110),(R u70 Z284 70)⟩,⟨(R u24 Z1195 24),(R (R (R Z4942 u36 36) u76 76) u100 100),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2135,(R Z5571 u90 90),Z2135,Z2135⟩,⟨(R u49 Z2914 49),Z6496,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z510 u90 90),Z4186,Z7586,(R Z510 u90 90)⟩,⟨Z1406,(R (R Z5138 u36 36) u100 100),Z1406,Z1406⟩,⟨Z2269,Z5856,Z2269,Z2269⟩,⟨Z3124,Z6591,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z746 79),Z4526,Z7758,(R u79 Z746 79)⟩,⟨Z1553,(R (R (R Z5269 u36 36) u84 84) u100 100),Z1553,Z1553⟩,⟨(R u113 Z2527 113),Z6136,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3293 127),Z6682,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3666,Z6876,(R u70 (R u65 Z68 65) 70)⟩,⟨Z1064,(R Z4822 u90 90),Z1064,Z1064⟩,⟨Z2009,(R Z5418 u90 90),Z2009,Z2009⟩,⟨Z2783,Z6414,Z2783,Z2783⟩⟩,⟨⟨(R u79 Z334 79),Z3874,Z7338,(R u79 Z334 79)⟩,⟨Z1273,(R (R (R Z4981 u36 36) u76 76) u100 100),Z1273,Z1273⟩,⟨Z2151,(R (R Z5709 u36 36) u100 100),Z2151,Z2151⟩,⟨(R u113 Z2956 113),Z6522,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z581,(R Z4240 u84 84),Z7633,Z581⟩,⟨Z1483,Z5182,Z1483,Z1483⟩,⟨Z2347,Z5979,Z2347,Z2347⟩,⟨Z3188,(R Z6614 u110 110),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4588 u36 36) u100 100),(R Z7851 u110 110),(R u15 Z763 15)⟩,⟨(R Z1656 u88 88),(R Z5304 u84 84),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2543 49),Z6160,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3351,Z6703,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3722,Z7096,(R u65 Z130 65)⟩,⟨(R u18 Z1094 18),Z4885,(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R (R Z2053 u36 36) u38 38),Z5491,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z2834 127),Z6440,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4010 u36 36) u100 100),Z7391,(R Z404 u88 88)⟩,⟨(R u18 Z1299 18),(R Z5050 u76 76),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R Z2183 u110 110),(R (R Z5765 u36 36) u100 100),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R Z3016 u90 90),Z6544,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u79 Z657 79),Z4302,(R Z7678 u110 110),(R u79 Z657 79)⟩,⟨Z1507,(R Z5205 u84 84),Z1507,Z1507⟩,⟨Z2401,Z6003,Z2401,Z2401⟩,⟨(R Z3224 u110 110),Z6635,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u18 (R Z885 u17 17) 18),Z4726,(R u18 (R Z885 u17 17) 18),(R u18 (R Z885 u17 17) 18)⟩,⟨(R u102 Z1755 102),(R (R (R Z5330 u36 36) u90 90) u100 100),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2594,Z6260,Z2594,Z2594⟩,⟨Z3458,Z6747,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3555,Z6815,(R u1 Z9 1)⟩,⟨(R u18 Z972 18),(R Z4771 u84 84),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1885,Z5370,Z1885,Z1885⟩,⟨(R (R Z2672 u36 36) u60 60),Z6308,(R (R Z2672 u36 36) u60 60),(R (R Z2672 u36 36) u60 60)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3765,Z7132,(R u70 (R u65 Z225 65) 70)⟩,⟨(R u24 Z1183 24),(R (R (R (R Z4927 u36 36) u76 76) u84 84) u100 100),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2108,(R (R (R Z5547 u36 36) u90 90) u100 100),Z2108,Z2108⟩,⟨Z2886,(R Z6478 u110 110),Z2886,Z2886⟩⟩,⟨⟨Z478,Z4128,Z7472,Z478⟩,⟨Z1389,(R (R Z5092 u36 36) u100 100),Z1389,Z1389⟩,⟨Z2238,Z5825,Z2238,Z2238⟩,⟨(R u124 Z3112 124),Z6571,(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨(R Z720 u110 110),Z4454,(R Z7723 u110 110),(R Z720 u110 110)⟩,⟨Z1535,(R Z5240 u84 84),Z1535,Z1535⟩,⟨(R Z2504 u110 110),Z6118,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨(R u127 Z3259 127),Z6663,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3633,Z6843,(R u65 Z32 65)⟩,⟨(R u24 Z989 24),Z4792,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u102 (R u70 Z1963 70) 102),Z5400,(R u102 (R u70 Z1963 70) 102),(R u102 (R u70 Z1963 70) 102)⟩,⟨(R u113 Z2744 113),Z6342,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u102 (R u70 Z289 70) 102),Z3829,(R Z7168 u110 110),(R u102 (R u70 Z289 70) 102)⟩,⟨(R u24 Z1199 24),(R Z4947 u76 76),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2139,(R Z5577 u90 90),Z2139,Z2139⟩,⟨(R u49 Z2926 49),Z6502,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4194 u84 84),Z7604,(R u15 Z519 15)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5152 u36 36) u100 100),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2290 u76 76) u100 100),Z5865,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u127 Z3151 127),Z6596,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4550,Z7766,(R u79 Z750 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5273 u36 36) u84 84) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2531 113),Z6143,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 (R u124 Z3297 124) 127),Z6687,(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3690,Z6881,(R u1 Z90 1)⟩,⟨Z1074,Z4852,Z1074,Z1074⟩,⟨Z2024,(R Z5428 u90 90),Z2024,Z2024⟩,⟨Z2792,Z6420,Z2792,Z2792⟩⟩,⟨⟨(R u79 Z343 79),Z3880,Z7346,(R u79 Z343 79)⟩,⟨(R Z1283 u90 90),(R (R (R Z5013 u36 36) u76 76) u100 100),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2155,(R (R Z5714 u36 36) u100 100),Z2155,Z2155⟩,⟨Z2984,Z6527,Z2984,Z2984⟩⟩,⟨⟨Z589,(R Z4252 u84 84),Z7641,Z589⟩,⟨Z1494,Z5189,Z1494,Z1494⟩,⟨Z2354,Z5984,Z2354,Z2354⟩,⟨Z3195,Z6619,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z768 15),Z4652,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5313 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2547 49),Z6166,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3412,Z6708,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3729,Z7102,(R Z164 u36 36)⟩,⟨(R u70 Z1122 70),Z4897,(R u70 Z1122 70),(R u70 Z1122 70)⟩,⟨(R u102 Z2060 102),(R (R (R Z5511 u36 36) u90 90) u100 100),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u127 Z2846 127),Z6448,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4038,Z7412,(R u1 Z424 1)⟩,⟨(R u18 Z1305 18),(R Z5062 u84 84),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R Z2187 u110 110),(R (R Z5771 u36 36) u100 100),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u127 (R u124 Z3049 124) 127),Z6550,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨Z671,Z4327,(R Z7683 u110 110),Z671⟩,⟨Z1511,(R Z5210 u84 84),Z1511,Z1511⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6011,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3228 u110 110),(R Z6640 u110 110),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R u18 (R Z889 u17 17) 18),(R Z4735 u76 76),(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨Z1782,(R Z5336 u90 90),Z1782,Z1782⟩,⟨(R u49 Z2610 49),Z6270,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3467,Z6768,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3579,Z6822,(R u65 Z20 65)⟩,⟨(R u24 Z976 24),(R Z4776 u84 84),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R Z1896 u38 38),(R (R Z5376 u36 36) u100 100),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6315,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨(R u65 Z237 65),Z3774,Z7144,(R u65 Z237 65)⟩,⟨(R u24 Z1187 24),(R (R Z4932 u76 76) u84 84),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2113,(R Z5561 u90 90),Z2113,Z2113⟩,⟨Z2902,Z6484,Z2902,Z2902⟩⟩,⟨⟨Z484,(R (R Z4150 u36 36) u100 100),Z7486,Z484⟩,⟨Z1394,(R Z5104 u90 90),Z1394,Z1394⟩,⟨Z2243,Z5834,Z2243,Z2243⟩,⟨(R u124 Z3116 124),Z6576,(R u124 Z3116 124),(R u124 Z3116 124)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4476 u36 36) u100 100),(R Z7728 u110 110),(R u15 Z731 15)⟩,⟨Z1542,(R Z5246 u84 84),Z1542,Z1542⟩,⟨(R u49 Z2511 49),Z6123,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3263 127),Z6670,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3641,(R Z6865 u110 110),(R u1 Z39 1)⟩,⟨Z1026,Z4802,Z1026,Z1026⟩,⟨Z1977,Z5405,Z1977,Z1977⟩,⟨Z2768,Z6348,Z2768,Z2768⟩⟩,⟨⟨(R u70 Z294 70),Z3845,Z7172,(R u70 Z294 70)⟩,⟨(R u24 Z1204 24),(R Z4963 u76 76),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2143,(R Z5583 u90 90),Z2143,Z2143⟩,⟨(R u49 Z2932 49),Z6510,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4208 u84 84),(R Z7623 u110 110),(R u79 Z555 79)⟩,⟨Z1465,Z5167,Z1465,Z1465⟩,⟨Z2302,Z5890,Z2302,Z2302⟩,⟨(R u127 Z3162 127),Z6602,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4566 u36 36) u100 100),(R Z7823 u110 110),(R u79 Z754 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5288 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2535 113),Z6150,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3317,(R Z6692 u110 110),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3696,(R Z7064 u110 110),(R u65 Z115 65)⟩,⟨(R u24 Z1078 24),(R (R Z4861 u36 36) u100 100),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2029,Z5457,Z2029,Z2029⟩,⟨(R u102 Z2796 102),Z6428,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z353,Z3978,Z7359,Z353⟩,⟨(R u18 Z1290 18),(R (R (R Z5017 u36 36) u76 76) u100 100),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2166,Z5735,Z2166,Z2166⟩,⟨(R Z2991 u60 60),Z6534,(R Z2991 u60 60),(R Z2991 u60 60)⟩⟩,⟨⟨(R u15 Z621 15),Z4266,Z7647,(R u15 Z621 15)⟩,⟨Z1499,(R Z5195 u84 84),Z1499,Z1499⟩,⟨Z2361,Z5992,Z2361,Z2361⟩,⟨Z3201,Z6624,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z792 79),Z4694,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5317 u36 36) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6236,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3432,Z6732,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3743,Z7107,(R (R Z188 u76 76) u84 84)⟩,⟨(R u24 Z1135 24),(R Z4905 u76 76),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨(R u102 Z2071 102),(R Z5525 u90 90),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u127 Z2852 127),Z6455,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4058 u76 76),Z7432,(R u65 Z440 65)⟩,⟨Z1341,(R Z5070 u84 84),Z1341,Z1341⟩,⟨Z2203,(R (R Z5778 u36 36) u100 100),Z2203,Z2203⟩,⟨(R u127 Z3057 127),(R Z6555 u110 110),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z690,(R Z4374 u90 90),Z7696,Z690⟩,⟨Z1515,(R Z5219 u84 84),Z1515,Z1515⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6018,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3247 63),Z6646,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z935,(R Z4744 u76 76),Z935,Z935⟩,⟨(R Z1787 u36 36),(R (R Z5342 u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2624 113),(R Z6280 u110 110),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3493,(R Z6775 u110 110),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3602,Z6827,(R u65 Z24 65)⟩,⟨(R u24 (R u18 Z981 18) 24),(R Z4781 u84 84),(R u24 (R u18 Z981 18) 24),(R u24 (R u18 Z981 18) 24)⟩,⟨Z1911,(R (R Z5381 u36 36) u100 100),Z1911,Z1911⟩,⟨(R u49 Z2719 49),Z6324,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u102 (R u70 Z277 70) 102),Z3799,Z7157,(R u102 (R u70 Z277 70) 102)⟩,⟨(R u24 Z1191 24),(R Z4937 u76 76),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2130,(R Z5566 u90 90),Z2130,Z2130⟩,⟨(R Z2909 u88 88),Z6491,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4172,Z7577,(R (R Z506 u76 76) u90 90)⟩,⟨Z1399,(R Z5114 u90 90),Z1399,Z1399⟩,⟨(R (R Z2263 u36 36) u60 60),Z5846,(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,⟨(R u124 Z3120 124),Z6584,(R u124 Z3120 124),(R u124 Z3120 124)⟩⟩,⟨⟨(R u79 Z742 79),Z4510,(R Z7750 u110 110),(R u79 Z742 79)⟩,⟨(R Z1549 u90 90),(R (R (R Z5258 u36 36) u84 84) u100 100),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2518 49),Z6130,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3273 63),(R Z6675 u110 110),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3651,(R Z6870 u110 110),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1048 u17 17),(R (R (R Z4816 u36 36) u90 90) u100 100),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z1989,Z5411,Z1989,Z1989⟩,⟨(R Z2777 u38 38),Z6408,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u15 Z318 15),Z3854,Z7320,(R u15 Z318 15)⟩,⟨(R Z1256 u17 17),(R (R Z4974 u76 76) u90 90),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z2147,Z5639,Z2147,Z2147⟩,⟨(R u113 Z2947 113),Z6516,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z568,(R Z4230 u84 84),(R Z7628 u110 110),Z568⟩,⟨Z1479,Z5175,Z1479,Z1479⟩,⟨(R Z2342 u110 110),Z5960,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3166 127),Z6608,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4576 u36 36) u100 100),Z7836,(R u15 Z759 15)⟩,⟨Z1645,(R Z5295 u84 84),Z1645,Z1645⟩,⟨(R u113 Z2539 113),(R Z6155 u110 110),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3324,(R Z6698 u110 110),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3703,Z7071,(R u65 Z126 65)⟩,⟨Z1085,(R (R Z4865 u36 36) u100 100),Z1085,Z1085⟩,⟨Z2040,(R (R Z5467 u36 36) u100 100),Z2040,Z2040⟩,⟨Z2806,(R Z6434 u110 110),Z2806,Z2806⟩⟩,⟨⟨(R u70 Z383 70),Z3986,Z7381,(R u70 Z383 70)⟩,⟨Z1294,(R Z5038 u76 76),Z1294,Z1294⟩,⟨Z2176,(R (R Z5761 u36 36) u100 100),Z2176,Z2176⟩,⟨(R u124 Z3002 124),Z6539,(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u79 Z646 79),Z4288,Z7668,(R u79 Z646 79)⟩,⟨Z1503,(R Z5200 u84 84),Z1503,Z1503⟩,⟨(R Z2370 u38 38),Z5998,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3212,Z6630,Z3212,Z3212⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4708,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5326,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2572 113),Z6248,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3451,Z6738,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z3756,Z7116,(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1167,(R Z4916 u76 76),Z1167,Z1167⟩,⟨Z2083,(R Z5536 u90 90),Z2083,Z2083⟩,⟨(R u24 Z2869 24),Z6462,(R u24 Z2869 24),(R u24 Z2869 24)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4098 u76 76),Z7437,(R u65 Z449 65)⟩,⟨Z1362,Z5077,Z1362,Z1362⟩,⟨Z2217,(R (R Z5783 u36 36) u100 100),Z2217,Z2217⟩,⟨(R u124 Z3099 124),Z6560,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R Z695 u6 6),(R Z4396 u90 90),Z7707,(R Z695 u6 6)⟩,⟨Z1519,(R (R Z5224 u84 84) u90 90),Z1519,Z1519⟩,⟨Z2476,Z6023,Z2476,Z2476⟩,⟨(R u127 Z3251 127),Z6651,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z960,Z4752,Z960,Z960⟩,⟨Z1808,(R (R Z5353 u36 36) u100 100),Z1808,Z1808⟩,⟨(R u113 Z2635 113),Z6288,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3500,Z6782,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3524,Z6811,(R u1 Z5 1)⟩,⟨(R Z967 u84 84),(R Z4768 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1815 u100 100),Z5366,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2668 u36 36) u60 60),Z6302,(R (R Z2668 u36 36) u60 60),(R (R Z2668 u36 36) u60 60)⟩⟩,⟨⟨(R u1 Z212 1),Z3762,Z7126,(R u1 Z212 1)⟩,⟨(R Z1177 u88 88),(R (R (R Z4923 u76 76) u84 84) u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2104,(R (R (R Z5544 u36 36) u90 90) u100 100),Z2104,Z2104⟩,⟨(R u24 Z2875 24),Z6474,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z471,(R Z4122 u84 84),Z7451,Z471⟩,⟨Z1375,Z5084,Z1375,Z1375⟩,⟨Z2231,Z5822,Z2231,Z2231⟩,⟨(R u124 Z3108 124),Z6567,(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨(R u70 Z708 70),Z4426,Z7717,(R u70 Z708 70)⟩,⟨Z1529,(R (R Z5234 u84 84) u90 90),Z1529,Z1529⟩,⟨(R Z2501 u110 110),Z6108,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨(R u127 Z3256 127),(R Z6658 u110 110),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3618,Z6836,(R u65 Z29 65)⟩,⟨(R u18 Z986 18),Z4787,(R u18 Z986 18),(R u18 Z986 18)⟩,⟨(R u102 (R u70 Z1957 70) 102),Z5397,(R u102 (R u70 Z1957 70) 102),(R u102 (R u70 Z1957 70) 102)⟩,⟨(R u113 Z2738 113),Z6338,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u102 (R u70 Z286 70) 102),Z3814,Z7164,(R u102 (R u70 Z286 70) 102)⟩,⟨(R u24 Z1196 24),(R Z4944 u76 76),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2136,(R Z5572 u90 90),Z2136,Z2136⟩,⟨(R u49 Z2917 49),Z6498,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4188,Z7587,(R (R Z511 u76 76) u90 90)⟩,⟨Z1408,Z5141,Z1408,Z1408⟩,⟨(R u124 Z2271 124),Z5857,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u63 Z3127 63),Z6592,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4534,(R Z7759 u110 110),(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5270 u36 36) u84 84) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2528 113),Z6138,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3294 127),Z6683,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3668,Z6877,(R u65 Z70 65)⟩,⟨Z1070,(R Z4823 u90 90),Z1070,Z1070⟩,⟨Z2010,(R Z5419 u90 90),Z2010,Z2010⟩,⟨(R u102 Z2787 102),Z6415,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u79 Z335 79),Z3875,(R Z7339 u110 110),(R u79 Z335 79)⟩,⟨Z1274,(R (R (R Z5002 u36 36) u76 76) u100 100),Z1274,Z1274⟩,⟨Z2152,(R (R Z5710 u36 36) u100 100),Z2152,Z2152⟩,⟨(R u113 Z2958 113),Z6524,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z585,(R Z4242 u84 84),Z7636,Z585⟩,⟨Z1491,Z5183,Z1491,Z1491⟩,⟨Z2349,Z5980,Z2349,Z2349⟩,⟨Z3189,(R Z6615 u110 110),Z3189,Z3189⟩⟩,⟨⟨(R u15 Z764 15),Z4634,Z7852,(R u15 Z764 15)⟩,⟨(R Z1657 u88 88),(R Z5307 u84 84),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2544 49),Z6162,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3352,Z6704,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z139,Z3724,Z7097,Z139⟩,⟨(R u70 Z1110 70),Z4886,(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨(R Z2054 u38 38),Z5499,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u127 Z2837 127),Z6442,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z406,(R (R Z4012 u36 36) u100 100),(R Z7392 u110 110),Z406⟩,⟨(R u18 Z1302 18),(R Z5053 u76 76),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R Z2184 u110 110),(R (R Z5768 u36 36) u100 100),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u63 Z3036 63),Z6546,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4310,Z7679,(R u79 Z658 79)⟩,⟨Z1508,(R Z5207 u84 84),Z1508,Z1508⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6004,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3225,Z6636,Z3225,Z3225⟩⟩,⟨⟨(R u18 (R Z886 u17 17) 18),Z4728,(R u18 (R Z886 u17 17) 18),(R u18 (R Z886 u17 17) 18)⟩,⟨(R u102 Z1756 102),(R Z5333 u90 90),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2597 49),Z6263,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3460,Z6764,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3557,Z6817,(R u1 Z12 1)⟩,⟨(R u18 Z973 18),(R Z4772 u84 84),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R Z1892 u38 38),Z5372,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2673 u36 36) u60 60),Z6310,(R (R Z2673 u36 36) u60 60),(R (R Z2673 u36 36) u60 60)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3769,(R Z7133 u110 110),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u24 Z1184 24),(R (R Z4929 u76 76) u84 84),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2109,(R (R (R Z5548 u36 36) u90 90) u100 100),Z2109,Z2109⟩,⟨Z2891,(R Z6480 u110 110),Z2891,Z2891⟩⟩,⟨⟨Z481,(R Z4134 u90 90),(R Z7479 u110 110),Z481⟩,⟨Z1390,Z5099,Z1390,Z1390⟩,⟨Z2240,Z5828,Z2240,Z2240⟩,⟨(R u124 Z3113 124),Z6572,(R u124 Z3113 124),(R u124 Z3113 124)⟩⟩,⟨⟨(R u15 Z726 15),Z4458,Z7725,(R u15 Z726 15)⟩,⟨Z1536,(R Z5241 u84 84),Z1536,Z1536⟩,⟨Z2505,Z6119,Z2505,Z2505⟩,⟨(R u127 Z3260 127),Z6664,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3635,(R Z6844 u110 110),(R u65 Z34 65)⟩,⟨Z990,Z4795,Z990,Z990⟩,⟨(R u102 (R u70 Z1966 70) 102),Z5402,(R u102 (R u70 Z1966 70) 102),(R u102 (R u70 Z1966 70) 102)⟩,⟨(R u113 Z2745 113),Z6343,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u102 (R u70 Z291 70) 102),Z3830,(R Z7169 u110 110),(R u102 (R u70 Z291 70) 102)⟩,⟨(R u24 Z1200 24),(R Z4948 u76 76),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2140,(R Z5578 u90 90),Z2140,Z2140⟩,⟨(R u49 Z2927 49),Z6503,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4200 u84 84) u90 90),Z7607,(R u15 Z531 15)⟩,⟨Z1447,(R (R Z5153 u36 36) u100 100),Z1447,Z1447⟩,⟨Z2295,Z5867,Z2295,Z2295⟩,⟨(R u127 Z3152 127),Z6598,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4558 u36 36) u100 100),Z7768,(R u79 Z751 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5274 u36 36) u84 84) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2532 113),Z6144,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3298 127),Z6688,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3691,Z6882,(R u1 Z91 1)⟩,⟨Z1075,Z4854,Z1075,Z1075⟩,⟨Z2025,(R Z5430 u90 90),Z2025,Z2025⟩,⟨(R u102 Z2793 102),Z6422,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u79 Z344 79),Z3881,(R Z7349 u110 110),(R u79 Z344 79)⟩,⟨(R Z1285 u90 90),(R (R (R Z5014 u36 36) u76 76) u100 100),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2156,(R (R Z5716 u36 36) u100 100),Z2156,Z2156⟩,⟨(R Z2986 u60 60),Z6528,(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨Z590,(R Z4258 u90 90),Z7642,Z590⟩,⟨Z1495,Z5191,Z1495,Z1495⟩,⟨Z2355,Z5987,Z2355,Z2355⟩,⟨Z3196,Z6620,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z786 79),Z4672,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5314,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6167,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3417,Z6710,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3730,Z7104,(R Z165 u36 36)⟩,⟨(R (R Z1124 u82 82) u88 88),Z4898,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2065,(R Z5514 u90 90),Z2065,Z2065⟩,⟨(R u127 Z2847 127),Z6450,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4046,Z7422,(R u1 Z426 1)⟩,⟨(R u18 Z1306 18),(R (R (R Z5063 u36 36) u84 84) u100 100),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R Z2188 u110 110),(R (R Z5774 u36 36) u100 100),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u127 (R u124 Z3050 124) 127),Z6551,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨Z678,(R (R Z4330 u36 36) u100 100),Z7690,Z678⟩,⟨Z1512,(R Z5211 u84 84),Z1512,Z1512⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6012,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R Z3229 u110 110),Z6642,(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨Z917,(R (R Z4737 u76 76) u90 90),Z917,Z917⟩,⟨Z1783,(R Z5337 u90 90),Z1783,Z1783⟩,⟨(R u113 Z2621 113),Z6272,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3488,Z6769,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,Z6824,(R u65 Z21 65)⟩,⟨(R u24 Z977 24),(R Z4777 u84 84),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z1897,(R (R Z5377 u36 36) u100 100),Z1897,Z1897⟩,⟨Z2700,Z6316,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z238 65),Z3793,(R Z7148 u110 110),(R u65 Z238 65)⟩,⟨(R u24 Z1188 24),(R (R Z4933 u76 76) u84 84),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2115,(R Z5562 u90 90),Z2115,Z2115⟩,⟨Z2906,Z6486,Z2906,Z2906⟩⟩,⟨⟨Z485,(R (R Z4152 u36 36) u100 100),Z7488,Z485⟩,⟨Z1395,(R (R (R Z5105 u36 36) u90 90) u100 100),Z1395,Z1395⟩,⟨Z2246,Z5838,Z2246,Z2246⟩,⟨(R u124 Z3117 124),Z6579,(R u124 Z3117 124),(R u124 Z3117 124)⟩⟩,⟨⟨(R u15 Z732 15),Z4498,(R Z7729 u110 110),(R u15 Z732 15)⟩,⟨Z1546,(R Z5247 u84 84),Z1546,Z1546⟩,⟨(R u49 Z2514 49),Z6124,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3267 63),Z6671,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3642,Z6866,(R u18 (R u1 Z43 1) 18)⟩,⟨Z1038,(R (R Z4803 u36 36) u100 100),Z1038,Z1038⟩,⟨Z1978,Z5407,Z1978,Z1978⟩,⟨(R Z2774 u38 38),Z6402,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z300,Z3847,Z7296,Z300⟩,⟨Z1235,(R (R Z4968 u76 76) u90 90),Z1235,Z1235⟩,⟨Z2144,Z5591,Z2144,Z2144⟩,⟨(R u113 Z2940 113),Z6512,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4210 u84 84),Z7624,(R u79 Z556 79)⟩,⟨Z1470,Z5168,Z1470,Z1470⟩,⟨Z2318,Z5915,Z2318,Z2318⟩,⟨(R u127 Z3163 127),Z6603,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4568 u36 36) u100 100),(R Z7827 u110 110),(R u79 Z755 79)⟩,⟨Z1606,(R Z5289 u84 84),Z1606,Z1606⟩,⟨(R u113 Z2536 113),Z6151,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3318,(R Z6694 u110 110),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3697,Z7066,(R u65 Z116 65)⟩,⟨(R u24 Z1080 24),(R (R Z4862 u36 36) u100 100),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2030,Z5463,Z2030,Z2030⟩,⟨(R u102 Z2798 102),Z6430,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u24 Z359 24),Z3980,Z7378,(R u24 Z359 24)⟩,⟨Z1291,(R (R (R Z5018 u36 36) u76 76) u100 100),Z1291,Z1291⟩,⟨Z2170,Z5737,Z2170,Z2170⟩,⟨(R u124 Z2992 124),Z6535,(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u15 Z622 15),Z4270,Z7651,(R u15 Z622 15)⟩,⟨Z1500,(R Z5196 u84 84),Z1500,Z1500⟩,⟨Z2364,Z5994,Z2364,Z2364⟩,⟨Z3203,Z6626,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z793 79),Z4696,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5320,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2568 113),Z6242,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3433,Z6735,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3745,Z7108,(R (R Z189 u76 76) u100 100)⟩,⟨(R u24 Z1136 24),(R (R Z4907 u76 76) u90 90),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨(R u102 Z2072 102),(R Z5531 u90 90),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2855,Z6456,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z441 65),(R Z4060 u76 76),Z7434,(R u65 Z441 65)⟩,⟨Z1343,(R Z5072 u84 84),Z1343,Z1343⟩,⟨Z2204,(R (R Z5779 u36 36) u100 100),Z2204,Z2204⟩,⟨(R u127 Z3061 127),(R Z6556 u110 110),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z692 u6 6),(R Z4378 u90 90),Z7698,(R Z692 u6 6)⟩,⟨Z1516,(R Z5221 u84 84),Z1516,Z1516⟩,⟨Z2465,Z6019,Z2465,Z2465⟩,⟨(R u127 Z3248 127),Z6647,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z939 u17 17),(R Z4747 u76 76),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨(R Z1788 u36 36),Z5345,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2632 113),Z6283,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3495,Z6776,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,Z6828,(R u65 Z25 65)⟩,⟨(R u24 (R u18 Z982 18) 24),(R Z4783 u84 84),(R u24 (R u18 Z982 18) 24),(R u24 (R u18 Z982 18) 24)⟩,⟨Z1923,Z5390,Z1923,Z1923⟩,⟨(R u113 Z2727 113),Z6328,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u70 Z281 70),Z3800,Z7158,(R u70 Z281 70)⟩,⟨(R u24 Z1192 24),(R (R Z4938 u76 76) u90 90),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2131,(R Z5567 u90 90),Z2131,Z2131⟩,⟨(R Z2910 u88 88),Z6492,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R Z507 u76 76),Z4174,Z7581,(R Z507 u76 76)⟩,⟨Z1400,(R (R Z5117 u36 36) u100 100),Z1400,Z1400⟩,⟨(R Z2264 u36 36),Z5849,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u124 Z3121 124),(R Z6587 u110 110),(R u124 Z3121 124),(R u124 Z3121 124)⟩⟩,⟨⟨(R u79 Z743 79),Z4512,Z7752,(R u79 Z743 79)⟩,⟨Z1550,(R Z5261 u84 84),Z1550,Z1550⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6131,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u63 Z3274 63),(R Z6676 u110 110),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3661,Z6873,(R u65 Z63 65)⟩,⟨Z1051,(R Z4818 u90 90),Z1051,Z1051⟩,⟨Z1990,Z5412,Z1990,Z1990⟩,⟨(R Z2778 u38 38),Z6410,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u15 Z320 15),Z3861,Z7321,(R u15 Z320 15)⟩,⟨(R Z1257 u17 17),(R (R Z4975 u76 76) u90 90),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨Z2148,Z5662,Z2148,Z2148⟩,⟨(R u113 Z2952 113),(R Z6518 u110 110),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z577,(R Z4234 u84 84),(R Z7629 u110 110),Z577⟩,⟨Z1480,Z5177,Z1480,Z1480⟩,⟨(R Z2343 u110 110),Z5968,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3175,Z6610,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4578 u36 36) u100 100),(R Z7839 u110 110),(R u15 Z760 15)⟩,⟨(R Z1653 u88 88),(R Z5297 u84 84),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2540 113),(R Z6156 u110 110),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3326,(R Z6699 u110 110),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3704,Z7075,(R u65 Z127 65)⟩,⟨(R u24 (R u18 Z1087 18) 24),(R (R Z4867 u36 36) u100 100),(R u24 (R u18 Z1087 18) 24),(R u24 (R u18 Z1087 18) 24)⟩,⟨Z2050,(R (R Z5469 u36 36) u100 100),Z2050,Z2050⟩,⟨(R u63 Z2811 63),(R Z6436 u110 110),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u70 Z390 70),(R Z3994 u90 90),Z7382,(R u70 Z390 70)⟩,⟨(R u18 Z1296 18),(R Z5043 u76 76),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2177,(R (R Z5762 u36 36) u100 100),Z2177,Z2177⟩,⟨(R u124 Z3003 124),Z6540,(R u124 Z3003 124),(R u124 Z3003 124)⟩⟩,⟨⟨(R u79 Z647 79),Z4296,Z7672,(R u79 Z647 79)⟩,⟨Z1504,(R Z5201 u84 84),Z1504,Z1504⟩,⟨(R Z2372 u38 38),Z5999,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3216,Z6631,Z3216,Z3216⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4712,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5327 u90 90),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2573 113),Z6252,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3452,Z6742,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z3758,Z7117,(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1168,(R Z4917 u76 76),Z1168,Z1168⟩,⟨Z2084,(R Z5537 u90 90),Z2084,Z2084⟩,⟨Z2870,Z6464,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z450 65),(R Z4100 u76 76),(R Z7440 u110 110),(R u65 Z450 65)⟩,⟨Z1364,(R (R Z5078 u36 36) u100 100),Z1364,Z1364⟩,⟨Z2218,(R (R Z5785 u36 36) u100 100),Z2218,Z2218⟩,⟨(R u124 Z3101 124),Z6562,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R Z696 u6 6),(R Z4406 u90 90),Z7710,(R Z696 u6 6)⟩,⟨Z1520,(R (R (R (R Z5225 u36 36) u84 84) u90 90) u100 100),Z1520,Z1520⟩,⟨Z2477,Z6024,Z2477,Z2477⟩,⟨(R u127 Z3252 127),Z6652,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z961,(R Z4754 u90 90),Z961,Z961⟩,⟨Z1809,Z5360,Z1809,Z1809⟩,⟨(R u113 Z2636 113),Z6290,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3506,Z6790,Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3547,Z6813,(R u1 Z7 1)⟩,⟨Z969,(R Z4769 u84 84),Z969,Z969⟩,⟨Z1817,Z5368,Z1817,Z1817⟩,⟨(R Z2670 u36 36),Z6304,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u1 Z213 1),Z3763,Z7127,(R u1 Z213 1)⟩,⟨(R Z1179 u88 88),(R (R Z4925 u76 76) u84 84),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2105,(R (R (R Z5545 u36 36) u90 90) u100 100),Z2105,Z2105⟩,⟨(R u24 Z2878 24),Z6475,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨Z472,(R Z4124 u84 84),Z7459,Z472⟩,⟨Z1376,Z5085,Z1376,Z1376⟩,⟨Z2236,Z5823,Z2236,Z2236⟩,⟨(R u124 Z3110 124),Z6568,(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R u70 Z711 70),(R (R Z4432 u36 36) u100 100),Z7718,(R u70 Z711 70)⟩,⟨Z1530,(R Z5235 u84 84),Z1530,Z1530⟩,⟨(R Z2502 u110 110),Z6110,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨(R u127 Z3257 127),(R Z6659 u110 110),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3620,Z6837,(R u65 Z30 65)⟩,⟨(R u24 Z987 24),Z4788,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u102 (R u70 Z1960 70) 102),Z5398,(R u102 (R u70 Z1960 70) 102),(R u102 (R u70 Z1960 70) 102)⟩,⟨(R u113 Z2739 113),Z6339,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u70 Z287 70),Z3817,Z7165,(R u70 Z287 70)⟩,⟨(R u24 Z1197 24),(R Z4945 u76 76),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2137,(R Z5573 u90 90),Z2137,Z2137⟩,⟨(R u49 Z2920 49),Z6499,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z512,(R Z4190 u84 84),Z7592,Z512⟩,⟨Z1411,Z5147,Z1411,Z1411⟩,⟨(R u124 Z2274 124),Z5859,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u63 Z3128 63),Z6594,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4538,Z7762,(R u79 Z748 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5271 u36 36) u84 84) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2529 113),Z6139,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 (R u124 Z3295 124) 127),Z6684,(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩⟩,⟨⟨⟨Z88,Z3680,(R Z6878 u110 110),Z88⟩,⟨Z1071,Z4842,Z1071,Z1071⟩,⟨Z2015,(R (R (R Z5421 u36 36) u90 90) u100 100),Z2015,Z2015⟩,⟨(R u102 Z2789 102),Z6416,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u79 Z340 79),Z3878,Z7340,(R u79 Z340 79)⟩,⟨Z1280,(R Z5007 u76 76),Z1280,Z1280⟩,⟨Z2153,(R (R Z5711 u36 36) u100 100),Z2153,Z2153⟩,⟨Z2961,Z6525,Z2961,Z2961⟩⟩,⟨⟨Z586,(R Z4244 u84 84),Z7638,Z586⟩,⟨Z1492,Z5186,Z1492,Z1492⟩,⟨Z2351,Z5982,Z2351,Z2351⟩,⟨Z3191,(R Z6616 u110 110),Z3191,Z3191⟩⟩,⟨⟨(R u15 Z765 15),Z4636,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5309 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6163,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3357,Z6706,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z141,Z3726,Z7098,Z141⟩,⟨Z1111,Z4888,Z1111,Z1111⟩,⟨(R u102 Z2058 102),(R Z5509 u90 90),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u127 Z2840 127),Z6444,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4030,Z7395,(R u1 Z414 1)⟩,⟨(R u18 Z1303 18),(R Z5057 u84 84),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R Z2185 u110 110),(R (R Z5769 u36 36) u100 100),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u63 Z3037 63),Z6547,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4312,Z7680,(R u79 Z660 79)⟩,⟨Z1509,(R (R Z5208 u84 84) u90 90),Z1509,Z1509⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6007,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3226 u110 110),(R Z6638 u110 110),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u18 (R Z887 u17 17) 18),(R Z4733 u76 76),(R u18 (R Z887 u17 17) 18),(R u18 (R Z887 u17 17) 18)⟩,⟨(R Z1762 u100 100),(R Z5334 u90 90),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2598 49),Z6264,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3463,Z6766,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3560,Z6818,(R (R u1 Z18 1) u17 17)⟩,⟨(R u18 Z974 18),(R Z4773 u84 84),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R Z1893 u38 38),(R (R Z5374 u36 36) u100 100),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u124 Z2678 124),Z6312,(R u124 Z2678 124),(R u124 Z2678 124)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3771,Z7135,(R u70 (R u65 Z227 65) 70)⟩,⟨(R u24 Z1185 24),(R (R Z4930 u76 76) u84 84),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2110,(R (R (R Z5550 u36 36) u90 90) u100 100),Z2110,Z2110⟩,⟨Z2896,Z6482,Z2896,Z2896⟩⟩,⟨⟨Z482,Z4142,Z7481,Z482⟩,⟨Z1392,(R Z5102 u90 90),Z1392,Z1392⟩,⟨Z2241,Z5829,Z2241,Z2241⟩,⟨(R u124 Z3114 124),Z6574,(R u124 Z3114 124),(R u124 Z3114 124)⟩⟩,⟨⟨(R u15 Z727 15),Z4470,Z7726,(R u15 Z727 15)⟩,⟨Z1540,(R Z5243 u84 84),Z1540,Z1540⟩,⟨(R u49 Z2509 49),Z6120,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3261 127),Z6667,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3637,Z6845,(R u1 Z37 1)⟩,⟨Z1023,Z4796,Z1023,Z1023⟩,⟨(R u102 (R u70 Z1969 70) 102),Z5403,(R u102 (R u70 Z1969 70) 102),(R u102 (R u70 Z1969 70) 102)⟩,⟨Z2750,Z6344,Z2750,Z2750⟩⟩,⟨⟨(R u102 (R u70 Z292 70) 102),Z3831,Z7170,(R u102 (R u70 Z292 70) 102)⟩,⟨(R u24 Z1201 24),(R Z4949 u76 76),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2141,(R Z5580 u90 90),Z2141,Z2141⟩,⟨(R u49 Z2929 49),Z6504,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4202 u84 84),Z7617,(R u79 Z550 79)⟩,⟨Z1452,(R (R Z5154 u36 36) u100 100),Z1452,Z1452⟩,⟨Z2300,Z5870,Z2300,Z2300⟩,⟨(R u127 Z3153 127),Z6599,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4560 u36 36) u100 100),(R Z7808 u110 110),(R u79 Z752 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5276 u36 36) u84 84) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2533 113),Z6146,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3299 127),(R Z6690 u110 110),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3692,Z7057,(R u1 Z92 1)⟩,⟨Z1076,Z4856,Z1076,Z1076⟩,⟨Z2027,Z5436,Z2027,Z2027⟩,⟨Z2794,Z6423,Z2794,Z2794⟩⟩,⟨⟨(R u79 Z346 79),Z3885,Z7350,(R u79 Z346 79)⟩,⟨(R Z1286 u90 90),(R (R (R Z5015 u36 36) u76 76) u100 100),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2164,Z5733,Z2164,Z2164⟩,⟨(R Z2989 u60 60),Z6530,(R Z2989 u60 60),(R Z2989 u60 60)⟩⟩,⟨⟨Z591,(R Z4260 u90 90),Z7644,Z591⟩,⟨Z1496,(R Z5193 u84 84),Z1496,Z1496⟩,⟨Z2358,Z5990,Z2358,Z2358⟩,⟨Z3197,Z6622,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z787 79),Z4678,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5315,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2549 49),Z6168,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3418,Z6711,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3735,Z7105,(R Z166 u36 36)⟩,⟨Z1129,Z4902,Z1129,Z1129⟩,⟨Z2066,(R Z5520 u90 90),Z2066,Z2066⟩,⟨(R u127 Z2849 127),Z6452,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4054 u76 76) u84 84),Z7423,(R u65 Z434 65)⟩,⟨Z1307,(R Z5066 u84 84),Z1307,Z1307⟩,⟨Z2189,(R (R Z5775 u36 36) u100 100),Z2189,Z2189⟩,⟨(R u127 (R u124 Z3051 124) 127),Z6552,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨Z683,(R (R Z4332 u36 36) u100 100),Z7692,Z683⟩,⟨Z1513,(R (R (R Z5212 u36 36) u84 84) u100 100),Z1513,Z1513⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6015 u110 110),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3235 63),Z6643,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z922,(R Z4740 u76 76),Z922,Z922⟩,⟨Z1785,(R Z5339 u90 90),Z1785,Z1785⟩,⟨(R u113 Z2622 113),Z6275,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3489,Z6772,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3595,(R Z6825 u110 110),(R u65 Z22 65)⟩,⟨Z979,(R Z4778 u84 84),Z979,Z979⟩,⟨(R u102 Z1899 102),(R (R Z5378 u36 36) u100 100),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2706 49),Z6320,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3794,Z7151,(R u65 Z239 65)⟩,⟨(R u24 Z1189 24),(R (R Z4934 u76 76) u84 84),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2119,(R Z5563 u90 90),Z2119,Z2119⟩,⟨(R Z2907 u88 88),Z6488,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z492,Z4164,Z7567,Z492⟩,⟨Z1396,(R Z5108 u90 90),Z1396,Z1396⟩,⟨Z2249,Z5843,Z2249,Z2249⟩,⟨(R u124 Z3118 124),Z6580,(R u124 Z3118 124),(R u124 Z3118 124)⟩⟩,⟨⟨(R u15 Z734 15),Z4502,Z7730,(R u15 Z734 15)⟩,⟨(R Z1547 u90 90),(R (R (R Z5248 u36 36) u84 84) u100 100),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u49 Z2515 49),Z6126,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3268 63),Z6672,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3644,Z6867,(R u1 Z44 1)⟩,⟨(R Z1045 u17 17),Z4806,(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨Z1980,Z5408,Z1980,Z1980⟩,⟨Z2775,Z6404,Z2775,Z2775⟩⟩,⟨⟨(R u15 Z308 15),Z3848,Z7304,(R u15 Z308 15)⟩,⟨Z1236,(R (R (R (R Z4969 u36 36) u76 76) u90 90) u100 100),Z1236,Z1236⟩,⟨Z2145,(R (R Z5598 u36 36) u100 100),Z2145,Z2145⟩,⟨(R u113 Z2943 113),Z6514,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4214 u36 36) u84 84) u100 100),Z7625,(R u79 Z557 79)⟩,⟨Z1471,Z5173,Z1471,Z1471⟩,⟨Z2339,Z5942,Z2339,Z2339⟩,⟨(R u127 Z3164 127),Z6604,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4572 u36 36) u100 100),(R Z7829 u110 110),(R u79 Z757 79)⟩,⟨Z1629,(R Z5293 u84 84),Z1629,Z1629⟩,⟨(R u113 Z2537 113),Z6152,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3320,(R Z6695 u110 110),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3699,Z7067,(R u65 Z117 65)⟩,⟨(R u18 Z1081 18),(R (R Z4863 u36 36) u100 100),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z2038,(R (R Z5465 u36 36) u100 100),Z2038,Z2038⟩,⟨(R u102 Z2799 102),Z6431,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u24 Z372 24),(R Z3982 u84 84),(R Z7379 u110 110),(R u24 Z372 24)⟩,⟨Z1292,(R (R (R Z5020 u36 36) u76 76) u100 100),Z1292,Z1292⟩,⟨Z2171,Z5739,Z2171,Z2171⟩,⟨(R u124 Z2994 124),Z6536,(R u124 Z2994 124),(R u124 Z2994 124)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4274 u36 36) u100 100),Z7655,(R u15 Z634 15)⟩,⟨Z1501,(R Z5197 u84 84),Z1501,Z1501⟩,⟨Z2367,Z5995,Z2367,Z2367⟩,⟨Z3208,Z6627,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z794 79),Z4698,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1712,Z5323,Z1712,Z1712⟩,⟨(R u113 Z2569 113),Z6244,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3434,Z6736,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3746,Z7112,(R (R Z190 u84 84) u100 100)⟩,⟨Z1141,(R (R (R Z4911 u36 36) u76 76) u100 100),Z1141,Z1141⟩,⟨Z2076,(R (R (R Z5532 u36 36) u90 90) u100 100),Z2076,Z2076⟩,⟨Z2859,Z6459,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4084 u36 36) u76 76) u100 100),Z7435,(R u65 Z446 65)⟩,⟨Z1355,Z5073,Z1355,Z1355⟩,⟨Z2212,(R (R Z5780 u36 36) u100 100),Z2212,Z2212⟩,⟨(R u127 Z3062 127),Z6558,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z693 u6 6),(R (R (R Z4382 u36 36) u90 90) u100 100),(R Z7701 u110 110),(R Z693 u6 6)⟩,⟨Z1517,(R (R Z5222 u84 84) u90 90),Z1517,Z1517⟩,⟨Z2468,Z6020,Z2468,Z2468⟩,⟨(R u127 Z3249 127),Z6648,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z940 u17 17),(R Z4748 u76 76),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R Z1789 u36 36),Z5349,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2633 113),Z6284,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3496,Z6777,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3614,Z6832,(R u65 Z26 65)⟩,⟨(R u24 (R u18 Z983 18) 24),Z4784,(R u24 (R u18 Z983 18) 24),(R u24 (R u18 Z983 18) 24)⟩,⟨(R u102 Z1951 102),Z5392,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u113 Z2731 113),Z6330,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u102 (R u70 Z282 70) 102),Z3810,(R Z7159 u110 110),(R u102 (R u70 Z282 70) 102)⟩,⟨(R u24 Z1193 24),(R Z4939 u76 76),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2133,(R Z5568 u90 90),Z2133,Z2133⟩,⟨(R Z2911 u88 88),Z6494,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4176,Z7583,(R (R Z508 u76 76) u90 90)⟩,⟨Z1402,Z5127,Z1402,Z1402⟩,⟨(R Z2265 u60 60),Z5853,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R u124 Z3122 124),(R Z6588 u110 110),(R u124 Z3122 124),(R u124 Z3122 124)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4514 u36 36) u100 100),Z7754,(R u79 Z744 79)⟩,⟨(R Z1551 u90 90),(R Z5265 u84 84),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2525 113),Z6132,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 (R u124 Z3291 124) 127),Z6679,(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3663,(R Z6874 u110 110),(R u65 Z65 65)⟩,⟨Z1053,(R Z4819 u90 90),Z1053,Z1053⟩,⟨Z2001,Z5414,Z2001,Z2001⟩,⟨(R Z2779 u38 38),Z6411,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u79 Z328 79),Z3866,Z7332,(R u79 Z328 79)⟩,⟨(R Z1259 u17 17),(R (R Z4976 u76 76) u90 90),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2149,(R (R Z5667 u36 36) u100 100),Z2149,Z2149⟩,⟨(R u113 Z2953 113),(R Z6519 u110 110),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z579,(R Z4236 u84 84),Z7631,Z579⟩,⟨Z1481,Z5178,Z1481,Z1481⟩,⟨(R Z2344 u110 110),Z5970,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3177,Z6611,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4580 u36 36) u100 100),(R Z7843 u110 110),(R u15 Z761 15)⟩,⟨(R Z1654 u88 88),(R Z5298 u84 84),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2541,Z6158,Z2541,Z2541⟩,⟨Z3327,(R Z6700 u110 110),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3716,Z7080,(R u65 Z128 65)⟩,⟨(R u24 (R u18 Z1089 18) 24),Z4880,(R u24 (R u18 Z1089 18) 24),(R u24 (R u18 Z1089 18) 24)⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z5470 u36 36) u100 100),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u63 Z2814 63),Z6438,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u70 Z392 70),Z4002,(R Z7388 u110 110),(R u70 Z392 70)⟩,⟨(R u18 Z1297 18),(R Z5046 u76 76),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2178,(R (R Z5763 u36 36) u100 100),Z2178,Z2178⟩,⟨(R u124 Z3005 124),Z6542,(R u124 Z3005 124),(R u124 Z3005 124)⟩⟩,⟨⟨(R u79 Z648 79),Z4298,Z7673,(R u79 Z648 79)⟩,⟨Z1505,(R Z5203 u84 84),Z1505,Z1505⟩,⟨(R Z2373 u38 38),Z6000,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3218,Z6632,Z3218,Z3218⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4718,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1736 u36 36),(R Z5328 u90 90),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2575 113),Z6255,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3454,Z6745,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z194,Z3759,Z7118,Z194⟩,⟨Z1171,(R Z4918 u76 76),Z1171,Z1171⟩,⟨Z2086,(R Z5538 u90 90),Z2086,Z2086⟩,⟨Z2871,Z6467,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z452 65),(R Z4106 u76 76),Z7441,(R u65 Z452 65)⟩,⟨Z1369,Z5080,Z1369,Z1369⟩,⟨Z2219,(R (R Z5787 u36 36) u100 100),Z2219,Z2219⟩,⟨(R u124 Z3105 124),Z6563,(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨(R Z697 u6 6),(R Z4410 u90 90),(R Z7714 u110 110),(R Z697 u6 6)⟩,⟨Z1522,(R (R Z5228 u84 84) u90 90),Z1522,Z1522⟩,⟨Z2478,Z6027,Z2478,Z2478⟩,⟨(R u127 Z3253 127),Z6654,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z4758 u36 36) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1812 u100 100),Z5362,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2645,Z6292,Z2645,Z2645⟩,⟨Z3517,Z6791,Z3517,Z3517⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30918 ok30918)
