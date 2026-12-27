import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s40894 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326217) (lf 101164465455116) (lf 57349)) (node (lf 10805780625) (lf 12483584058) (lf 10805780625) (lf 10805780625)) (node (lf 8486430125394151096454) (lf 95667980976156) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16712016103) (lf 123159664394326) (lf 16712016103) (lf 16712016103))) (node (node (lf 24740152582155) (lf 3522881) (lf 134151559610406) (lf 24740152582155)) (node (lf 96218744414351) (lf 1080983768276009050) (lf 96218744414351) (lf 96218744414351)) (node (lf 7584096335) (lf 864793387331960876) (lf 7584096335) (lf 7584096335)) (node (lf 132507192107241) (lf 12818939916) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 86321931657349) (lf 3441009) (lf 8117396148228301717546) (lf 86321931657349)) (node (lf 35737953558553) (lf 9150404794865009737744) (lf 35737953558553) (lf 35737953558553)) (node (lf 66526963769369) (lf 1080969471201902644) (lf 66526963769369) (lf 66526963769369)) (node (lf 113643749955258445950812216) (lf 16375513183) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 85837127663781805736280076) (lf 1080953530968047640) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1135012671898730652) (lf 900803493190074392) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 140752589668512) (lf 138550948364346) (lf 140752589668512) (lf 140752589668512)) (node (lf 1056891) (lf 129757338239064) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1597579) (lf 3375389) (lf 9002812825677532119052) (lf 1597579)) (node (lf 10846928735012479320070) (lf 1008911880586788928) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4899512329) (lf 8264979100320919928860) (lf 4899512329) (lf 4899512329)) (node (lf 16040960235) (lf 8265123242996786741326) (lf 16040960235) (lf 16040960235))) (node (node (lf 3154255887) (lf 3178833) (lf 11946098738) (lf 3154255887)) (node (lf 30240126951443) (lf 7084234350616960499728) (lf 30240126951443) (lf 30240126951443)) (node (lf 14698602707) (lf 927851479636181036) (lf 14698602707) (lf 14698602707)) (node (lf 16846332147) (lf 860285395295158292) (lf 16846332147) (lf 16846332147))) (node (node (lf 14429642899) (lf 3375485) (lf 990893079266000952) (lf 14429642899)) (node (lf 16711622809) (lf 8043681215233716191248) (lf 16711622809) (lf 16711622809)) (node (lf 121510733439131) (lf 16912449588) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056315) (lf 122607492595762) (lf 2056315) (lf 2056315))) (node (node (lf 121508719730829) (lf 1116982328255512604) (lf 121508719730829) (lf 121508719730829)) (node (lf 96718788228421268288241696) (lf 102264782405656) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925315) (lf 131954281152576) (lf 1925315) (lf 1925315)) (node (lf 2056439) (lf 11140382728) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1006706695) (lf 3326251) (lf 1098955282677694476) (lf 1006706695)) (node (lf 32438747504683) (lf 13825761358) (lf 32438747504683) (lf 32438747504683)) (node (lf 58829979639883) (lf 123155772080156) (lf 58829979639883) (lf 58829979639883)) (node (lf 13429788191944845590572) (lf 9298240000213807661152) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1140973581) (lf 3227993) (lf 115461338054716) (lf 1140973581)) (node (lf 64324987412501) (lf 9150287701274697891856) (lf 64324987412501) (lf 64324987412501)) (node (lf 16443285653) (lf 1117005965339246636) (lf 16443285653) (lf 16443285653)) (node (lf 13724936101522781798452) (lf 14966669354) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 101715094462613) (lf 864780748316999696) (lf 891820484265033796) (lf 101715094462613)) (node (lf 7010609527555859234970) (lf 8855401004873196158992) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1567320846489067548) (lf 109963377180726) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 68727732084845) (lf 1004411581708681284) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 516111) (lf 136350381572140) (lf 516111) (lf 516111)) (node (lf 1614019) (lf 9150485864056349065240) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 113263120072776) (lf 15906676933) (lf 15906676933)) (node (lf 8658034801) (lf 1044928579017981960) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 9740205143287027277828) (lf 3424565) (lf 6936723450620822208532) (lf 9740205143287027277828)) (node (lf 1351112876580225036) (lf 16644595832) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 7449731147) (lf 900815587817930796) (lf 7449731147) (lf 7449731147)) (node (lf 7449731119) (lf 107764957872136) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013756563) (lf 3195235) (lf 15570108504) (lf 12013756563)) (node (lf 101717107957911) (lf 95667175669776) (lf 101717107957911) (lf 101717107957911)) (node (lf 118211661586583) (lf 131953073193006) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130775) (lf 14094426194) (lf 16712130775) (lf 16712130775))) (node (node (lf 12550627475) (lf 107212584681496) (lf 12550627475) (lf 12550627475)) (node (lf 35738221977645) (lf 8264843990133075312664) (lf 35738221977645) (lf 35738221977645)) (node (lf 1843423) (lf 9298167919530025418806) (lf 1843423) (lf 1843423)) (node (lf 141304224719085) (lf 1099000917913403462) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8191210140627507527822) (lf 123158389325876) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 56630687883271) (lf 8265123213309972791320) (lf 56630687883271) (lf 56630687883271)) (node (lf 16577781927) (lf 8855419050058031251528) (lf 16577781927) (lf 16577781927)) (node (lf 9482761497348356702400) (lf 107758045659144) (lf 9482761497348356702400) (lf 9482761497348356702400))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326221) (lf 9395961868) (lf 77978150488493595035746308)) (node (lf 15100813457) (lf 1008913531397734458) (lf 15100813457) (lf 15100813457)) (node (lf 4899528773) (lf 10469408796) (lf 4899528773) (lf 4899528773)) (node (lf 136904835899593) (lf 123159932829786) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9887580933094851559428) (lf 3227973) (lf 107763548586026) (lf 9887580933094851559428)) (node (lf 1581231) (lf 1080987066810892384) (lf 1581231) (lf 1581231)) (node (lf 6510157841) (lf 1008908577555300396) (lf 6510157841) (lf 6510157841)) (node (lf 16175177961) (lf 882810539720867852) (lf 16175177961) (lf 16175177961))) (node (node (lf 702645114753925252) (lf 3178869) (lf 8560172049193664806954) (lf 702645114753925252)) (node (lf 66524816023605) (lf 8264979093723850162192) (lf 66524816023605) (lf 66524816023605)) (node (lf 12691900403601495359512) (lf 927851479636181044) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 136905775554793) (lf 1004423674323501094) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 103914386186389) (lf 89620667007004) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564735) (lf 1080947480969248792) (lf 1564735) (lf 1564735)) (node (lf 942187) (lf 109964048269376) (lf 942187) (lf 942187)) (node (lf 1007735) (lf 1062977062656868447) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1089541) (lf 3522845) (lf 8560117989505461846028) (lf 1089541)) (node (lf 12282355879) (lf 13422362659) (lf 12282355879) (lf 12282355879)) (node (lf 7047159881) (lf 8265006121918684200988) (lf 7047159881) (lf 7047159881)) (node (lf 16040943819) (lf 9298167932724164952142) (lf 16040943819) (lf 16040943819))) (node (node (lf 5301985295) (lf 3162451) (lf 134152364916786) (lf 5301985295)) (node (lf 133603213631667) (lf 7895891089861657165840) (lf 133603213631667) (lf 133603213631667)) (node (lf 14698569875) (lf 1080973869248479276) (lf 14698569875) (lf 14698569875)) (node (lf 16577880243) (lf 1004411578487455764) (lf 16577880243) (lf 16577880243))) (node (node (lf 7896026202252887867526) (lf 3473789) (lf 8707908139066776682552) (lf 7896026202252887867526)) (node (lf 32439015923739) (lf 9298059812248247402512) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956933029675210) (lf 1008923970718318644) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8255135803) (lf 122607895248952) (lf 8255135803) (lf 8255135803))) (node (node (lf 8117414157133615939724) (lf 102265520603180) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115557171361) (lf 7600923333064909127704) (lf 106115557171361) (lf 106115557171361)) (node (lf 8929278100447367282850) (lf 8855365002464456196160) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2023663) (lf 12616957960) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4765048839) (lf 3359023) (lf 91269397528596) (lf 4765048839)) (node (lf 129205167055019) (lf 14362894422) (lf 129205167055019) (lf 129205167055019)) (node (lf 12175328519691862294538) (lf 8265069172313467502620) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1135039063399416036) (lf 1564767) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10805715085) (lf 3539291) (lf 129754989428796) (lf 10805715085)) (node (lf 64325524299797) (lf 837748699420786704) (lf 64325524299797) (lf 64325524299797)) (node (lf 134154513055892) (lf 1008926169741606956) (lf 134154513055892) (lf 134154513055892)) (node (lf 139104933028069) (lf 12819300408) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 828750302635278484) (lf 10939924496) (lf 1062977062656868440) (lf 828750302635278484)) (node (lf 9224227823600260169882) (lf 8855446040869469945872) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832853149) (lf 117659958689846) (lf 14832853149) (lf 14832853149)) (node (lf 68726792364093) (lf 122608700555332) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1319055) (lf 13087653934) (lf 1319055) (lf 1319055)) (node (lf 1459221259681833026) (lf 119856968712216) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 7047274567) (lf 131954818023496) (lf 7047274567) (lf 7047274567)) (node (lf 8657969217) (lf 909828284765110280) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 5033517067) (lf 3506487) (lf 8117396136133673811988) (lf 5033517067)) (node (lf 1433647) (lf 1008919577168183374) (lf 1433647) (lf 1433647)) (node (lf 61028197556239) (lf 105557411659820) (lf 61028197556239) (lf 61028197556239)) (node (lf 16175194287) (lf 108858027065352) (lf 16175194287) (lf 16175194287))) (node (node (lf 1220629) (lf 3342691) (lf 129757136912476) (lf 1220629)) (node (lf 135801968418983) (lf 900799095143563280) (lf 135801968418983) (lf 135801968418983)) (node (lf 999917328870719638) (lf 900819985864507444) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577781975) (lf 778328) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698373275) (lf 878304192119652376) (lf 14698373275) (lf 14698373275)) (node (lf 68723839311917) (lf 819738698689380376) (lf 68723839311917) (lf 68723839311917)) (node (lf 1843297) (lf 105565599039546) (lf 1843297) (lf 1843297)) (node (lf 141304224653501) (lf 115455096979538) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 4362346525) (lf 864791194952532022) (lf 4362346525) (lf 4362346525)) (node (lf 98531217821732469624815622) (lf 9298167903037351002136) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642343) (lf 9150593976835685220424) (lf 66528037642343) (lf 66528037642343)) (node (lf 3219847) (lf 127550328864776) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335429) (lf 3277077) (lf 134149814779916) (lf 1335429)) (node (lf 352291) (lf 1135009371618508858) (lf 352291) (lf 352291)) (node (lf 5973286983) (lf 7084369465202851627036) (lf 5973286983) (lf 5973286983)) (node (lf 16712081641) (lf 131956428636256) (lf 16712081641) (lf 16712081641))) (node (node (lf 86321394720901) (lf 3162439) (lf 120957688315946) (lf 86321394720901)) (node (lf 16174817455) (lf 1135030264486920288) (lf 16174817455) (lf 16174817455)) (node (lf 1513262256589701136) (lf 12885426220) (lf 1513262256589701136) (lf 1513262256589701136)) (node (lf 1990771) (lf 1004418175020449804) (lf 1990771) (lf 1990771))) (node (node (lf 3691192343) (lf 3375481) (lf 846777890921480248) (lf 3691192343)) (node (lf 106115288719513) (lf 7600923328666862616592) (lf 106115288719513) (lf 106115288719513)) (node (lf 67626206978131) (lf 1080973869248479284) (lf 67626206978131) (lf 67626206978131)) (node (lf 136905641238713) (lf 1004413778987139114) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 88521223348365) (lf 864780749122306076) (lf 88521223348365) (lf 88521223348365)) (node (lf 516143) (lf 7379517368183718068248) (lf 516143) (lf 516143)) (node (lf 1990885) (lf 8265042170506912530496) (lf 1990885) (lf 1990885)) (node (lf 974943) (lf 846753699786227720) (lf 974943) (lf 974943)))) (node (node (node (lf 1409392645) (lf 3490079) (lf 846753701665669132) (lf 1409392645)) (node (lf 15503646887) (lf 963880282359513160) (lf 15503646887) (lf 15503646887)) (node (lf 128106595147973) (lf 7896107269240841109532) (lf 128106595147973) (lf 128106595147973)) (node (lf 15772246187) (lf 9150593984532266614870) (lf 15772246187) (lf 15772246187))) (node (node (lf 13892722831) (lf 3293523) (lf 12348751928) (lf 13892722831)) (node (lf 1089971177395601554) (lf 702640710196887568) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16443482323) (lf 14362001452) (lf 16443482323) (lf 16443482323)) (node (lf 9224480056519836713138) (lf 81370236518420) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 48929945329673) (lf 3408255) (lf 891816086218522684) (lf 48929945329673)) (node (lf 103916399648923) (lf 123154966773776) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956382669815962) (lf 1135030259721961524) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980598971) (lf 1098983324787834936) (lf 16980598971) (lf 16980598971))) (node (node (lf 270359) (lf 1335340) (lf 270359) (lf 270359)) (node (lf 12953526433) (lf 9150449835259330035736) (lf 12953526433) (lf 12953526433)) (node (lf 7047258181) (lf 8265123235300205346880) (lf 7047258181) (lf 7047258181)) (node (lf 1958079) (lf 14093533192) (lf 1958079) (lf 1958079)))) (node (node (node (lf 13355901063) (lf 3506479) (lf 103364025614356) (lf 13355901063)) (node (lf 1053944579064422562) (lf 14631329882) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 129207314768011) (lf 9150548916650155622428) (lf 129207314768011) (lf 129207314768011)) (node (lf 138554573168868) (lf 105013292728328) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 5570207763) (lf 3277149) (lf 127556503011396) (lf 5570207763)) (node (lf 1499191) (lf 927820693310373904) (lf 1499191) (lf 1499191)) (node (lf 48934106587207) (lf 1135030259721961516) (lf 48934106587207) (lf 48934106587207)) (node (lf 1135043461982863588) (lf 13154902084) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1269787) (lf 1080953530431176720) (lf 1269787) (lf 1269787)) (node (lf 35738222026781) (lf 9298239956233342550032) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103322218653) (lf 136351656640566) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852675792889672121417788) (lf 945864779774967878) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1269903) (lf 100066497314868) (lf 1269903) (lf 1269903)) (node (lf 1459221259480481796) (lf 138548666662936) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 6912794663) (lf 8265069196502723313736) (lf 6912794663) (lf 6912794663)) (node (lf 17249050849) (lf 1062950674377408520) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13624254603) (lf 3506491) (lf 97867675353126) (lf 13624254603)) (node (lf 11142328850567594852366) (lf 981902377450422358) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1071978770998051014) (lf 123151745187884) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040911023) (lf 6376062984) (lf 16040911023) (lf 16040911023))) (node (node (lf 29138736029701) (lf 3309929) (lf 134156257230956) (lf 29138736029701)) (node (lf 9076653869361651925158) (lf 1080943082922737680) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348809) (lf 1116992771199516724) (lf 53332287348809) (lf 53332287348809)) (node (lf 2039929) (lf 14967079004) (lf 2039929) (lf 2039929))) (node (node (lf 51129237069837) (lf 10939990040) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723570810909) (lf 963853888912719896) (lf 68723570810909) (lf 68723570810909)) (node (lf 8657838173) (lf 109963645616186) (lf 8657838173) (lf 8657838173)) (node (lf 139104664395965) (lf 1044950569250971730) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 6509830169) (lf 1008906383028650038) (lf 6509830169) (lf 6509830169)) (node (lf 127008023060679) (lf 837755296490553372) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282160193960349040712) (lf 9298276015816687157320) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3318163) (lf 6124985642184786214924) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335431) (lf 3408153) (lf 6789167508031340363788) (lf 1335431)) (node (lf 1466531) (lf 927847087293972544) (lf 1466531) (lf 1466531)) (node (lf 48933166964745) (lf 7084387479601361141788) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925227) (lf 138554572243056) (lf 1925227) (lf 1925227))) (node (node (lf 85771571798154) (lf 3162443) (lf 101167015591986) (lf 85771571798154)) (node (lf 1974417) (lf 5756068777307456864272) (lf 1974417) (lf 1974417)) (node (lf 12470512453668972421186) (lf 1008911876090232876) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8255332435) (lf 12819005460) (lf 8255332435) (lf 8255332435))) (node (node (lf 10268893319) (lf 3506553) (lf 9002857885863061717048) (lf 10268893319)) (node (lf 136901614297241) (lf 9298023783451228373008) (lf 136901614297241) (lf 136901614297241)) (node (lf 104575551798932480008470554) (lf 14630469684) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1153058410315284664) (lf 1062972119015325738) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 121508719763613) (lf 13087506460) (lf 121508719763613) (lf 121508719763613)) (node (lf 1564847) (lf 8264961083723387158552) (lf 1564847) (lf 1564847)) (node (lf 1990887) (lf 113262583201856) (lf 1990887) (lf 1990887)) (node (lf 2105591) (lf 9932275720) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13221601413) (lf 3326247) (lf 9002956940865608237068) (lf 13221601413)) (node (lf 15637880999) (lf 1080973872671359048) (lf 15637880999) (lf 15637880999)) (node (lf 127556839325892) (lf 9298059818845317169180) (lf 127556839325892) (lf 127556839325892)) (node (lf 62129722662957) (lf 9150593986731289870426) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 13892706439) (lf 3490135) (lf 134152767569976) (lf 13892706439)) (node (lf 31339638579221) (lf 7379400270195359711248) (lf 31339638579221) (lf 31339638579221)) (node (lf 16443400341) (lf 16643981356) (lf 16443400341) (lf 16443400341)) (node (lf 68727597867109) (lf 1099000914557960212) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 84628054252200188107210772) (lf 3539327) (lf 1062952873400926268) (lf 84628054252200188107210772)) (node (lf 102816351084699) (lf 8265069165716397735952) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725718605853) (lf 8265006136212335362102) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846250171) (lf 990896933999181884) (lf 16846250171) (lf 16846250171))) (node (node (lf 221199) (lf 119857706909740) (lf 221199) (lf 221199)) (node (lf 565315) (lf 7896107267041817853976) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 9298167925027583557696) (lf 15906709733) (lf 15906709733)) (node (lf 8658067577) (lf 15838576648) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 79791760533807327459983364) (lf 3309875) (lf 120956211920916) (lf 79791760533807327459983364)) (node (lf 33538124898317) (lf 15033983072) (lf 33538124898317) (lf 33538124898317)) (node (lf 1053962173196812426) (lf 9298167905236374257692) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584211023) (lf 778248) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013707411) (lf 3440993) (lf 134153707094086) (lf 12013707411)) (node (lf 65424633159703) (lf 1080943082922672144) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215151174) (lf 109962840309806) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986798647) (lf 14966898758) (lf 7986798647) (lf 7986798647))) (node (node (lf 10537361555) (lf 89620398571544) (lf 10537361555) (lf 10537361555)) (node (lf 68723570860085) (lf 7084252369413516525592) (lf 68723570860085) (lf 68723570860085)) (node (lf 794719) (lf 8043744286519220420662) (lf 794719) (lf 794719)) (node (lf 139105067245757) (lf 122608834773062) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1564823) (lf 117658683621428) (lf 1564823) (lf 1564823)) (node (lf 1026930679425286276) (lf 8043744270026546003992) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638257831) (lf 8265105225299742343240) (lf 15638257831) (lf 15638257831)) (node (lf 17249018049) (lf 990895278289027080) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13624369291) (lf 3408193) (lf 115459861659686) (lf 13624369291)) (node (lf 16040452267) (lf 1117010366271782998) (lf 16040452267) (lf 16040452267)) (node (lf 8781650092016033906830) (lf 900819985864507436) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856946281) (lf 127556167467016) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10182836931262867980292) (lf 3260781) (lf 846767995316830246) (lf 10182836931262867980292)) (node (lf 1515577) (lf 100065222246416) (lf 1515577) (lf 1515577)) (node (lf 48934106505241) (lf 1135009369000722484) (lf 48934106505241) (lf 48934106505241)) (node (lf 66528306077753) (lf 15839256684) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 51131384569869) (lf 963877532842246168) (lf 51131384569869) (lf 51131384569869)) (node (lf 139100906021021) (lf 1134990677302935576) (lf 139100906021021) (lf 139100906021021)) (node (lf 140752589668572) (lf 119859250413626) (lf 140752589668572) (lf 140752589668572)) (node (lf 9445872513900345000124) (lf 127556167467096) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10805813401) (lf 1116999922186387510) (lf 10805813401) (lf 10805813401)) (node (lf 118211393151111) (lf 981870486713892892) (lf 118211393151111) (lf 118211393151111)) (node (lf 136905372803303) (lf 131955220676686) (lf 136905372803303) (lf 136905372803303)) (node (lf 3211529) (lf 8559955859918876213260) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 90119) (lf 3178765) (lf 103363488743436) (lf 90119)) (node (lf 12953329817) (lf 963872585778118714) (lf 12953329817) (lf 12953329817)) (node (lf 8486466154191170060422) (lf 837755296490618908) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257865) (lf 131955757547606) (lf 15638257865) (lf 15638257865))) (node (node (lf 15944059559941) (lf 3547567) (lf 97867943788586) (lf 15944059559941)) (node (lf 131403384971431) (lf 1117012565295038554) (lf 131403384971431) (lf 131403384971431)) (node (lf 6510206993) (lf 900822184887795756) (lf 6510206993) (lf 6510206993)) (node (lf 16175194349) (lf 9396019212) (lf 16175194349) (lf 16175194349))) (node (node (lf 10537345173) (lf 3457393) (lf 8707691958588081111082) (lf 10537345173)) (node (lf 66524816023607) (lf 9297978747454954586128) (lf 66524816023607) (lf 66524816023607)) (node (lf 66526426767385) (lf 1116998268757737524) (lf 66526426767385) (lf 66526426767385)) (node (lf 113643491687329514818043960) (lf 16376389748) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 85837127663780156267462668) (lf 1116982327987077144) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1135012671898730652) (lf 10200973336) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 843877) (lf 8265069188806141919290) (lf 843877) (lf 843877)) (node (lf 1056887) (lf 134153237332056) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1335443) (lf 3391773) (lf 6936804511016068513804) (lf 1335443)) (node (lf 10847144912193109418018) (lf 1080971125838446656) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 57730333745221) (lf 9297996768450533867548) (lf 57730333745221) (lf 57730333745221)) (node (lf 16846266603) (lf 9150566958536455831630) (lf 16846266603) (lf 16846266603))) (node (node (lf 5301739535) (lf 3211601) (lf 120958225186866) (lf 5301739535)) (node (lf 92487031301390908245950482) (lf 7379382255796850196496) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16309215443) (lf 963880277192015916) (lf 16309215443) (lf 16309215443)) (node (lf 16443662547) (lf 1004400583371014164) (lf 16443662547) (lf 16443662547))) (node (node (lf 12282159239) (lf 3391869) (lf 1044936275599753272) (lf 12282159239)) (node (lf 1116998273120780440) (lf 8265042144118633463824) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 138003542139083) (lf 1008919572671742004) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389615723) (lf 1099000916571226162) (lf 8389615723) (lf 8389615723))) (node (node (lf 6936696433977169445004) (lf 1134996726765027356) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11806492703664705601568) (lf 8264979098121896673304) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1925283) (lf 136352327729216) (lf 1925283) (lf 1925283)) (node (lf 2056431) (lf 11408850952) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1543577607) (lf 3375405) (lf 8707854071681992327180) (lf 1543577607)) (node (lf 90068884478223274941366282) (lf 13825065027) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 50033081278475) (lf 131951865233436) (lf 50033081278475) (lf 50033081278475)) (node (lf 139104396091627) (lf 9298276029010826690656) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1140957193) (lf 3277145) (lf 12617187388) (lf 1140957193)) (node (lf 33538930286613) (lf 9297861653864642740240) (lf 33538930286613) (lf 33538930286613)) (node (lf 134155184259268) (lf 1135020364117164076) (lf 134155184259268) (lf 134155184259268)) (node (lf 139104933028083) (lf 12819251250) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 101715631349909) (lf 878307490117713936) (lf 8560181070686570725444) (lf 101715631349909)) (node (lf 9224227824150620029098) (lf 9150548910053085855760) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101305051) (lf 8855337975369133785142) (lf 15101305051) (lf 15101305051)) (node (lf 68727329366109) (lf 1004413780731969604) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 86441664369572614215221262) (lf 136352529055788) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1630403) (lf 9298059816646293913624) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 117661166649416) (lf 16443547845) (lf 16443547845)) (node (lf 8658034785) (lf 846777889042399240) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1138699) (lf 3359031) (lf 6567806583544469602324) (lf 1138699)) (node (lf 1351139265865949226) (lf 16913031292) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 5302214671) (lf 11677319212) (lf 5302214671) (lf 5302214671)) (node (lf 16175194347) (lf 107758515421192) (lf 16175194347) (lf 16175194347))) (node (node (lf 14161240211) (lf 3228003) (lf 15838576728) (lf 14161240211)) (node (lf 135802102669491) (lf 8043564121643404345360) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116164759) (lf 136351119769646) (lf 135804116164759) (lf 135804116164759)) (node (lf 16712130743) (lf 14093639762) (lf 16712130743) (lf 16712130743))) (node (node (lf 14698111123) (lf 819744752580083736) (lf 14698111123) (lf 14698111123)) (node (lf 35738221977629) (lf 9150287705672744402968) (lf 35738221977629) (lf 35738221977629)) (node (lf 1827035) (lf 9150666024534118629430) (lf 1827035) (lf 1827035)) (node (lf 141304224719069) (lf 122609103208522) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1318945) (lf 131952334995508) (lf 1318945) (lf 1318945)) (node (lf 98531217821735768226848834) (lf 9150566928849641881624) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15503777959) (lf 9150566955237920948296) (lf 15503777959) (lf 15503777959)) (node (lf 3162371) (lf 1044942872669356040) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1106053) (lf 3457297) (lf 120955675049996) (lf 1106053)) (node (lf 15101075617) (lf 1080966176089964602) (lf 15101075617) (lf 15101075617)) (node (lf 48933166964805) (lf 981870486713958428) (lf 48933166964805) (lf 48933166964805)) (node (lf 16712016101) (lf 131956025983066) (lf 16712016101) (lf 16712016101))) (node (node (lf 9887652990688889487364) (lf 3260741) (lf 108863060230186) (lf 9887652990688889487364)) (node (lf 1433745) (lf 1117015863829921888) (lf 1433745) (lf 1433745)) (node (lf 7583899665) (lf 1116994970222805036) (lf 7583899665) (lf 7583899665)) (node (lf 17248952557) (lf 891789698409218060) (lf 17248952557) (lf 17248952557))) (node (node (lf 1237015) (lf 3277173) (lf 1062942977796276266) (lf 1237015)) (node (lf 66524279119897) (lf 9150422809263519252496) (lf 66524279119897) (lf 66524279119897)) (node (lf 12691900407449987383320) (lf 963880277192015924) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 136905775554745) (lf 1099000915765919782) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 103914386186381) (lf 89620667072540) (lf 103914386186381) (lf 103914386186381)) (node (lf 532543) (lf 1116976278525083672) (lf 532543) (lf 532543)) (node (lf 106994141370981130044981282) (lf 7600959383852160712768) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1007727) (lf 1099005865245966440) (lf 1007727) (lf 1007727)))) (node (node (node (lf 872488965) (lf 3359007) (lf 8707691942095406694412) (lf 872488965)) (node (lf 11745419399) (lf 13423108168) (lf 11745419399) (lf 11745419399)) (node (lf 5973286921) (lf 9150449837458353291292) (lf 5973286921) (lf 5973286921)) (node (lf 16040943787) (lf 9150666037728258162766) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731956875) (lf 3195219) (lf 103366441533496) (lf 9731956875)) (node (lf 133603213598867) (lf 8264825971336519286800) (lf 133603213598867) (lf 133603213598867)) (node (lf 16309182611) (lf 1117002666804314156) (lf 16309182611) (lf 16309182611)) (node (lf 16846315731) (lf 1004413777510744084) (lf 16846315731) (lf 16846315731))) (node (node (lf 1253401) (lf 3539325) (lf 9003074058645175894072) (lf 1253401)) (node (lf 94905178124558541550665754) (lf 113259361976336) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8191345281055680184474) (lf 1080981565829988404) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599027) (lf 1044940129259290680) (lf 16980599027) (lf 16980599027))) (node (node (lf 8117414155484147122316) (lf 105564055535660) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 141300197728441) (lf 7896071238244798824472) (lf 141300197728441) (lf 141300197728441)) (node (lf 1876069) (lf 9150512907644345892928) (lf 1876069) (lf 1876069)) (node (lf 2023647) (lf 13153894408) (lf 2023647) (lf 2023647)))) (node (node (node (lf 11208351879) (lf 3408175) (lf 93468420816916) (lf 11208351879)) (node (lf 129204361715851) (lf 14630469667) (lf 129204361715851) (lf 129204361715851)) (node (lf 129207314800843) (lf 9150512887853136592924) (lf 129207314800843) (lf 129207314800843)) (node (lf 131957302051044) (lf 122608700391487) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 87970662170764) (lf 3178845) (lf 134153036005436) (lf 87970662170764)) (node (lf 11363464596172608782356) (lf 864770297587662864) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1098999269451923604) (lf 1135026961187029036) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16980582645) (lf 14966784056) (lf 16980582645) (lf 16980582645))) (node (node (lf 101165338640532) (lf 13087408144) (lf 9003074085033454960744) (lf 101165338640532)) (node (lf 1548349) (lf 9150593946049359642640) (lf 1548349) (lf 1548349)) (node (lf 139103053766813) (lf 119858981978166) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852675792889672658419804) (lf 1004423676336767044) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1564833) (lf 963865988708352046) (lf 1564833) (lf 1564833)) (node (lf 1459205866317692932) (lf 123155503644696) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 7047274535) (lf 136352864600136) (lf 7047274535) (lf 7047274535)) (node (lf 8657838145) (lf 101160975794184) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 9597722763) (lf 3522871) (lf 846758099712180244) (lf 9597722763)) (node (lf 25841409253391) (lf 1008919579315667022) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405532717255) (lf 109955995041836) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943823) (lf 115455096930312) (lf 16040943823) (lf 16040943823))) (node (node (lf 15944596496403) (lf 3178857) (lf 134155183489116) (lf 15944596496403)) (node (lf 135801968418967) (lf 9664102416) (lf 135801968418967) (lf 135801968418967)) (node (lf 1108007568553951382) (lf 12214255668) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577781943) (lf 1826904) (lf 16577781943) (lf 16577781943))) (node (node (lf 8043618171440365453450) (lf 864780748853870616) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723839311901) (lf 864774695634173976) (lf 68723839311901) (lf 68723839311901)) (node (lf 6510321753) (lf 8043645209526441345082) (lf 6510321753) (lf 6510321753)) (node (lf 141304224522429) (lf 122609640079442) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 6509830173) (lf 900819991971561526) (lf 6509830173) (lf 6509830173)) (node (lf 118211393167559) (lf 9150666008041444212760) (lf 118211393167559) (lf 118211393167559)) (node (lf 66527500738633) (lf 9298167929425630068808) (lf 66527500738633) (lf 66527500738633)) (node (lf 3260675) (lf 1062977062656868360) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1597573) (lf 3293461) (lf 6936723446222775697420) (lf 1597573)) (node (lf 417827) (lf 900825489529700416) (lf 417827) (lf 417827)) (node (lf 7047028807) (lf 100066027552796) (lf 7047028807) (lf 7047028807)) (node (lf 16175145161) (lf 136354475212896) (lf 16175145161) (lf 16175145161))) (node (node (lf 702640716170477700) (lf 3211591) (lf 127554758180906) (lf 702640716170477700)) (node (lf 16174669969) (lf 1117024659922944112) (lf 16174669969) (lf 16174669969)) (node (lf 1513271052682723344) (lf 927847081589604396) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 7852679251) (lf 76972190007308) (lf 7852679251) (lf 7852679251))) (node (node (lf 5838675991) (lf 3424633) (lf 8117414170323392626744) (lf 5838675991)) (node (lf 136902151184567) (lf 8265006115321614434320) (lf 136902151184567) (lf 136902151184567)) (node (lf 67626206978123) (lf 1135017065582231604) (lf 67626206978123) (lf 67626206978123)) (node (lf 141303956185273) (lf 1004418177033715754) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 103914654638229) (lf 10469269532) (lf 103914654638229) (lf 103914654638229)) (node (lf 1581247) (lf 100065759117336) (lf 1581247) (lf 1581247)) (node (lf 1876163) (lf 8855337980866691924032) (lf 1876163) (lf 1876163)) (node (lf 909407) (lf 990868890009567240) (lf 909407) (lf 909407)))) (node (node (node (lf 4630618117) (lf 3522847) (lf 8117414146134136815628) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 963880284506996808) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127556839325892) (lf 8043681221830785957916) (lf 127556839325892) (lf 127556839325892)) (node (lf 9224444023324234301610) (lf 9298167937122211463254) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11745222795) (lf 3342675) (lf 120958627840056) (lf 11745222795)) (node (lf 1089973376418857106) (lf 6715317483540607893520) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 14832787605) (lf 14630469676) (lf 14832787605) (lf 14832787605)) (node (lf 2007157) (lf 122605479329812) (lf 2007157) (lf 2007157))) (node (node (lf 48932092846101) (lf 3441023) (lf 8560181066288524214332) (lf 48932092846101)) (node (lf 138001394393267) (lf 131951059927056) (lf 138001394393267) (lf 138001394393267)) (node (lf 1810525) (lf 7379562420672666271798) (lf 1810525) (lf 1810525)) (node (lf 16846315739) (lf 1099000916973879352) (lf 16846315739) (lf 16846315739))) (node (node (lf 270351) (lf 548908) (lf 270351) (lf 270351)) (node (lf 17248559289) (lf 9298023787849274884120) (lf 17248559289) (lf 17248559289)) (node (lf 7852630117) (lf 9150566950839874437184) (lf 7852630117) (lf 7852630117)) (node (lf 1827007) (lf 720904) (lf 1827007) (lf 1827007)))) (node (node (node (lf 13356032135) (lf 3522863) (lf 107762072190996) (lf 13356032135)) (node (lf 1053937981793255562) (lf 15033172003) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1053962173398212802) (lf 8855419025868775440412) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1957999) (lf 81370235961352) (lf 1957999) (lf 1957999))) (node (node (lf 5570453523) (lf 3318163) (lf 129755526299716) (lf 5570453523)) (node (lf 31339772796967) (lf 963849490866208784) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106587159) (lf 1135043453861691436) (lf 48934106587159) (lf 48934106587159)) (node (lf 2023543) (lf 13154115652) (lf 2023543) (lf 2023543))) (node (node (lf 3959660571) (lf 1116982327450206224) (lf 3959660571) (lf 3959660571)) (node (lf 68723839311931) (lf 9298275985030361579536) (lf 68723839311931) (lf 68723839311931)) (node (lf 16980353181) (lf 138550679928886) (lf 16980353181) (lf 16980353181)) (node (lf 114852565098911132447113276) (lf 1004418178912763974) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1564827) (lf 102265520603188) (lf 1564827) (lf 1564827)) (node (lf 15369576645) (lf 8265069170114444247064) (lf 15369576645) (lf 15369576645)) (node (lf 16040927463) (lf 8855365006862502707272) (lf 16040927463) (lf 16040927463)) (node (lf 17249050817) (lf 891816085010481160) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 11476787339) (lf 3522875) (lf 101166210285606) (lf 11476787339)) (node (lf 11142328850567594819598) (lf 981902379597906006) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 999912930287337614) (lf 131948911951916) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040714415) (lf 14965997576) (lf 16040714415) (lf 16040714415))) (node (node (lf 29139004465157) (lf 3342697) (lf 6936741474914936373286) (lf 29139004465157)) (node (lf 9076653869361651925142) (lf 1134986279256490000) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769431) (lf 864793387331960884) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528440393817) (lf 15570821224) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 33537050976269) (lf 13087473688) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570745373) (lf 1008889885857513496) (lf 68723570745373) (lf 68723570745373)) (node (lf 6510321697) (lf 8855337977568157040698) (lf 6510321697) (lf 6510321697)) (node (lf 139104127525053) (lf 1099000918718709842) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 4362346513) (lf 1008913531129298998) (lf 4362346513) (lf 4362346513)) (node (lf 118210990497927) (lf 864776894657429532) (lf 118210990497927) (lf 118210990497927)) (node (lf 13282196222757368004680) (lf 117661569302606) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3326211) (lf 6789068428839538032652) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1597575) (lf 3424537) (lf 6936741460621285212172) (lf 1597575)) (node (lf 1368103) (lf 927848738507571264) (lf 1368103) (lf 1368103)) (node (lf 57729259986953) (lf 7379535384781250838556) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742795) (lf 138555109113976) (lf 7315742795) (lf 7315742795))) (node (node (lf 85771370446980) (lf 3244363) (lf 103366038880306) (lf 85771370446980)) (node (lf 131954281660560) (lf 684626311150501904) (lf 131954281660560) (lf 131954281660560)) (node (lf 12470404365078690807826) (lf 1116998268757737516) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8255332403) (lf 14966489108) (lf 8255332403) (lf 8255332403))) (node (node (lf 12282175639) (lf 3539321) (lf 7305793459875714990136) (lf 12282175639)) (node (lf 12953526425) (lf 109960827043856) (lf 12953526425) (lf 12953526425)) (node (lf 104576584825608357357961242) (lf 15033172020) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1121531563521933496) (lf 1004406082942500914) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 103914386137229) (lf 981874339434151964) (lf 103914386137229) (lf 103914386137229)) (node (lf 1581121) (lf 8855256894083166552088) (lf 1581121) (lf 1581121)) (node (lf 1892547) (lf 117660629778496) (lf 1892547) (lf 1892547)) (node (lf 2105583) (lf 846758097832804360) (lf 2105583) (lf 2105583)))) (node (node (node (lf 13221666949) (lf 3162411) (lf 990868890010189836) (lf 13221666949)) (node (lf 1908921) (lf 1117002669690388552) (lf 1908921) (lf 1908921)) (node (lf 15570903238) (lf 113260167282716) (lf 15570903238) (lf 15570903238)) (node (lf 68727060930605) (lf 9298167939321234718810) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13892968591) (lf 3539287) (lf 107764756545596) (lf 13892968591)) (node (lf 64325255864371) (lf 85771570872336) (lf 64325255864371) (lf 64325255864371)) (node (lf 16443482309) (lf 16912449580) (lf 16443482309) (lf 16443482309)) (node (lf 68727597867061) (lf 12819152934) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 84628054252196339615170568) (lf 734172510832263184) (lf 1098981670956761148) (lf 84628054252196339615170568)) (node (lf 138001260109995) (lf 8855364976076177129488) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725987057693) (lf 8855301946572114755638) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846119099) (lf 1044940129527726140) (lf 16846119099) (lf 16846119099))) (node (node (lf 778267) (lf 123156241842220) (lf 778267) (lf 778267)) (node (lf 581699) (lf 8043681219631762702360) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 9150666030031676768320) (lf 16443580645) (lf 16443580645)) (node (lf 8658067569) (lf 16375513096) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 9740205138888510980100) (lf 3326259) (lf 127553281785876) (lf 9740205138888510980100)) (node (lf 59927477723179) (lf 16107462768) (lf 59927477723179) (lf 59927477723179)) (node (lf 8634058124478159274122) (lf 9150666010240467468316) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584210991) (lf 1826824) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161191059) (lf 3490145) (lf 127556905664586) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 1116971880478507024) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151126) (lf 7600959373956556062766) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986667575) (lf 13557555274) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537361547) (lf 107212584615960) (lf 10537361547) (lf 10537361547)) (node (lf 33539064438813) (lf 7379400274593406222360) (lf 33539064438813) (lf 33539064438813)) (node (lf 778331) (lf 8265105215404137693238) (lf 778331) (lf 778331)) (node (lf 139105067180253) (lf 1004423676470984774) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1826967) (lf 117660831105076) (lf 1826967) (lf 1826967)) (node (lf 1630279) (lf 8265105198911463276568) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 9150548940839411433544) (lf 16040911047) (lf 16040911047)) (node (lf 17248952545) (lf 1044938474622779400) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13624500363) (lf 3440961) (lf 11140792358) (lf 13624500363)) (node (lf 11745419407) (lf 1117010368419266646) (lf 11745419407) (lf 11745419407)) (node (lf 6510207049) (lf 12214255660) (lf 6510207049) (lf 6510207049)) (node (lf 7584211049) (lf 127550328922120) (lf 7584211049) (lf 7584211049))) (node (node (lf 86321931657363) (lf 3342701) (lf 6936777505910978658346) (lf 86321931657363)) (node (lf 35737953558581) (lf 7896026197850478526480) (lf 35737953558581) (lf 35737953558581)) (node (lf 66526426882073) (lf 900825483422728244) (lf 66526426882073) (lf 66526426882073)) (node (lf 66528305946681) (lf 15838576735) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 85835946946058649289785356) (lf 981891931351760920) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 139101174472861) (lf 95667712540696) (lf 139101174472861) (lf 139101174472861)) (node (lf 123709958095008) (lf 123157785346106) (lf 123709958095008) (lf 123709958095008)) (node (lf 9445872513899808129212) (lf 127550328922200) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10805813393) (lf 1135007172595253302) (lf 10805813393) (lf 10805813393)) (node (lf 127007486173319) (lf 1008892084880769052) (lf 127007486173319) (lf 127007486173319)) (node (lf 132506789404873) (lf 136353267253326) (lf 132506789404873) (lf 132506789404873)) (node (lf 3227913) (lf 91268860657676) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 155655) (lf 3244301) (lf 107761535320076) (lf 155655)) (node (lf 15100813465) (lf 963877535123947578) (lf 15100813465) (lf 15100813465)) (node (lf 8486466157489704943750) (lf 864776894657495068) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905372803301) (lf 136353804124246) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 24740957921293) (lf 3178821) (lf 101166478721066) (lf 24740957921293)) (node (lf 131403384971407) (lf 1117012567442522202) (lf 131403384971407) (lf 131403384971407)) (node (lf 7583948817) (lf 12482723884) (lf 7583948817) (lf 7583948817)) (node (lf 16175194345) (lf 14966423564) (lf 16175194345) (lf 16175194345))) (node (node (lf 10268876933) (lf 3482023) (lf 846770194340085802) (lf 10268876933)) (node (lf 66524279136281) (lf 102264245534736) (lf 66524279136281) (lf 66524279136281)) (node (lf 12691900407449987498056) (lf 1135012667535654964) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 113643749955258445145505848) (lf 1004410480183771174) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 85837127663781805736230924) (lf 1116999920173121560) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 138551150198940) (lf 963853888912785432) (lf 138551150198940) (lf 138551150198940)) (node (lf 876647) (lf 9298140900131284402234) (lf 876647) (lf 876647)) (node (lf 1056879) (lf 134155384815704) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1597587) (lf 3473693) (lf 828739303156154380) (lf 1597587)) (node (lf 10847144907794593103878) (lf 1116998271643877440) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933166948361) (lf 7379562406379015110684) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726091) (lf 8855446074954330406990) (lf 15906726091) (lf 15906726091))) (node (node (lf 5301723147) (lf 3244369) (lf 127555295051826) (lf 5301723147)) (node (lf 92487031319405306755432466) (lf 83572547584016) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14430134419) (lf 981894675969933356) (lf 14430134419) (lf 14430134419)) (node (lf 16443662515) (lf 1004410478975811604) (lf 16443662515) (lf 16443662515))) (node (node (lf 14429642887) (lf 3416479) (lf 1062950674377670712) (lf 14429642887)) (node (lf 1531963) (lf 8855337954478412857360) (lf 1531963) (lf 1531963)) (node (lf 121510733373595) (lf 1080977167783411764) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389615707) (lf 105015709204536) (lf 8389615707) (lf 8389615707))) (node (node (lf 8117288054694580748428) (lf 10939170860) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11806492703664705568800) (lf 7379562404179991855128) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990851) (lf 138551351017536) (lf 1990851) (lf 1990851)) (node (lf 2056415) (lf 11945787400) (lf 2056415) (lf 2056415)))) (node (node (node (lf 2617319431) (lf 3391789) (lf 9003056020057410568204) (lf 2617319431)) (node (lf 90068884532266470469812234) (lf 13826023502) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12175328519692063694914) (lf 136349911810076) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 139104396091621) (lf 9298276037806919712880) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10035172900632860393480) (lf 3391835) (lf 120958896275516) (lf 10035172900632860393480)) (node (lf 64325524332597) (lf 79168327221264) (lf 64325524332597) (lf 64325524332597)) (node (lf 120960373522580) (lf 1008923970718318636) (lf 120960373522580) (lf 120960373522580)) (node (lf 16712114419) (lf 14966734898) (lf 16712114419) (lf 16712114419))) (node (node (lf 828750302635278484) (lf 900799095143424016) (lf 1044942872669519940) (lf 828750302635278484)) (node (lf 9224227824150620029082) (lf 8265123208911926280208) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103322218715) (lf 9150485880549023481910) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727329366077) (lf 1004418178778546244) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1319067) (lf 138549404860460) (lf 1319067) (lf 1319067)) (node (lf 1663171) (lf 113259898847256) (lf 1663171) (lf 1663171)) (node (lf 1099008067021611204) (lf 119860189937736) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 8658034753) (lf 882806686598234120) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 2885787659) (lf 3408183) (lf 6789167512429386874900) (lf 2885787659)) (node (lf 11068532865973856059404) (lf 963883583041880142) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 61028197556295) (lf 100059182432300) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194343) (lf 122608700391432) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161436819) (lf 3260771) (lf 16375513176) (lf 14161436819)) (node (lf 135802102669463) (lf 819734300642934800) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116066455) (lf 837769590141796404) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880279) (lf 14966997074) (lf 16577880279) (lf 16577880279))) (node (node (lf 12550627467) (lf 878301993096364056) (lf 12550627467) (lf 12550627467)) (node (lf 68723839311925) (lf 9297861658262689251352) (lf 68723839311925) (lf 68723839311925)) (node (lf 1827031) (lf 9298239977124063477814) (lf 1827031) (lf 1827031)) (node (lf 141304224719037) (lf 1004423676739420234) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 2214830105) (lf 138549404860468) (lf 2214830105) (lf 2214830105)) (node (lf 98530627489893313900199942) (lf 8855446045267516456984) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266164902) (lf 9298140907827865796680) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3187075) (lf 108857557303304) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138821) (lf 3490065) (lf 127552744914956) (lf 1138821)) (node (lf 8265006124671490523280) (lf 1116994973108994106) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 57729259987013) (lf 1008892084880834588) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241481) (lf 136354072559706) (lf 15638241481) (lf 15638241481))) (node (node (lf 9887652997285959254020) (lf 3293509) (lf 111062083518506) (lf 9887652997285959254020)) (node (lf 1974447) (lf 1117015865977405536) (lf 1974447) (lf 1974447)) (node (lf 7584096273) (lf 1135009369000722476) (lf 7584096273) (lf 7584096273)) (node (lf 17248952553) (lf 909804096918732812) (lf 17248952553) (lf 17248952553))) (node (node (lf 1677910035) (lf 3309941) (lf 6936804531906789441586) (lf 1677910035)) (node (lf 66524816023577) (lf 7379562399781945344016) (lf 66524816023577) (lf 66524816023577)) (node (lf 1794139) (lf 981894675969933364) (lf 1794139) (lf 1794139)) (node (lf 141303956283625) (lf 1004400584847409194) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 121506572230797) (lf 819744752848519196) (lf 121506572230797) (lf 121506572230797)) (node (lf 516155) (lf 1134990677303001112) (lf 516155) (lf 516155)) (node (lf 1892581) (lf 7896107289032050409536) (lf 1892581) (lf 1892581)) (node (lf 1007711) (lf 666609712007053320) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1409359877) (lf 3408159) (lf 9002839847275296391180) (lf 1409359877)) (node (lf 15503581351) (lf 13423370312) (lf 15503581351) (lf 15503581351)) (node (lf 7047028745) (lf 9298023790048298139676) (lf 7047028745) (lf 7047028745)) (node (lf 16846250187) (lf 8265123247394833252438) (lf 16846250187) (lf 16846250187))) (node (node (lf 9731956871) (lf 3227987) (lf 107764488110136) (lf 9731956871)) (node (lf 837769598262853778) (lf 8855121781696298680336) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8929206034056095482002) (lf 1135017065582231596) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315699) (lf 945860935041040404) (lf 16846315699) (lf 16846315699))) (node (node (lf 48929945346069) (lf 3359103) (lf 882808886963765308) (lf 48929945346069)) (node (lf 94905178124558541550600218) (lf 117657408552976) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956933029675162) (lf 1008926169741606964) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599019) (lf 1044936275599810616) (lf 16980599019) (lf 16980599019))) (node (node (lf 8117414157133615890572) (lf 109962102112300) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12953559201) (lf 8265006119719660945432) (lf 12953559201) (lf 12953559201)) (node (lf 7315726437) (lf 8265105220901695832128) (lf 7315726437) (lf 7315726437)) (node (lf 2023615) (lf 13288128520) (lf 2023615) (lf 2023615)))) (node (node (node (lf 13355835527) (lf 3440943) (lf 97866467393556) (lf 13355835527)) (node (lf 129205167022219) (lf 14631067738) (lf 129205167022219) (lf 129205167022219)) (node (lf 120410416439435) (lf 8265105201110486532124) (lf 120410416439435) (lf 120410416439435)) (node (lf 138554573168874) (lf 122609640030271) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 1204243) (lf 3195229) (lf 108864805060676) (lf 1204243)) (node (lf 11363716799950966136882) (lf 900799095143497744) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 134155184144532) (lf 1080987063388209196) (lf 134155184144532) (lf 134155184144532)) (node (lf 16712114405) (lf 12819333180) (lf 16712114405) (lf 16712114405))) (node (node (lf 101165808427158) (lf 927831143100301328) (lf 101165808427158) (lf 101165808427158)) (node (lf 35738222026805) (lf 9298167898639304491024) (lf 35738222026805) (lf 35738222026805)) (node (lf 16980386013) (lf 123157516910646) (lf 16980386013) (lf 16980386013)) (node (lf 114852675792889672658419772) (lf 1044942872669577284) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1826977) (lf 963877534318641198) (lf 1826977) (lf 1826977)) (node (lf 11953940559313576148996) (lf 131951596797976) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449927719) (lf 138551887888456) (lf 7449927719) (lf 7449927719)) (node (lf 17249050873) (lf 990893079265738760) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 10403029131) (lf 3359035) (lf 990873288056700948) (lf 10403029131)) (node (lf 11142112669538808283150) (lf 1080977171206242382) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 113813078204559) (lf 426028) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040943791) (lf 122609640030216) (lf 16040943791) (lf 16040943791))) (node (node (lf 29138736029715) (lf 3211625) (lf 129757942218856) (lf 29138736029715)) (node (lf 135801968320663) (lf 927820693310439440) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108007568553853078) (lf 1008906378532012084) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577650871) (lf 14765514844) (lf 16577650871) (lf 16577650871))) (node (node (lf 1286173) (lf 900803493189935128) (lf 1286173) (lf 1286173)) (node (lf 33538661785629) (lf 900803493190008856) (lf 33538661785629) (lf 33538661785629)) (node (lf 70925010313305) (lf 8855301948771138011194) (lf 70925010313305) (lf 70925010313305)) (node (lf 139104664527069) (lf 990907373118521426) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 2214797329) (lf 13087719478) (lf 2214797329) (lf 2214797329)) (node (lf 127007486189767) (lf 9298275989428408090648) (lf 127007486189767) (lf 127007486189767)) (node (lf 66528037642313) (lf 9150666034429723279432) (lf 66528037642313) (lf 66528037642313)) (node (lf 3285391) (lf 1099005860212703240) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138823) (lf 3326229) (lf 8560036924712169029644) (lf 1138823)) (node (lf 1368227) (lf 12886237248) (lf 1368227) (lf 1368227)) (node (lf 4899528713) (lf 8855256896282189807644) (lf 4899528713) (lf 4899528713)) (node (lf 16712016073) (lf 138553498501216) (lf 16712016073) (lf 16712016073))) (node (node (lf 702640716170477700) (lf 3260743) (lf 129753781469226) (lf 702640716170477700)) (node (lf 1581201) (lf 1135039058432458864) (lf 1581201) (lf 1581201)) (node (lf 1728595) (lf 963875879145439276) (lf 1728595) (lf 1728595)) (node (lf 7852679219) (lf 122604942458892) (lf 7852679219) (lf 7852679219))) (node (node (lf 5838921751) (lf 3449251) (lf 8560136028093227171896) (lf 5838921751)) (node (lf 12416639129) (lf 8855301925681393827856) (lf 12416639129) (lf 12416639129)) (node (lf 51133398212635) (lf 13825065012) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153058410315284712) (lf 122606955724842) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 103914654638221) (lf 10940022812) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564859) (lf 7600878297068635340824) (lf 1564859) (lf 1564859)) (node (lf 1876131) (lf 9150485886046581620800) (lf 1876131) (lf 1876131)) (node (lf 115457138689183988937637950) (lf 1044912086343319560) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 4630683653) (lf 3162407) (lf 8707709956493916209164) (lf 4630683653)) (node (lf 1515687) (lf 1008916278633300040) (lf 1515687) (lf 1515687)) (node (lf 13490503876) (lf 8265042150715703230492) (lf 13490503876) (lf 13490503876)) (node (lf 1941613) (lf 9298239994716249522262) (lf 1941613) (lf 1941613))) (node (node (lf 13892706443) (lf 3359063) (lf 127555697705016) (lf 13892706443)) (node (lf 8929061901273685835922) (lf 6862891436130552741904) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16443400389) (lf 15033172012) (lf 16443400389) (lf 16443400389)) (node (lf 68727597867123) (lf 1004423673115541524) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 48930482233353) (lf 3473791) (lf 990895278289256508) (lf 48930482233353)) (node (lf 103916399583387) (lf 136349106503696) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725987057755) (lf 105565330604086) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846315707) (lf 1004411581171810364) (lf 16846315707) (lf 16846315707))) (node (node (lf 778273) (lf 117658683621420) (lf 778273) (lf 778273)) (node (lf 17248559265) (lf 109961363914776) (lf 17248559265) (lf 17248559265)) (node (lf 7315693637) (lf 8855446067257749012544) (lf 7315693637) (lf 7315693637)) (node (lf 9445859000902036996286) (lf 14764703752) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 891803995751956615) (lf 3162419) (lf 108861583835156) (lf 891803995751956615)) (node (lf 1053944578863022218) (lf 15033720928) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 981897982089117834) (lf 8855446047466539712540) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584211051) (lf 122605478772744) (lf 7584211051) (lf 7584211051))) (node (node (lf 10134659219) (lf 3375457) (lf 134153572876356) (lf 10134659219)) (node (lf 65424767508519) (lf 981863889644126224) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426915254343) (lf 837765192095268910) (lf 65426915254343) (lf 65426915254343)) (node (lf 8121147479) (lf 14966882372) (lf 8121147479) (lf 8121147479))) (node (node (lf 6107144219) (lf 1134996725959720976) (lf 6107144219) (lf 6107144219)) (node (lf 33539064504365) (lf 702645107706527768) (lf 33539064504365) (lf 33539064504365)) (node (lf 1135030266232520860) (lf 8265069186607118663734) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 114852675792886373586534460) (lf 108864469663814) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1826971) (lf 109962102112308) (lf 1826971) (lf 1826971)) (node (lf 13490495621) (lf 8855364980474223640600) (lf 13490495621) (lf 13490495621)) (node (lf 16577798375) (lf 9150512912042392404040) (lf 16577798375) (lf 16577798375)) (node (lf 17249018097) (lf 945859281344233480) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13624270987) (lf 3350935) (lf 103365233573926) (lf 13624270987)) (node (lf 11745452199) (lf 1008923975214694486) (lf 11745452199) (lf 11745452199)) (node (lf 1071978770998050958) (lf 138546787024940) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8855513644349823500462) (lf 120959097602056) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10182728842672787832836) (lf 3195245) (lf 6936804525309719674918) (lf 10182728842672787832836)) (node (lf 9076653869361651826838) (lf 7084369458605781860368) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348761) (lf 900822184887795764) (lf 53332287348761) (lf 53332287348761)) (node (lf 66528440295513) (lf 15570108511) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 51129237020685) (lf 927848735823216664) (lf 51129237020685) (lf 51129237020685)) (node (lf 106115557187741) (lf 1080947480969183256) (lf 106115557187741) (lf 106115557187741)) (node (lf 8657838169) (lf 113262180548666) (lf 8657838169) (lf 8657838169)) (node (lf 9445872513900345131228) (lf 120952655151192) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6509830161) (lf 1080963977066709046) (lf 6509830161) (lf 6509830161)) (node (lf 127007083520135) (lf 900805692213264412) (lf 127007083520135) (lf 127007083520135)) (node (lf 13282196226605860044872) (lf 119860592590926) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3350935) (lf 6936642381429482881036) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204363) (lf 3490073) (lf 765688908372852748) (lf 1204363)) (node (lf 56628540203047) (lf 963875884313002048) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973286981) (lf 102265050841116) (lf 5973286981) (lf 5973286981)) (node (lf 7315742763) (lf 8265105228598277226574) (lf 7315742763) (lf 7315742763))) (node (node (lf 85771571798148) (lf 3293515) (lf 107764085456946) (lf 85771571798148)) (node (lf 1466419) (lf 684626311687372816) (lf 1466419) (lf 1466419)) (node (lf 12470512451469747699730) (lf 1135012667535654956) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7718199347) (lf 1004393986301149204) (lf 7718199347) (lf 7718199347))) (node (node (lf 14429659287) (lf 3187075) (lf 8560181064089500958776) (lf 14429659287)) (node (lf 16711688377) (lf 7600959357463881646096) (lf 16711688377) (lf 16711688377)) (node (lf 104576584825608357357895706) (lf 16107044916) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153058410315186360) (lf 1004410480989077554) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 121506572181645) (lf 1008895937198424092) (lf 121506572181645) (lf 121506572181645)) (node (lf 11806208975238779568160) (lf 9150404799263056248856) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1892515) (lf 119859653066816) (lf 1892515) (lf 1892515)) (node (lf 2105567) (lf 990873288056143880) (lf 2105567) (lf 2105567)))) (node (node (node (lf 107762072780933) (lf 3244331) (lf 1044912086343942156) (lf 107762072780933)) (node (lf 15570763942) (lf 1117002671837872200) (lf 15570763942) (lf 15570763942)) (node (lf 15570903236) (lf 117658213859356) (lf 15570903236) (lf 15570903236)) (node (lf 13429788193594314408036) (lf 9298239996915272777818) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 7600842263877932630150) (lf 3178841) (lf 108864268189756) (lf 7600842263877932630150)) (node (lf 33538661834773) (lf 8043483056850111528976) (lf 33538661834773) (lf 33538661834773)) (node (lf 14832672917) (lf 1008919572671741996) (lf 14832672917) (lf 14832672917)) (node (lf 13724936103172250681444) (lf 14966636582) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 84628054252200188107210760) (lf 89619861700624) (lf 9003056046445689634876) (lf 84628054252200188107210760)) (node (lf 138001260109979) (lf 9150512881256066826256) (lf 138001260109979) (lf 138001260109979)) (node (lf 1567320846489067610) (lf 9150449851752004452406) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 9298289549712696230074) (lf 1062972120223285308) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 188431) (lf 123158389325868) (lf 188431) (lf 188431)) (node (lf 614467) (lf 8265042148516679974936) (lf 614467) (lf 614467)) (node (lf 15638241477) (lf 9298239982621621616704) (lf 15638241477) (lf 15638241477)) (node (lf 8658067553) (lf 828755793682972680) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 9740205143286557491204) (lf 3375413) (lf 129752305074196) (lf 9740205143286557491204)) (node (lf 59926403964941) (lf 16107724912) (lf 59926403964941) (lf 59926403964941)) (node (lf 1695823) (lf 9298239962830412316700) (lf 1695823) (lf 1695823)) (node (lf 7449960495) (lf 105015708942344) (lf 7449960495) (lf 7449960495))) (node (node (lf 12013723795) (lf 3514795) (lf 129755928952906) (lf 12013723795)) (node (lf 93696104730989123407757334) (lf 1134986279256424464) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215052822) (lf 113261375242286) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130803) (lf 13556768842) (lf 16712130803) (lf 16712130803))) (node (node (lf 12550643867) (lf 878297595049787416) (lf 12550643867) (lf 12550643867)) (node (lf 68723570860077) (lf 85772107743256) (lf 68723570860077) (lf 68723570860077)) (node (lf 778327) (lf 8855446061760190873654) (lf 778327) (lf 778327)) (node (lf 139105067180221) (lf 1044943978019749958) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1564815) (lf 119857706909748) (lf 1564815) (lf 1564815)) (node (lf 47834057990151) (lf 9150548914451132366872) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040911015) (lf 9298122893429356281928) (lf 16040911015) (lf 16040911015)) (node (lf 17248952513) (lf 1062952873400696840) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 7453250302387237781643) (lf 3473729) (lf 127554489745446) (lf 7453250302387237781643)) (node (lf 16040452263) (lf 1135024766928781398) (lf 16040452263) (lf 16040452263)) (node (lf 7583948873) (lf 1008906378532012076) (lf 7583948873) (lf 7583948873)) (node (lf 7584194665) (lf 134153237331976) (lf 7584194665) (lf 7584194665))) (node (node (lf 10268876947) (lf 3285391) (lf 6936804527508742930474) (lf 10268876947)) (node (lf 31339772813337) (lf 8264961079325340647440) (lf 31339772813337) (lf 31339772813337)) (node (lf 66526963769417) (lf 12885426228) (lf 66526963769417) (lf 66526963769417)) (node (lf 66527500640313) (lf 15839518828) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 85837127537679366701088780) (lf 1008895936929988632) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 105565801365660) (lf 819738698689445912) (lf 105565801365660) (lf 105565801365660)) (node (lf 1153045214564941984) (lf 131953878499386) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9335178535360133824700) (lf 127558314950744) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12953329821) (lf 864793393975787578) (lf 12953329821) (lf 12953329821)) (node (lf 8486466157489772093634) (lf 1116978477548273692) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16175145191) (lf 138552290541646) (lf 16175145191) (lf 16175145191)) (node (lf 3260681) (lf 93467883945996) (lf 3260681) (lf 3260681)))))) (node (node (node (node (node (lf 155659) (lf 3260685) (lf 108861046964236) (lf 155659)) (node (lf 12953329809) (lf 1008908582051905594) (lf 12953329809) (lf 12953329809)) (node (lf 1646665) (lf 900805692213329948) (lf 1646665) (lf 1646665)) (node (lf 16175145189) (lf 138552827412566) (lf 16175145189) (lf 16175145189))) (node (node (lf 80999653353768227677749252) (lf 3195205) (lf 103365502009386) (lf 80999653353768227677749252)) (node (lf 8781505959233624260750) (lf 1135026963804553306) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7584096329) (lf 981886979388424236) (lf 7584096329) (lf 7584096329)) (node (lf 141303419347177) (lf 1004406080392364044) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10537312389) (lf 3539313) (lf 8707709972986590625834) (lf 10537312389)) (node (lf 35737953542169) (lf 7896044212248988041232) (lf 35737953542169) (lf 35737953542169)) (node (lf 12691792317210438467608) (lf 13422362676) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 113643749955257345633878072) (lf 122606687289382) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 86322065875085) (lf 1134996726496591896) (lf 86322065875085) (lf 86322065875085)) (node (lf 138551351550108) (lf 1008889885857579032) (lf 138551351550108) (lf 138551351550108)) (node (lf 942183) (lf 9298167921729048674362) (lf 942183) (lf 942183)) (node (lf 1056863) (lf 1099000919389798492) (lf 1056863) (lf 1056863)))) (node (node (node (lf 7158066364012550996100) (lf 3490077) (lf 8117396131735627300876) (lf 7158066364012550996100)) (node (lf 10847144912192639614982) (lf 1135012670153392192) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729259970569) (lf 105563585773596) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726059) (lf 9150593980134220103758) (lf 15906726059) (lf 15906726059))) (node (node (lf 5301723143) (lf 3260753) (lf 129754318340146) (lf 5301723143)) (node (lf 102816619585683) (lf 7600743184681767469072) (lf 102816619585683) (lf 102816619585683)) (node (lf 16309248211) (lf 1008916274136809516) (lf 16309248211) (lf 16309248211)) (node (lf 16577880275) (lf 891794096455729172) (lf 16577880275) (lf 16577880275))) (node (node (lf 14429905047) (lf 3441021) (lf 8707854095871248138296) (lf 14429905047)) (node (lf 33539064487979) (lf 9150485859658302554128) (lf 33539064487979) (lf 33539064487979)) (node (lf 138003407855819) (lf 1135020364117164084) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615675) (lf 101161445818424) (lf 8389615675) (lf 8389615675))) (node (node (lf 8117414157133615939732) (lf 100066497314860) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12953559225) (lf 105563317338136) (lf 12953559225) (lf 12953559225)) (node (lf 1990819) (lf 8265069192104676802624) (lf 1990819) (lf 1990819)) (node (lf 2056383) (lf 12348489736) (lf 2056383) (lf 2056383)))) (node (node (node (lf 4764803079) (lf 3457325) (lf 9003074034455920082956) (lf 4764803079)) (node (lf 102816082649227) (lf 14362632278) (lf 102816082649227) (lf 102816082649227)) (node (lf 12175328513094792527882) (lf 138548935098396) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1135039063399416036) (lf 122604942254092) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9731956877) (lf 3490139) (lf 127555966140476) (lf 9731956877)) (node (lf 64325255864341) (lf 819734300642869264) (lf 64325255864341) (lf 64325255864341)) (node (lf 134155184259220) (lf 1117010363385823276) (lf 134155184259220) (lf 134155184259220)) (node (lf 16980549875) (lf 12348547128) (lf 16980549875) (lf 16980549875))) (node (node (lf 87971199107220) (lf 900799095143686160) (lf 1044943972181147718) (lf 87971199107220)) (node (lf 9224227824150619963546) (lf 9298140877041540218896) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16980353243) (lf 113261912113206) (lf 16980353243) (lf 16980353243)) (node (lf 68727329235005) (lf 107758515585092) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1319063) (lf 11678277678) (lf 1319063) (lf 1319063)) (node (lf 1728707) (lf 117657945423896) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 123158724870216) (lf 1892455) (lf 1892455)) (node (lf 8657969249) (lf 891813885987192840) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 5033271307) (lf 3424567) (lf 6936804515414115024916) (lf 5033271307)) (node (lf 1351139265865949196) (lf 981897979403911246) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 43435743043599) (lf 102258474123308) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194319) (lf 108864469516296) (lf 16175194319) (lf 16175194319))) (node (node (lf 7748434236364146507923) (lf 3309923) (lf 127558113624156) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 864770297587728400) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568553951430) (lf 864791188308672564) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577880247) (lf 1564760) (lf 16577880247) (lf 16577880247))) (node (node (lf 14698111115) (lf 837759151089598488) (lf 14698111115) (lf 14698111115)) (node (lf 35738221912093) (lf 83566373732376) (lf 35738221912093) (lf 35738221912093)) (node (lf 1827023) (lf 7379562422871689527354) (lf 1827023) (lf 1827023)) (node (lf 141304224653533) (lf 1099000918181838922) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 2214830097) (lf 837769597188259894) (lf 2214830097) (lf 2214830097)) (node (lf 98531217785703672605851654) (lf 9150593950447406153752) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 8855446071655795523656) (lf 1908841) (lf 1908841)) (node (lf 3195139) (lf 1044943972181000200) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204357) (lf 3178773) (lf 129751768203276) (lf 1204357)) (node (lf 319523) (lf 1116999922454822970) (lf 319523) (lf 319523)) (node (lf 40136939708425) (lf 1134992876326256668) (lf 40136939708425) (lf 40136939708425)) (node (lf 136905372803273) (lf 138553095848026) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 86321394720907) (lf 3342661) (lf 11409227818) (lf 86321394720907)) (node (lf 12953444497) (lf 1135030262339436640) (lf 12953444497) (lf 12953444497)) (node (lf 1513271053890732104) (lf 900825483422728236) (lf 1513271053890732104) (lf 1513271053890732104)) (node (lf 1153054011731837160) (lf 945832893937762316) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1677910023) (lf 3252619) (lf 7231970454783723536440) (lf 1677910023)) (node (lf 12953526455) (lf 105562780467216) (lf 12953526455) (lf 12953526455)) (node (lf 51133398278219) (lf 1008916274136809524) (lf 51133398278219) (lf 51133398278219)) (node (lf 141303956283577) (lf 1004410480452206634) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 121508719730843) (lf 837759151358033948) (lf 121508719730843) (lf 121508719730843)) (node (lf 516151) (lf 7084369463003828371480) (lf 516151) (lf 516151)) (node (lf 1925349) (lf 8043681241621995257920) (lf 1925349) (lf 1925349)) (node (lf 974959) (lf 9395339272) (lf 974959) (lf 974959)))) (node (node (node (lf 4630585349) (lf 3440927) (lf 7748479264659274694668) (lf 4630585349)) (node (lf 12282290311) (lf 927851485340483656) (lf 12282290311) (lf 12282290311)) (node (lf 57730333745161) (lf 109961632350236) (lf 57730333745161) (lf 57730333745161)) (node (lf 16846250155) (lf 9150566962934502342742) (lf 16846250155) (lf 16846250155))) (node (node (lf 11745239183) (lf 3277139) (lf 108863999754296) (lf 11745239183)) (node (lf 1089973376620322978) (lf 9150269686876188377104) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 14832787653) (lf 13825065004) (lf 14832787653) (lf 14832787653)) (node (lf 16309182643) (lf 1004418175557320724) (lf 16309182643) (lf 16309182643))) (node (node (lf 31337759285257) (lf 3383707) (lf 8560172059089269456956) (lf 31337759285257)) (node (lf 103916399648939) (lf 119856431841296) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956933029609626) (lf 1080987063388209204) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599003) (lf 1062950674377728056) (lf 16980599003) (lf 16980599003))) (node (node (lf 270363) (lf 109964249595948) (lf 270363) (lf 270363)) (node (lf 17248559293) (lf 8855301930079440338968) (lf 17248559293) (lf 17248559293)) (node (lf 7852597349) (lf 9150548936441364922432) (lf 7852597349) (lf 7852597349)) (node (lf 1958111) (lf 13556596744) (lf 1958111) (lf 1958111)))) (node (node (node (lf 11208417415) (lf 3457327) (lf 101165002326036) (lf 11208417415)) (node (lf 837765199679471754) (lf 14630469699) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 129206509461643) (lf 8855401011470265925660) (lf 129206509461643) (lf 129206509461643)) (node (lf 138554371817700) (lf 105012755791880) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 3422724115) (lf 3244381) (lf 13154058308) (lf 3422724115)) (node (lf 93091568025198314593337364) (lf 9664036880) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761367) (lf 1117015860944044076) (lf 1761367) (lf 1761367)) (node (lf 16980549861) (lf 14966816828) (lf 16980549861) (lf 16980549861))) (node (node (lf 101165808427156) (lf 1008895936393117712) (lf 101165808427156) (lf 101165808427156)) (node (lf 35738222026797) (lf 9150666003643397701648) (lf 35738222026797) (lf 35738222026797)) (node (lf 15101304989) (lf 131953610063926) (lf 15101304989) (lf 15101304989)) (node (lf 114852675792889672658288700) (lf 1099000917779185732) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1269911) (lf 1116999921649516590) (lf 1269911) (lf 1269911)) (node (lf 11953940559313576148996) (lf 136349643374616) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7986798631) (lf 7896134315027861192776) (lf 7986798631) (lf 7986798631)) (node (lf 17249050865) (lf 1044936275599491080) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 11476770955) (lf 3391803) (lf 93469628776486) (lf 11476770955)) (node (lf 11142328850567594852390) (lf 1117005970372755534) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 131405532717199) (lf 117653515960364) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040911055) (lf 12818513928) (lf 16040911055) (lf 16040911055))) (node (node (lf 29139004497941) (lf 3260777) (lf 134155988795496) (lf 29139004497941)) (node (lf 7010591510958326464662) (lf 1008885487811067920) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798001593970114710) (lf 1080963973643681844) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9150697582724241866934) (lf 14764728412) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 51129237069845) (lf 900827138058944536) (lf 51129237069845) (lf 51129237069845)) (node (lf 68723570810925) (lf 10200907800) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332555800609) (lf 9298023806540972556346) (lf 53332555800609) (lf 53332555800609)) (node (lf 139104664527037) (lf 1004423677276291154) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 4362346521) (lf 981884785264377910) (lf 4362346521) (lf 4362346521)) (node (lf 113812943986823) (lf 85765396987932) (lf 113812943986823) (lf 113812943986823)) (node (lf 108807751488355205487820872) (lf 9298239987019668127816) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3293443) (lf 81373255860236) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204359) (lf 3375385) (lf 9002758782482003574796) (lf 1204359)) (node (lf 1400995) (lf 13087801408) (lf 1400995) (lf 1400995)) (node (lf 57730333745223) (lf 9150404801462079504412) (lf 57730333745223) (lf 57730333745223)) (node (lf 9150666052579048063176) (lf 136355548954736) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 79174300680324) (lf 3342663) (lf 134151828045866) (lf 79174300680324)) (node (lf 1974465) (lf 1135043456478969976) (lf 1974465) (lf 1974465)) (node (lf 50033618214931) (lf 981890277923356716) (lf 50033618214931) (lf 50033618214931)) (node (lf 7986896947) (lf 1062972117002059788) (lf 7986896947) (lf 7986896947))) (node (node (lf 10268893331) (lf 3473785) (lf 8707709980683172020280) (lf 10268893331)) (node (lf 16711622839) (lf 9150449830861283524624) (lf 16711622839) (lf 16711622839)) (node (lf 50033349713947) (lf 14362001460) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445854497302812360888) (lf 1004423674591936554) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 121506840682637) (lf 10469531676) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564855) (lf 7896026202248525037592) (lf 1564855) (lf 1564855)) (node (lf 1925351) (lf 9298059838636526469184) (lf 1925351) (lf 1925351)) (node (lf 2105595) (lf 1098955282677071880) (lf 2105595) (lf 2105595)))) (node (node (node (lf 10000375941) (lf 3211559) (lf 8560199054298754662412) (lf 10000375941)) (node (lf 1908903) (lf 1008916280780783688) (lf 1908903) (lf 1908903)) (node (lf 127556839325892) (lf 9150485866255372320796) (lf 127556839325892) (lf 127556839325892)) (node (lf 62129722712109) (lf 8855446081551400173658) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 11745222791) (lf 3424599) (lf 129754720993336) (lf 11745222791)) (node (lf 33538930286643) (lf 7084252365015470014480) (lf 33538930286643) (lf 33538930286643)) (node (lf 14161584277) (lf 16107044908) (lf 14161584277) (lf 14161584277)) (node (lf 66528306159669) (lf 1044916484390510612) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 48932092846089) (lf 3506559) (lf 1044938474623008828) (lf 48932092846089)) (node (lf 138001394393259) (lf 138548129792016) (lf 138001394393259) (lf 138001394393259)) (node (lf 53332555816989) (lf 7600923349557583544374) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846250203) (lf 1004413780195098684) (lf 16846250203) (lf 16846250203))) (node (node (lf 221207) (lf 117660831105068) (lf 221207) (lf 221207)) (node (lf 9445602264933595545760) (lf 7600959361861928157208) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7852564549) (lf 9150593972437638709312) (lf 7852564549) (lf 7852564549)) (node (lf 2105473) (lf 15570108424) (lf 2105473) (lf 2105473)))) (node (node (node (lf 40133852274697) (lf 3277107) (lf 9932832788) (lf 40133852274697)) (node (lf 8633913991695749628042) (lf 15033172035) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1053955576127045770) (lf 9150593952646429409308) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584211047) (lf 1564680) (lf 7584211047) (lf 7584211047))) (node (node (lf 10403094675) (lf 3408225) (lf 129755660517446) (lf 10403094675)) (node (lf 30239992635415) (lf 1008885487811002384) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106488855) (lf 105564793733166) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147447) (lf 13289119814) (lf 8121147447) (lf 8121147447))) (node (node (lf 6107389979) (lf 734172511369134104) (lf 6107389979) (lf 6107389979)) (node (lf 33539064504349) (lf 702645108243398680) (lf 33539064504349) (lf 33539064504349)) (node (lf 1826911) (lf 9150512902146787754038) (lf 1826911) (lf 1826911)) (node (lf 139105067245805) (lf 108858027212870) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1237135) (lf 1335348) (lf 1237135) (lf 1237135)) (node (lf 15369543813) (lf 9150512885654113337368) (lf 15369543813) (lf 15369543813)) (node (lf 15638257863) (lf 9298086864632337252424) (lf 15638257863) (lf 15638257863)) (node (lf 17249018081) (lf 103359999082504) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 11476885643) (lf 3375425) (lf 111061815083046) (lf 11476885643)) (node (lf 11745452175) (lf 1008923977362178134) (lf 11745452175) (lf 11745452175)) (node (lf 1071978770998018190) (lf 864791188308672556) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1974385) (lf 122610311200776) (lf 1974385) (lf 1974385))) (node (node (lf 10182836929063844724740) (lf 3244397) (lf 7305757421183091310630) (lf 10182836929063844724740)) (node (lf 9076653868811560468630) (lf 7379517363785671557136) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426882121) (lf 12482723892) (lf 66526426882121) (lf 66526426882121)) (node (lf 66528306077785) (lf 15571083368) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 51131384569877) (lf 963859940656201752) (lf 51131384569877) (lf 51131384569877)) (node (lf 139101174472891) (lf 1116976278525018136) (lf 139101174472891) (lf 139101174472891)) (node (lf 106390194929471084095537184) (lf 117660227125306) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 9445872513900345131196) (lf 122610311200856) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6510092321) (lf 1116992774085738550) (lf 6510092321) (lf 6510092321)) (node (lf 127008023109831) (lf 10469343260) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282196226605860028488) (lf 123159127523406) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3178761) (lf 666609716570521612) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1335435) (lf 3522841) (lf 6936777489418304241676) (lf 1335435)) (node (lf 56628003266567) (lf 981890282822516800) (lf 56628003266567) (lf 56628003266567)) (node (lf 7047028805) (lf 8043618171436002656284) (lf 7047028805) (lf 7047028805)) (node (lf 7181262891) (lf 9150548944137946316878) (lf 7181262891) (lf 7181262891))) (node (node (lf 1171471) (lf 3342667) (lf 108863597101106) (lf 1171471)) (node (lf 32439284441139) (lf 6715299469142098378768) (lf 32439284441139) (lf 32439284441139)) (node (lf 12470512453668770955282) (lf 13422362668) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577896691) (lf 1004396185324437524) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282159251) (lf 3219847) (lf 8707809059874974351416) (lf 12282159251)) (node (lf 136902151184537) (lf 7896107262643771342864) (lf 136902151184537) (lf 136902151184537)) (node (lf 121510733439179) (lf 16643981364) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153058410180968632) (lf 1004418177570586674) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 121508719730837) (lf 1080953531236483100) (lf 121508719730837) (lf 121508719730837)) (node (lf 11806492703664705601592) (lf 9297978751853001097240) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990891) (lf 123158187999296) (lf 1990891) (lf 1990891)) (node (lf 2105535) (lf 1044916484389896200) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1105927) (lf 3309867) (lf 1062926485121859596) (lf 1105927)) (node (lf 1400875) (lf 1135017068199903304) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 119857237147676) (lf 1663051) (lf 1663051)) (node (lf 13429734148749317144620) (lf 9150666047623862812768) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1187857) (lf 3211609) (lf 111063291478076) (lf 1187857)) (node (lf 64325524299827) (lf 8264843985735028801552) (lf 64325524299827) (lf 64325524299827)) (node (lf 16443482261) (lf 1080977167783411756) (lf 16443482261) (lf 16443482261)) (node (lf 13724918087124272316468) (lf 12819185706) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 84628054252200188107194376) (lf 89619861766160) (lf 9003074060844199149628) (lf 84628054252200188107194376)) (node (lf 138001260044443) (lf 8265105194513416765456) (lf 138001260044443) (lf 138001260044443)) (node (lf 1567320846287716380) (lf 9298023804341949300790) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 2072701) (lf 891820484734795844) (lf 2072701) (lf 2072701))) (node (node (lf 778263) (lf 131952334995500) (lf 778263) (lf 778263)) (node (lf 680003) (lf 8855337958876459368472) (lf 680003) (lf 680003)) (node (lf 16443613413) (lf 9298276011418640646208) (lf 16443613413) (lf 16443613413)) (node (lf 8658067521) (lf 882798990016725000) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 9740205143287027277830) (lf 3391797) (lf 134150351650836) (lf 9740205143287027277830)) (node (lf 59927477723149) (lf 16644333688) (lf 59927477723149) (lf 59927477723149)) (node (lf 5302214727) (lf 9298275991627431346204) (lf 5302214727) (lf 5302214727)) (node (lf 7449927727) (lf 122607894986760) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161207443) (lf 3162467) (lf 14764703832) (lf 14161207443)) (node (lf 101717107957927) (lf 7379481334988652527632) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116164807) (lf 123156980039726) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130791) (lf 14966931530) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698127515) (lf 89620398637080) (lf 14698127515) (lf 14698127515)) (node (lf 68723570860061) (lf 7895909108658213191704) (lf 68723570860061) (lf 68723570860061)) (node (lf 778319) (lf 9150593966940080570422) (lf 778319) (lf 778319)) (node (lf 139105067049149) (lf 1098987173548294214) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1826959) (lf 123156241842228) (lf 1826959) (lf 1826959)) (node (lf 56630151012359) (lf 9298122867041077215256) (lf 56630151012359) (lf 56630151012359)) (node (lf 16577781959) (lf 8265123239698251857992) (lf 16577781959) (lf 16577781959)) (node (lf 17248821441) (lf 891820483057057800) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1155085) (lf 3506497) (lf 129753513033766) (lf 1155085)) (node (lf 16040452239) (lf 1008926174237950042) (lf 16040452239) (lf 16040452239)) (node (lf 5302198289) (lf 1116992771199516716) (lf 5302198289) (lf 5302198289)) (node (lf 13577380161132323242088) (lf 134155384815624) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10537312403) (lf 3375473) (lf 828755795830571050) (lf 10537312403)) (node (lf 66524279136309) (lf 8855256889685120040976) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332287234073) (lf 1008911876090232884) (lf 53332287234073) (lf 53332287234073)) (node (lf 113643749955258445950943288) (lf 16376127604) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 85837127663781805736280084) (lf 1008913529116033048) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 138551351550138) (lf 864774695634239512) (lf 138551351550138) (lf 138551351550138)) (node (lf 1153045214564941984) (lf 136351925076026) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9445872510601273245884) (lf 129749620613208) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 15100813469) (lf 900822190994817082) (lf 15100813469) (lf 15100813469)) (node (lf 7896134315035445444742) (lf 1134992876326191132) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835915977) (lf 119861129461846) (lf 136904835915977) (lf 136904835915977)) (node (lf 3293449) (lf 97865930522636) (lf 3293449) (lf 3293449)))))))
set_option maxRecDepth 524288 in
private def p40894 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46962b291a4835b08640d651a9872e46a293fc5bb0da149f609c927b91b2206e48a881aa4f3040c0a3482d905a070a93bc0d124a149d62cc86d0a4e7242435f48b991ba22e2433c91510cd49c635f83cf24df2234486526d84ee01cc129526b90262432934c6430c8a16a2933c0530871499602985e30809498e10c87310e560ad2930c0b70166009a1e7c3b9079d497e1cb86e302360bca92ec5590f9615da2bec54d0af9496e7ce868ea4b31cbc2a587789053220c414524d83ee493292bc73106853e7633286630b513e6e1cb811b05dd3e4e46c8913922a244a7c8cf911f2605dc0bc8f8c9f273e740b98f929f233e6c7c881751fb1495642a8884a4a71e643d08774a4a30ee401a80f7243a0f3a927c5650dd20fc4276524d8ab21f2c2bb88db22e1492e1e286310b51466601b9198868b0e541a25249838a491e0e78144908321d44205245a36607e40e781a68bc317842ee87b48547084c15152438e620d128e8c7cf23a149063e983b6a47f17cc91ec05d247723c43ffc8d30ffd48e60508272868f0e541a35237872a1cc41a3523582ba06a2919c63100f60952918c7b90d761d3a8bfc5b10be54516338866d0b5114262688508848b084403282448b031f6c2c04fbd963630bc0428c9e9a0745fc8a2841b228131466818fbd18a2140c6e14fbd89f613e46e54d039a063ef427b8bb48fcb09743f2517f884e103c8a350ff8a063762628cc51198e02145a1506589f613d427c8de89f7b2d7c554808516e1340e5b18aaf010a2dda678c4270b620f3a673c61d04220194908824522fe200a5c5cfbd20ca04c487f4b7d971e2df45c58ce7061a33c25c5c301060a340a5becb8f17162df41818b7ea45f1e843cb871ca45b382c70c85351c2148ae08e84eaa45300cc1e85227838a073c0a35225872a1a843528342a4471a8c26243d18b6a0f423f2c5b50c3a0ee4108806500661f92446c8d3111948860e281cf0299204e4698812a43f16fc3b786d0a43b223c40ac87510291cf62c785910e7911d62b080b108e9486e1c987df04160eda90cc7df0afd485e3e9877aa42b196c1c880a104e10e8e3de838b03ee0da41d152138f7e0e821e6c3b90b6a0f32908c0652379483e8f587cd0f6948361e185670aca1012903c7df240d482e14380750176115a8c0c695019e1b048c082a490ab247442a5209996a18ec70a52078ac2082c2c052058402480e05880ca829f434c2d990d48297052c0e3814ea403039425642db871e0b6a3fcc7f9110d47761c591dca3ff00bc1e651fd8786013405d8404a3f701c422a51f982be056c22a51f78aca1944013815903c147d62468481165547ce43b8849925e21228f8c1cb03ba032a411c925104547be10191ed823a05328f5c72d0e5616a28f4cbf70a6e32ca04ec6290ce9026604c800d0139479e0388456a313159c05d9188a3cb01c422c51e38e66129c29651e18c5a16a28efc5b90c4a192a46dc87f11ba236a8eec1f70749476e10080cb028e01c48ecc037231a009a8ebc11b04060c440a651d58e52055c19551d3872a1ce48e8c6630f69473e2b0854f0af947362b183950e761ed28e5c03b07b147262ff8714a38f1b2c3bc41ad8d5e039415841ab835607140d651c58582033c07c51c38ba201241f447f9923e1fe238fc7310f691c6e38f87990e3547063e78774892719f424951bf8e8619028dec02b0186022a8ddc7730c990f261dc83c8a3731d0c36051b787720f428dac61d04ba18fa8d9c1f9029146c61e68641235f222447bc90f11ed46b63a286c0a35707e4101837c907708040a647e5848a20ec3f2888507a146a6376812705e5469e06880f8a34b1bb409384ea902323f440851a383862314492882ca3431c2438687b4a33f00e41ec519d8e0a246640e88dd1231466e397852ca33301bc04951978ac216028c9c3c5232546568ca8143021146568c681e1028204228c9c63100f6115a8c8c7390685463e037827504a5463606b80d503c1462e27286eea303215448e8908906b460441a51898ce611d28c3c5670ce611e23bfc25b21211df63be87970efd46160288026a2db08648b648398ace11d23fac7f51071226648e889891231f9444851839122460648e88eaa11b187430d908ca2ff247441d48af91d6242444e47ed8fda22ba476c5c907cd1fa63f488ec913b17cc2c386bc90af1fb442b48938fd2224a41bc91f106d1fc63f8889ca2fb247441a483d921e20f28bdc5cb0be5202e482880aa2f307ec04881a48ca3048409280268c9b19442c7864ca2ef048c08f8026a2eb046408b8026a2e71cbc0af852c838307040dc8727065a1d44436892f124145c61c583a29a7b03641584b9d810a03125c7cb9d1a7a0c2c17f8b8e9a7b2e7469e82fd17612e7618482fb060e2e728b7c2150502093a8b6c0d90d4a0ac28b5c1c7039e06a28b4cbcf1c2613d4702516783f2046c0a6516582b6057c22c5163839207440d4512f85be0c8a896d163225a10a489751638842107c7ed515d842a16641548232a2b745648ad915d2195458637e8137179d45668ac82c5056e42a28afc79f0f2e05741a2515d8576426a8add0ab22b342e415f9098a2af371c2468b1aa2ab121c23e8df6a2a7012c02781e0a2a30c5408d814a87970ee41e5514fa29e45440158feea2a33e648a7c02d00623e3a8a6c1f70741) (q (ReplayFast.packedGroup 6 0x458c0654fd9a066030c7ec533f83fe4bba99ec1ff0af54bf61ca92fca6770fac2385339a43215da99bc2090af54cd640d887b07494cce3188838a6631f442bc532f8fb615e2996c87502aa1c940e184d30a354cae1f78472a653179c21e532782360522992c20925e54b36129824f0c624b32991c2990c994c8645b88d8a63f0fbc23b531d87d610ca98dc2970c994c668b8931783024c56413887ea6271aa43775311812247da978c15325e14c3e0ac815b004d4bc61af92f0a61b044409e530b85ce0ac2984c15d246d4c1e0ac80ff034d4c163cc87a10ef54c0e40488faa603496425c81a6a5ff1b943da52fd8e6a0d1497dc6a90f694be63308270a5ef1ce41a352f5894214b43d084eaa5e71f442be52b986d64ae2978c72706594bbe3ed857ea5db189c12852eb8fb6473a974c7bf25cf45c4972c75125c7242c43c52e1820203ec01352df84820cb296ec8b709b915463e88550a5b7040c0a548f58fd223d296cc613237d4b5e0eb8144a5ab1cec29852d38db6045426e52d182360bca967c03701294b360b4852ea597208c41652c9905224aa963c1570e520cb2960c1f922f24b02962c6c70ee94b0e344843ca58345d40a352bf8392075c0a352bd82360bd295dc11302794ae63df9170a56f057c29752b58bc6100a959c1d101954ac60aa85390a3b1c9428e52af83fe153c2bd52ad8ede1332955c1f9020606920e0c7270ea20704490884904e14aa60b4873b0a5d4a9e1f58472a54b0fac23b87a909d94a8e0f492a18f9245c294fc209232d4a763298270a537203443f52998aca12848b945518aa24a3294bd17104ce211c43e52958f9645c2949c07101354a46397852e920f2204483528f841215fa40cc82310314a360ff857ea517207443f5289834215fa943c2050afd4a163308272a5071fb44455273915249ca940c7250a3549e60eb814ca47315dc3a892199216235a909c3a7070d48461029196a417223441851ff908220ca8edc07323a301ec41c51c9838623a28e3c66708ed47160fc9278a37f199c34751b987d613b28d8c0e50d5e0aca8c7c84504c546063a785b30ea145361e291da99e30ee48d8489d8b5e2272673c21323012e761e2920a915f16bc45749398b6646e249bc5b3237d24d60f38b9c8afb15842be493384ba339a497c02f19e1249639691d092470e4491c491f8ac2486248ec38b24250f461dc83d0922b0ee48ff490f84ba4842476c3bb11d9241601a91c491bb1b7c8e448d38f9a471a463c217231d0e961c583a484e30e4413842438422090a1f1c3bb07c50fa61dd83e885bb0e3c16e4227841e089a111c20f0445089610782248443083c1104273872209ca136c39104d9111e1de844684df0e4413742a584260a92441c38b22990e861c583a0873f0e2c1cf439d87160e7224ec3bf09390f961dd83e487cf0eec1f34499877e126224dc3bf093514662ad85188a3b156c28e482f910620ba440c883110121ce441887290d7220c43548539106214a40fc883103d070e46e81c2904f2374413487591ba231a406c8dd1019207646e881c801321d4004480990ea2022400c8751001216e43a885a8fdf234c3f748b191a622c2481c9051205213e482884e908f24144234861922a218245bc915116d242e4928922918b2494462486f924a21ba42fc92510bd2116492884491cb24bc47247f3925e1fca45ac92f116921b6497886c90c724bc43148fd91fa242a468c8fd11a1230e47e88c2919f243c46748a5921e229244dc90f113520164878804917f247c45f48a3923e228a46fc91d11bd1f8e48e87e2915324744544795926a1e52498c9390f2924b6498879491d324dc3ca48e792661e52472c92d0f29162e472858a91c7238c2c548e191c2162a46fc8df0b1520ce474858a9063239c2c541c39062070a417c833038520ae41781c28fe720ac0e140098fe600223f7c7ef00111fae3f580088fcf1f9c00447e38fc60022195c38d06550cb61c6832c8a37156c28d44d98aba136226dc55d09b513762ae84dc88930ef42244445877a111224fc3bf093d15de2ac8576a4db085c936525d83ee497292bc39524ad466e2b1919a8b0315842c0524187264902915c5652455492e10b924aa4870e5492151dd8f9647728fcc3c523f147ee1e291faa4031abc90051e5878a47928e7c1ff239d47561c691d4a3cf0f148f351c38776470a8e5c3c12395467e1e0919ea3c7158c8f15191872a46428b9c54b22e50a1e1cc828688f3159c23c424f842e093a129c21704a5094610b825087b30f041ec45298ac614a222dc3c508b511561e2845488a70f142294d3d843234f2239c56708e511c62b3847088ef159c23b42f1872e0bc217ac39705e90bde1cb82f686930e541a44343872a0d0a1a0c395068108ce10a823284ab085c12a516f80e645ba156c21905590ac610c82b0895b0f1c25644038786100a277c56509dd13b62b284ec89d7159427542ef872e0bba179c39705e50ad610c82b4855f086415742b384320aca12bc21704ad10161e1840488030f0c20043fd87860ff21ffc3c307fd115e1e2845688b30f1422c44e78aca139a274c56509d10ede1c983b68a63158c298452d8ac614b2295c5630a5514be2b1852ea2cb0f148b2457b8ac215ea2bcc5610af115fe2b0857ea4cb0f0c932525f8632497a919c2172465) (ReplayFast.packedGroup 6 0x3e0c7378d771aa1038ea208e0101c62f1a6a8c2351cf21e7c1cb87ad07261c7472e86fd1aa13e0e11b8eba9cdf35dc7374f55902603e2792c61f088d35de75d8f251aed35465e7943b1aa13ab60e581d9028e1e7c20c84d1176a13d40988dc71d5a12bc2bf4f259ef207643d881dd0f3e072c1cb87ad073211dc8cb8f832396467c1ec814723e2002c00682330b2e176422b8e811db608d438e94411e4a3d52a20c4cf22d213cc27d8bcaa87f143c61f543b86020c146d14f258186117c5954d779d763de40ec81cb072e1eb41cc839309da366c6a48d770bb208e4119814d00162f1c1ec81ef06021854792943b1c0935de3d68ebb1ef2076427683971a920e4c6cd943d178e35dc18082351e4935de3d68ebb1ef20764276943d178e35dc09a81370f5a3aec7bc81d909da2f1c1ca879f072e50ec70287150d8a0abaa1ecf7903b2072c0a38ea18876472a6bbc7ad1d763de40ec84ed178e04d409881370f5a3aec7bc81d909da2f1c1cb8d49072a35dc3cf943b1c0a1c542608d17053e3a82a1dc3970f5a3aec7bc81d909da35241c98d9b0f3e072c3e282dd0a02218c70088770afa473c1d08e0706d630f22c3c3e90b0e1272a1cc7ed112950de27a8e38a86b13ec2808b3ea8672d0c55784f5169550c62af80a9038550be54f8303154150b60988bc09f171e9c0e984b5097614b27c1c23708763de61cb83991e63178c02982329e573cac7988f830df23de2798c6fd0df63e2a795cf251e561bdc798542b8c1e1c52a14c597002a08caa13c62523c9509600a8094a8474c540bf5421826e01721f1c5c907c5507e28f91e4a83b1bdc35f541b872a0e5c07286af056950663128646a82f1cfc32354159b760c1469d5413872a0e64a025411872a0e64976526b81ee49ac35f540f83360df2a06c6a5055d502e1ca839306f95026032808c981f10941e74c03980a300c1a98c0ea80f0e541c9837ea80b01bc12754038de20c8aa00c41b0b92011c1f453ff8bae100a9fec69d01a612729fdc1d9039605329fccce917020c0467d53f78f3e1eb438c53f58ede0dfa904c4fb24114fce1b2891ca7e30e3439388e49ba7218c43b4b1d9ba62c746e8848516452c7624684811639374e5928dd30906379a97dc6ad25f54fbe3938750a7db170c8cf53eb8d8e1b3c8a253e98f3213b29f3c1c910714f960e78530a7c704740a353e1884645fa9efc045005e01743fc83caa30b078406f9184a7bb05a439d852ca7b71f343658718a7b31f5c38c53d7815602b401353d58a9e4a363eb928ca7a724d494dd29b07494f460a987270655247e105891ea79f1bac17b53c78fae465a904c1130daa136a496c86f125947666fe84811c31452e037821723b10b7618281110dae0b72894d2091c2143fe2588530a0cb419489486fb2295419637b86fd22552f6e7188be7177a13dc5ed4e31a0ca43fc71853c3999e329c2818b729fef4f0c9e34ccb82ee05e47fb4bf997f2332c29b8bfe97f314d429d8bf8a78713fc9e153cd8c761d529e5c12709dd4f260f8813ca78f4f146ed850117714f1627984f517814f0e27e84f117b94f0636a8700a77f05640d140e38a0245a206fc0e301be07829dec4a109cd4eee5e8853b16b94ee608881131a914ede0f783650f7e0c1c1d053b5872a05740f0531f8172199c98f539d82ba0d1a985c05726194b768ae930aa3a31f1c31d87250a6a1d42671c55123a2338c9cb529584520a1a715c237087935fe08a86db25ba21ea671ce2b01620a2c14a9341273a01fc0478ce31b4632e40fb9333261235fc120834f252a21e44228260a667094c33593329c5715447098e2b276712046fd4e2ba3a2385a59ecb3d1c7e2d3c2418e2a967b2cf424684851c4d2cf65a5848116794ec633980bb08ed49be93786bca6cf04549b352c7869e090496353af891a37a29d6c19323194eae9ba915aa7530cb49d29170a74f07dc120834f0e52055c94a832d274b21bc43c53a380de211e31382529087196c1a7824104ca210c423884910fa09c40d992a0a3a30a648e8530986f24c229d0c1f7252947468e88b34a73f055c436832ca3a34e7414b828d03ea120c9cf86350c861a0c6718dfb1b4632e48e88d7f04820d3c94a918f10f14746398837923a14e7e9ce848309121f3c6e592d91bf547460ae923727264744129539b84820d3c1328843108e212443e939aa73b1544709539b84e21e148b85397a72e2cd29ccc15d24854e5e709848d1c2d4e5617d8b00a72707449368346a7231ca49b5538f81fa0414013538d894213aa9bdd37b02c60ab29c5c5bf0da1089e0228226a713075c17b538780ae04f29bdc1ad26f60aba9c2c62f04a94e0e07781e502fd4e063928750a6ff20744345355a6aa05fa9bece130a7631129bdc6ad0a594de61bf81a68b9f173c1135377853e47529bac0d905594dce09384eca6e3047427641c1848207029b7c4a10f4214b29b6c3c7078a14aa9b5c241242a4d4c1965369848248529b3c6db05b54d960b3852ea6c705340a5810522e94d8600b8108903320640bd535f822a1b6c8e4535d8f2e1e6c9adc52f26b3074441c5357a59206029aac82710e14d4e437884aa6a3206c415534f871a21b43f9832b02164d3614e82f2a697074429748e18fd223829a4c4a123494d1e04593459012223a9a1c7e9110d4d060fd9202a067))) (q (ReplayFast.packedGroup 6 0xf84a3f4f559eaa52067d282c11f313d5631886250b3e165c34983bf05660ac41928f991f723e8c06882c7042201947aa8fa7107e0b7c45887ef1f42127402484cf28ff100c7d64245848a0c94159444980ce03440ba850f01f2203c44c88a90892162424f547d8bae1002a3dc811100d51e615994778b3e0952a3ac32f246551ce1ff8faca3ff16cc1608fa505660c941978fa3042247faa38c45d08be51be2008faca8db0c941978fa505820a9242cc8b110b151ae3ea871528d31ea434754678dee1412a32c2c902e6469aa31c6270c9d5186313864aa8bf189422b545d8c621162a2dc067011550e60af8530a83719f431f54078b96011411253cb865e0aca98cc0670c36111a8ffc61d23fe3d5292ac325065e3d547d152518b92106c02383e6a35b172420d94069ebb127ca1c88ec9eab187412e82449dc31cc43bb42278b96089a76dc5c9083617ca761c2df056139be03c807b068d361637693ca9ad710f41fe4cf98f8a0e84672c3270e01335695c8c1f8fe621da446c1e926311b06069869d093d1a5e098805c87a3189432743279102246a15bccf91d863b4474082b71d920f4434b8e991d9a0af40678ed107720e241ca839707320e4ca098ebf064e3354672821d04763d747798e57084e24bc928888702561fa419186f10be51a5e67c8ed11d020adc1e88ecd1d923b0c3d3879f072e0e4c73782bf1dfe1b041ac8327053e0d3475f8d3f0d2e12fc3bd46c19d9a0afc77f8ee70f4e0e543cf81cb03a60e4c25c84bf1dc214b4776857f111a040c76d8d850ef61b046b58363183d3b6e1ca839306ca0dc460c4d859b0a361c29b8c22911b3b441c4839707260c8c37887111eba3bcc2e5842327c223c444683c89cdf0e541e88ecd19f23b0c7688e81056e3b24a098ebf064e08ec7798e57084e10f467a48f991fa23e2724c7c50e02241648d8881074921563e283a48d8314343b694271dda143c76d43d199f23b0c7688e81072a0e4c1e8940f1d310f460678855121a0f4477f869505821b021e8c035019e0e541c9837f06fa0f440b6888f102a03d472b81311dcd215601a83950726204c44688551dfe0dfc1e8c76f07a23be242ac395072624140b6837c8d8316dc01a839507261b0439f838302da03e4408888b236d0ade761838905a63a0442a85b50b6e3be477f8e4905720adc74c4e498d2e3afc1ca83931cde0c9c7244e6f872a0e5c67248559d8639bc7408e99056e0e2416991ad1dfe21547aa8ee090ab1a541c482d301a621528d6c38905a612e477080d323590ade1ca8393056e503c7664f559dfe0be43cf81cb072e1eb42598eed0afe3b9c38c86fb0ad6357a42ac2a310aa24247aa51ad89723b84773869d083a0a8c92a83c89eab1afc37d8ee69cdf3b0c06782b91cde494420e8ee68feb1fd44474cf9a8b633e47404d058fc6203a67cd41b072a0e5c1569375055e003c066801d0d4a33e41ca839306fa06842654cf99dfe3b847688e99006a1a4476682c91a0a33e4a228ef89a0b1cfc360890d0136204c0b691a699f300d41ca839305921d148d68cf91a0a24341a88f54a8b7516c2db8ed0a8b70e541cb940d1dfd5166007801d012d515e30e863ea8ab005404b5453801e514600e8094a89f4a0c24e544d801e007404d544b8ee6193aa24c39907261a2414d51ad8d2646b2a23c395072e4dd2a22c5910b3e193a34bc3950732189c34b49378c3a24daa21c50f0891501e0239406a87b0e641c9829aa877016ca14d23b0be1501e22f83e69d13117c03384469cc33984017802b1d11398673080331c9d3aee2e485f087133aec11b8388a807066c04d53f59a660c146ca4f83805e0f3c3fc805a9ef3200402e4f5f8b2e193a6a8c2512852093a1c4cd5107123d7677985b11da13b5e2cb86469aef16342cb864a87133aec6a883889233044c9e083e9923204e21c4c3891aee3d7476b8ed103b2072c1f481469daf0e246bb8ed11eba3de476b8ef3081a0fa472b8e991dce10e40988b809ebb3bcc77f8f5d1a3e1bdc7734f5d8f3e1eb411a87169cfb011c02e4e798b3e1b426bbced11aee3de41cb83931de63b5c761840d1cf23b2472b802f008e39f477f8695057e3b34a03873f079e223c445880111fa017435e8ead8256500a73ecd771d860fa474c82bd1d9a340e3b7940687d33b9c7bc8ed71cae011c0178ef3081a172468188850972224477084d107d139e61ca839305760adc77f8e49a7ea3b32681cf79079e1094681438987123922737c12f1cad39267618d77872a0e5c1cc82af055a166400b823287130e24779469780de095a33cc06501150e2672b8f791dae0e247688e491df21a5c33c8eda8d2f00bc2e4841b008e0eec109861b079e221444788871122237c4008d768cf300bc72485c90836011c1dd8213071239bc75f861d1cf223c441885f10be61a7434d86970f8219e447488b9079e2214447889110020fa4904805c9cf300bc20d888d079d39be1ca83991ccf18c403d82569aef1fa447683e90d3a1a6c34b805d0be217cc32c92090f8222e44744d519aa20f4c75d8d510b7a170c6bb8ee69cbb1a54470c8e10be535de7bc879f0f5a1c540ec84ed1aee39747ae8f5f085e1bdc6e54e5d8f3e072c20c8dc31b963ab427984bd0afe371a6bbc79f0f5a1c5473e8e671cf21bdc20b8dca9aa33e0c75d943d1d76) (q (ReplayFast.packedGroup 6 0x11967c286fd1e65110677b8f6708ca110437b8f6288cb1e743d5871488833d8c2b0856b1c250ef624b83dd0fc50a867be8088848b3c2460582451e863bdc7a78f490dee019c1de8e4b0f561e7438a85610aca155c2b185671cca00ac21782a11e0a49947a084391baa37a46f18ddb08ce11942b7856d0a2a144c26b84d523910a867a4842f1e9e1bdc2d785650ac6083c2e580450be623ac477917d0fc623f411384c3078e480442d8f1d0d220a8435f42458f56302c3ce87151e123bdc2d88033236e22144488441048a1bdc4588e73008a238c6b5c0c31f0522c677b88b11ec646b47394245806616c48db88870fd23c2c12248b18aca159c78392651eb1110677b88b10b96172422048b19dee3e1421180330b6246dc44387e9111e20043d5879d0e2a0914261885b0b3235ac1ed8433116239f473f4d6b8aca159c6b58f609e17172c2e48c4b8aca159c420cebd24ca3b62220c5650ace3c2c9328f60848b00cc2d883b90aca158c4208f671f0a46dc4428899048a130c1e392011e46084c46f8e0d0ac215942b384411c4e387c29b84f51896040ca32485b8aca158c42d42458aca158c2c48691048a216c7b94841806616c48db888b11fa130c2d885650ac6036c25686910b3e164435e873f0e8616c477e8eeb08462102784cc0b1dee3d947c380670b5e3c4c78b8f091e9646dc44387e91eee1bdc9f04f099dee3e1c2d7879d0f5612dc7b787151eee1bdc784842f1ced3c2678983bd0ac215942b185671e3213447ad92651e1239dc10780450be623ac47887e30ffe125ca1b805c9e3315947024f17805639da789c5650ace172c2e48f0924ca3d6a605cc0b1d353c4628786c09e1b0cbc1c24c0b9de23bdc26084b918163c3476f8ed50c3e16c401991b7110a2264a434f0f81b20aca786c7a503aa3c3c7888f131e2a3c5c2d880330a1e108c8db8885110e226445487e9048a1b04a4485851e1a3c6435280d905660d1c90f86f122fd522630d9487848a3b92605c4b9098201fc77b81cd03aa158c76a8ef11dca3b7c2d88033236e143c0338885111e222c454880911a21b0476286a501b20acc19781a91d9e05e4046853f06de302a9e5c6a527953df67be805aa4fb044c0f884f50f7a49f42bb4f5f8b1a3d7aa42cd1b181214dc68c54838ad6382249bc25d126d201e403881101e951fe25f877688b7158c2b3807b0c62116aa39c0d928e31a94159546f83b607340a354658ac2159ca3240a789022f32052c0a5014e1f8aa36c8fd0d7951965e984f317ad512e971874ca8870cbc1bf54358aca158c41e5433865e0df2a0ec2f70645505e29a8bd0a5cf02a497c52b58aca158c6ff85351c0d4ace0ed81cd0299487690e80f4917f22fc4434dcf963e37642418dcea4ab20c434751ff8aca2cb42b28567234e120c6f951a78ac215947004faf890237ca7bec8050ff53d560ef81cd019524b6394892d26ed38c63e4839e94530da438f493983ee1f2c392853506ca4fcc486d2e30e9d238e2b0856511c613dc27e8e0091c73df42168e7291631bc42b085650a0238c242dc0db095921062f786770c9120fe27d8d28907b0f1c90048318ac6159c3f8c62508a504f636a81130f8a0c341d2887b103622dc489813d09ba106c38247eb8e7605a41a3471f8f7e1c94973469b8d361c9c152450d80a64ad224fc7d50e3911263e7871e87bf0c5417a43a9a68617c2121c1c52565087e01d8f991f76087c22482c71f4e0b247d4948101a2395c72d869307ae003c0068495098e090c7d7845708b2143429285490a46151c24f88b310820ea492a864f1f710ea6156838105c60b841d483ab03c211bc3da424380763e6422482c71f4e0b247d4948101a21a4c1ea83d70052003c00583bf00ce090c45988ad0fda216c44d944b1f7216cc30d931907be083c1088fa11f460b7ca3682ac87bf117400483df0b15090e01d8f9908920b247d480d10d260f5c00783bf048616642e391ff28963ee2224c03b1f32034434983d5001a002c2248fb90fd622c43f8849f093a143426784591f5e3ecc98c84d108ba51ca3f5c4491f7216cc01d8f9901a21a4c1ea8029001a002c1df890d12721afc7da8fb311c63edc41e8faf0fd6127412184d10bae3eb23f5c61b00ce22cc45687ed102a226c07b93190a06117451487eb10620f7e2e383df28dd20f6068869308b214342a1849f1166205407b85010a06371a224c03b1f32034434983d7005200342248faf08b2143424f88b3102a469c0ba8fb50a8e193a407d4352865112641e890d00763e640688693005211247da8fb3107e3ea4a32880f1152127412184d11f5a175c7db88e38b5e507241fc3d7289520f601d8f9907ae00a44099465234e3ea40ba944b1f691fbe10493c68093012411243e1851a094a151c677282d087e01d821f01a23e6210fcfbb043e165c30c869307aa002c7d78067048622b444d9471088d0916033944284870f54005849d0fde3eca10fc59f0c321a4c1ea803b0052003c00586250c62087c7cc8fb91f4603442d9825d042201941f08244843f002c007802900760f547aa86310c4a165c30c8693077e3e647dc8fa31f4a03442d9825d042201941f0824304d23ecc3f7849d11661fb442d80090b160a8c10f82d104663e823f7c4cf09a251fa1f0c5970c320efc41f883d11621fbc471849d099e) (ReplayFast.packedGroup 6 0x13d45454e77853e0b3a736c66b0b5139363d188389bb301e4292845898bb01bc12a496d8f361e8c3ba48318f9a1c5226bc1fd076d0ef60aa83bc882f07ac0bf43bd83d606021ddc30306022f9a069c7c3278103361608ec4811b312c1dd81cd03aa158c2b385e7019a12d406984171d2a3dac122803101d212ec0d28f7702ea135ca1f8f6308b611544188f1500c63e04108825d011a30fc61d83bd1005105e06684b5082e25b425d8f6e92db312c26885e71896033420b84bb234e15942b38df30f5e1e7422f84811eca495470144179896034c06685610aca07340ea8533082e134426081a509ae38042b28563125f14dc6ff44d78aca30f220bc53301a6033425a81cd03aa179c748824501d20694074817503b607340a38ea31cd9034e0668c4b0bce4fb41ed843a819b3bac20b80cd1d3612e46ec8c4b07763b1477284d709a21a74069944e8a3313449fe44d7925e396a20bc5e7019a091474280cd1d363af48b682df1d96312c2f380cd1d3612e475e916d05be105c77587ab0f3a1c747728edf18ba143c221c4bf1de110362408ca087bb15942b180cf8d4612b2066c0cd1dd604c472d40cd81d207340ed814718960f6c2f384391bb210342d88035079e223c4008815110a3af43ce85610aca1eac2b1856717722eec5db8bbd12da0f7475a8e770886033406880cf1ed63c7c9e286a51d861c72221c3dd077603d405287e303d6055422184d71d7239ca26bc55709ae134472691a30a3139de07481cd03b6051c2b08bbd0ace2edc01a83cf111e20042588e771d73120c02c4eb581d215942b185330a6e131407a86a3019a12b26eccc4b081a0f6c0ed85610aca07342b185e71e9237640748e650872051c0988bb917762ef426893c51e8a1b2c2588bc30a6a3d2a6eccf49189610341ed85e71d3612e47a284d1097e3d2c21c85610aca15ac6ec4eb38d4a1b42488d3c1116a2442757c5bf243e1dbc2cf86489d4b01bc13a824e9d4704c45ae4e9f8ede192274ec19b259d39fe36583868c7b222447b863c9c7b005404d48c78ee61552420d17d0fed17be11182451dee3a147818f0b0bde189c9d18269118e3af478585af1dd6396c37b861f808a17cc41a82248bdf158ca138edf1d82187c10885af286a3b9434983bf11be23ac48485ef1dd5088e74d82451dee158c25c8ee51d0a509c26084bf1dbe3b5477885b1079222148be88a91e223b14a39916d10820b7c75e85cb04461e940ea93a31c7a0d1a72ac06f04a5088e8b682df1d7a0b4411148419d3645b43529473048a3a143d281db03aa1eac17a8841068e392e31388c690831e743d58840844709a41114e3d8ede376e0cd92129987200444b483f998620fc5c34cc389e614045c24c5d8aca158c37e84d11c5d23e62e0919e8bdf1bdc2f786bd0cee1cfc32644178ac6159c8fd440d882e10347a448e3910a0f22470c2b106911f96037809a8d830c1c2b7c13925160e8228ac8e118b9110614c8648848b091441884408a27120c66144418d823acc3608efd048a3bdc3d2879d0f561f9475c87150dee110475a87750e86386a220c45b1d3e187410885130b5a0f142b784af08823abc1df85148adf15942b18ea509920ee49149201110a15bc75147e5848a1b0477b8efd0fca12c475783bf08b63a7c30e825d0b5a12ec75288e324511f9677e86c11d6a3bdc3d7879d0ac21a3c33e856b1c211b0677e824508b63bdc7608e3d1de21b0476a84b71dca3bac3f284c11e051f962d686f70d2624dc47c8e4a8d833bac6ed8f030066187412e80650b5a108c67883cf0fca2214447832511522024a39808d1d8a14e436084b91dc938f622d8ec10c3a09742d684bd1daa00cc77584231c79392e3a186bc8adb108c2b693e09c7b0f3c471c8e31111376e1dc8937235e48a26b5c01d0211238e47b941a91c338f429b8e4091630a6c11a828690831c7490f46bf81b20422152c0d3054915b69a183ce88cb109c48a4245848a3bf4122807f1dee1ebc0ef879d0ac207342b3867d0d1e37e4708848301962cca122c56d048a12f445888e118163bdc25e88e309663b9435f819f0ee6484c25f8ecb1e062104232841f0d2649c415d8385065e3b1235fcc0b09663b9477b84bd11c63b3c25f91b71e06222c34988fd1ad61afc1b786bc9ad71bdc7754cc1833e1dcc9094c0b897a3b52471c5b11da92386019802b1cc922c612288b10ad921062b285671daa3c0c7728edf1d820ee42d880330d2646dc108861f110a237c2e585c9108122c625f84bd1dee1e742b087ab0ace1c5476a8f031dbe3bac2d8803300ce46dc37b888f1982333c40484830115216e0fb87cb074a236c92e456f8426237c34e86951d5e12c475c456d80fe077c0ed8561039a395475981470196030c55291ff09ea2cc228ac51309763ae475986930dee238226ac0451ad5091603f81cd03aa302c1228eb5034a1352289c5650ace172c2e48e9d24ca3aa226aceb91dee1e742b087ab1d661c5437b851308cf311429b8e12888310bc72a424598163c24122844108ce12dc3ce87ab0e2a13542b085650a2645a470981030a6e3112289c5631c1913562b18f6b0a1e3832233cf091816091422084b71dee119c37b8f6b0a1e01fc0ef81cd0ac639cc06580c3165d119e2b085631f0a3dcc2878e090aca158c2798dfe88cb119437c86f71e51)))) (q (q (ReplayFast.packedGroup 6 0x551e45c887e87d30fa438255458a723672aa1c4f717bd550631d8d20976f12045db550d8a925432a27c1110dae513aa9fc2fd18ed54f63cd87a9285554ee2448ad0aa73046c18a883aaa6f07a41b183a0aa6b16642cf8674aa6703bc1b194a383ca0e8443d887f1036209ca5152c982fe4b249185531860e347aa97c1c709d52fc65f88bef06a2319a5f8c363069a2fc2a96c6d122b545a61a19169068954ae0b28252aa53548417b4ce5861a4edc35d8ce4aa4f128c2755525839e466aa91c4e7096a10e2a90c1cf0691547e01b8108aa3b1884324551b842a086417855198c563952a7ac1e50aee236446b881b1046528ea518138a6ab53d42bb4f7d9efa0d7c0a99354aa2f174c30b55158c42192aa89c3eb29fd39b63378e6caa231e6c3d486150e29543e183856e97e70dc45f9550d894e3ca22b7c1ef0add540e2f695028adf03bc1b1856eaa1713cc64a5509878e0f0c27346af84320f1c35785a8aa0f185438e495b92b2256c2d449c39382270c2d449bd937626f42d45505831a026aa81c3032401540616490e4998f0b048504cc5998a333c2788cc6998b13f427b8cc48f0719442764707894648aa381c7070f061c0aa7fc4a309cd53f625191a4a9f708142c054f9817a0782a7bc1eb156d2b46568847b159953d646c88d71226242c3808789246153ce0398252a9e3371c2818e12a9df14c40e784eea9db1c940aa874f259205fa416c86f10594ce699c93eea9d70c341848b66a5131b3c94454e98a964adaa73c3e90e0153961978250925b156c4964cdd99be120c66e54e388fe32baa70c20b0b01537e09382f6a9bb429482a841b2901136e08a84daa9b71dcc48f54d98f361ea438a54d7999e0c1463e492d871e24b2a6ac48d09022b42852d05b214a43ba661c0472802330c02d50a585824292a69c377056553460e2852ca99f0c341808d62a99b07ec75a54cb8a760dac46d54c98a9a1332a63c47d195d53160e782f6a987044479954c1822252fe0778818a97b1b5426e481983ca206409c54bb824a08caa5cc04725463aeaa5bc47d1b4d52d63d887af0f520bdc19c81e0a96713fc2808d94a9631b5c1828704a95f0fac33a5351a6a204e2a56c4f9198d3196183830118c952ae09382f4a953121c56b45d186f21dea024c5d10091529e0e384eca94b071c8cb53e1a7c249c2a28c0e128a14d5e0f4836b123923164628878830705549ab9380827f060c0d78184827704fc0d8813aa94706dc0bf54a1976a36241868dcaa93f2bd417f8ae6953f527ca508a9d05fe2a7aa50c30506162b92a4fcb011a3e0bf4557549da93a347c677830517115276a4e830b05fe2e6aa4ecd6305fa2faaa4dcbaf061636ea84fc2c12095415686c90550582427aa4cc63b1b49525e31d8dcca92b5254215841d1f5552567d98421219d524e70b84f31c0552460b483488ff31fe4030548f9f6610b4870548d8a022ab28cec6d7233a3f82a45c5cb280e522641a85f0a90352047dd4dd38f8a07bc6e954879b52120c6da546587420c9c38252898f461e6c944545186620acaa27c81b10ce244c799813905821c02a20c7f700b550de3dc86bb0e01472636b8111239150c60059424a79b4f3463f82fb1935506e5b984f316e14f8628084fb198949c65bb8ccf09ea331a866c03724e13eb671290cd1f56102c7d650cd8832109486653d380da062c04d4dd385ba374c1d053d1805a3eaa9e6c2ff061231da9e2c4fd16d94dce0d084cca68704e40db817aa617068404c52dda31a042295cc5530131236e92e88db11054a8e91d805aa51315343ba527183365144084525581be12b2914c22905e9480636b8704997f120c65f51ad8ff22452141c2830ce932066408365069a3232640cc8106b232728d3c06f012d341665d8c8506a6324207ccd0501f1468e06e82b0a2ff0d1c9ce8165013545ce0fd81a287530ea41e7516980ee094a2b6c5b10ad9450e0f993d2923313ec48c51418c521162678c5b519e13c460f98f10827b13dc09e5033809e4b727f3c7bb27993f860f6930a9fbf07fc9444ce78582339a5cec39917393e1e2da83c89e47174c7914f0581c23c124bcc1eb12f10ef629b83bc9d3f16fc74f4449872a11227c2c39128613c5e0918f169f030d9c95143df82360f7a7bec35f27a13dde0f492b89ee708148f648838f96220a7b7c56322e53d9e1a9836b131d3d9610c82171ec30dfc7adc38702ba0d22232c5b108c935d66bd84831ae93d6601c92929e9f16dc607451f8a3e11627a5c1fb20653d1637693729e87174c2ea87b49e8316f48cf4b398a922ce2799c6d705b52ce62508f28963b2ce458e4f2982be14b2712ce25084210548a04e259fca10247f04b3b839e071c0d24b3996762ce423f848b1c492ce659d8b3908fa2d22791c6210b7216a259dc489090e11ec59d4f1f809a078278ecf1d166211fc6fb4f1d891211ec5954f199e3212242438b329e332cc42458e109e2f08bc17a4f159b4e11fc6c84f13a0ae0af48504f11873a47cc4914f0983f602b40f04f079e123c4478384131fc53c467888f0988423c22788cf071fbd3c26216841522853c1e20f84091fcd3c160ea81d31d874bec1594eb58ace02c40f04ea383de04e24bcc5370aed25de4bb89790b512a660f481f303de2a6274ac6f1288238042808bc681a713cc0694e9194f2) (q (ReplayFast.packedGroup 6 0x1341ff5629862a459ab13c1f322e15896b118c6b191e0d946565623ac4633ec1b48d12ac470d841b78d96935f040c0d349ad935a26bc0134ed78b1a3b5ab10c25b218d587e37787b4ac3b0ff4b0dc403009a20e20c1c1e706e602140c153b786ca1efc48693b688a718b422956198c461922b0bc5530ef9560e3d187970d1d4ea68d491b1234921be2a6891e865b08d417b41b98d9620c20d9c6050bf247aa0d7c34f04821f2432d81af04e206cc0dc93a8835f212c424886f10ee0cb40d792a0811b023477b5527840a4f1a6dec7c70f7a36f2607c02d181d40ce06e9032850718ac1414d678c6a359aa86c6e52a4d53fe3e09582a9870c14a6154e98dca53fa2bec2050af93d3e0178f4ea9571ccca86541b8e5e53a2383c6e50e0d4f8637694aaa7330de49cc518587864612996c55b265949c693893e12835584eb098e16ac2b1f0c2bb56139c2214045e6446788ce3832748d6131d22260ab09d61312fa13ec53a56138a0213cc4bb5611ac0e4322b07d00504ba4222b04ccaf196a120465b5607ac12581ab06c62908a5582e5f88c90ac13097c12d8ffcac0f57c480155ff8cfa431a8aad5ff22aa11ec6fc5605890228e22e9c5d30ce9580e0f795ecac030fac7a255ffa2aa3842afec7a30f5213bcafdc1cf0a592fd65fa8c2e9f973f2c7e2c41d08563f12af7d5ef21c557ceaf990b6abf3082490155f78dae1bfaaf6d5ed296d57d65d384f51b350a0e2ee8282abe7421412e9000881b32a42068ca6abe3097412f9086a247448c7c755efa11e0974804512384ba3e8a7e5cfcb085a448aaf6c9072b9957ae10080caaadb55b4a8a5109976e2efa09ec1ef02793c968848dc880d301a479255e984b23e8aaf3c5c12a2957962db90eeabc71ddc25d877aabc316d42d890ecabbf28acae1ca55090e296a7e0c66b23ca56127dfd5c31b95364e6c98fbf083e3f026c9c42d1b252e561818b94abbb415c09790b0813b11ac04e55bba2ea05323fcc915005e1fe26b3c5b5029d0d461a88c25191e0d6c6b35573ab7655ca60dc30d17952fd6621847d18750d465fa836706a2320a5facbf5069e306a69bc3051a6d560665c850116dd55ceac09572ab531f14ad483a4abb71e6c94f55d986b635a2aebc011003e026aad9c1f703de25f21ddc3bb2b660c345cc441782aa14dc20b4a3d808e28f2a5bc7c90749356e36a8d5aa21312046e04db589da2f6a6d4c2150479364e21091089b1736d46c984870902362a6c9cd9308f636a26dacdb5296e3642aeac5c10879574e6cf8da1090e3622ae8c5010a063642ae7c9030cfd57363e4867eab9704c483355c996ee13fc65555c78f9219fc48392a0aa57495ca959242ab8b071c0eb80caab8714045da44d98daa13629e2d3c30a024f12ae0c5ed0cfd56fe1e183c1087156f61e183c1086956eeac081ef03d22d82adcc0e5099156de39281550a72146aadad38d0aa956ce1dd8d5ea7674ecc70b54af8bb652baad8cf33036e0caaad7c5470ee956b6576847b15d156ae2418d8aab530c9c3815437864e50daad3c5031fc1569628195a495cf2c641b88ae6ab4b015c09d4d6d86ca35b22b7c4fb0add568e2a68778aaa70d5c1ac8c2ca5930dc4964418581de0612aa2d5451b49527e0aa9316a513153494492c51f394e564e695529adb0d646b64b178a8a1dd254eca9d272a2c5c1858aa0a72b0c1c1848aae953b347c573830d15392b96572949f162d2b969ca830906062b929cad3951a3d568678e8b1aa94f529c8cb54658dae0c0ca32542f891a368257ad5a1285e0c341828af4ab432c5c557830116012ac6ad0836506d62ac2ad0cac306c62bca9a1c1e501de4d0aacfc6d515f53c5678a8b12aa271ea4a898e6c901f04ac40740db81b6130aaced1b128e61312acdc3ef00a956660e382f4854b1a5415252c58f461e6c96254ef8f461ea4a775597853e3df25dbd597176e2ef2acbc48708fa2f4a99cc53b267156563e483a0ab270a7c6a655918a02140c51a558f8b3a168c33a558d8f8a0e82ac5c5371b3956262ed8404ab0f1a941585585816211caac1c7c30f8a36d2a32c7c528c9533e056805499cb1b54672541597360c0c5d75147a99e50527f4ce190a76310a7f2cfe9085a104c7f24fe99fd210548a3558183ee07ac0f88b58aaff344c68785351a1955f63158256a9eb03bca7a557b9e8a2f6aa7ac7c729e9526ea4d8d00aaf3176c1fe556d8b1a55b2abbc019002a002c117917700a955d63d1879b0d8e1ddaa78c85f10f13fdea788bca97b73fdc5ed4783aa121e0a611c34d06c60d946115573975a0794614456f822615ba51ec5b11f051abe35286ae946f28f451b957309e628ca51eca3d151955ce27e8a36aae30c246a2418586c654dc98a8184947b29ec2788a3c946f29dc27b8a36aaab0364aaa556f9b42367c2408d98aadb163c33a4d5b8dae356aaaad55527ad55ae29c8e08aad31b3c4b655678b6a3e0aab2c1e906c654dc98a817aa62f07a41b193172a6d55562d282b08f5f1ec43d187af0f365552ab1c62908ad5586036806b03c1557e01c8092aabb0134200555b8c56094aaacc29f26cd555e03b81e0aaab17841195553a2ea4712aa8c1870135553e15982f6aa9b0f1c1e084c29c7b002c71e46af8d5e1322964c7250a720554964554b8a6a34629aac6bb0f864d52aa4c62b04a1) (ReplayFast.packedGroup 6 0x388c6e2855f0ab6122c6fa80b1165d388e2ad8e0a9c3f1564661c55b1c1129e623884730f52299e0eb84ee91df11c423987a32695238e294852b0f464d62466c16925a92306a7784708e671ccc39b85a887d3199c41c41bf8f2206d40df878707d1229e0588476914715742ac8e008a0b1ea423584ee891f570c51a42a38baa1b942d4421f85465a4410f867d1e02157c2ac85051ed2126445588a3091d14f601c80710129141678086f70a0a087a151c21f1e020a8c37b84290a0b19f42d79467118623bc2fb42a39e02087c2828f4705463a4c4608f01043e14147a380390cfa16ac2af85590a7a2334451848f080e0f62151ce711e02087c2828f470546229c468853d118312bc7ba45058b5e107c72c42a38abe156421688e2843f5a442828efb043e3c0415185331da50f8e05c802685470f042d58f011dd21bdca3388bd115212641f184c71d1e0a8c01d91cb14f23b8c53383ef07d60fb446085a90e66478c29480d700f2009a533ce1f23ce14a429587a1039e13aa1f1cf011dd2519c45e889107c61bdc1e085e70b5612dc5338cc31d15299e1e08039233e10ec5338a790952129c2508e1f07de39b4b3f80269c3f157c2ae85591c3e58d470e4a798abe156ca1396970af21e6c3eb93e71c45299e2af855b11820fac2508a66918315742ac8a752c6a29e2151c89111520f8c24c8f50843f5a442828efb0b563c042af8559043e12f425b8e532cf63b8c15184991cd63da40619467092222944604ee38c4618942944e539eea3db4a3396830931087eb4885051df6087c7808e531da73b4ca338ee89da722f445484991dc612bc7774e53878216ac2998cc38abe156c2ae8559098e330c7298a471c0237cc6ff857907da129c9ae8ea78c4a16a2729c55f0ab60fac2508df49987156c2ae968a843f179c2d5855b0aba10ec1ec91cb0052330c10f8e530a665a2c263421f843e126c7744e538ab615742ac8dc31b8e371425085431ed9330e2ae8e531d4e030c66148e381861242282d6911da6238c78085af0a093a3634187b49d07151c22c48e38bce16ac780855f0aba1564b3e8e832cae124424780bf0cee192ca8a86190c4a3a3404c88e3010a3ef461d933b18793a362ad85590aa2506c70448e38b5e157c2ad8e8d088a226447156578b5e595a741cf010b5e157c2ac864d0cee3a0ab4bc55f0ab615742ac8e2d07d63882b4ad3250c993bd614c8098800f001c04345ab8b563bd42de96912d273dec2158e7aad2310a42168e70ad1f1f5434756798faa593277acef52cf216aab46c7d72c9959e62e085bd1df619f41e9855f0ab259e2b45cdc309423712aaec46d2ab93bd62d585bd1de95a2625e8eb6acfb157c2ae8cb1193e4c7465745ab8b563b4aa33c55d0ab2519ab3bc0372ced507e0388037012d3b7603880968a0b141476e4e59acae157c2ac867d091d16ae7808e631cb216ac77485058aba156437b83c9117e141276ec55f0ab20f2444388a3091e19f47bf4e83acae123a72ccf011cc65a3cb468e59110e228c44288990b1e16ac2af8559005e5a2cb44967d0922030c7418ee3283e3b72b47c5ab122a3962b46c88b11a25a2429e8eeea5074a0c1e75689ad123bd2b45c3cf25061262b44c5b91df5595eb2b83c8ad0f107c20e8f7aad0b3d342148f4689331a4c2ad855d093114f62ad85590a79398eb428f470856398ab42c421083a39c229ec7430a79126e2ae85590262141c24d9683915222f2b40c8c3112959fe0358071107159f62af855b0c3611121f1c55f0aba0f8a24dc55b0aba034424d567b8abe156c2ae85591c1237d46ff91cb0af60fac0e384e8acf337246e08dc7119f1f6c8df42a38abe156c2ac88ab115a228c467848f054614f2b3bc19b252559d637e842f0bed476e33391db108d5686ad08dc709063702b39d5491cce20e2b38c545123d59be36186c91cd959b61cb86e30f694676281919ca963140ca58545d80f65172b31c0532cc54f9e9f3857aacd708142bd46058c0a17e42d456698dc21c5ab33c79b08ed5996008801f012d454e8a98232acc7178c20056618d7632aab2fc6e909d94e1619b9384acbb414c160909cacb74bec15746ab8d561a9c3da56598b820f62b2bc8a511115956350869f0f694a2e0f38373010a0602942c731069148260f98f5d86d245c275dc0ff020e498234cc0a9250914463e581f7074a21ec48986d50e0a044c75d85ed061a1b543e581f70ab20e2c240867b10b60e9443d8877103622dc4728ea3297a482434c851101a2011c7ae4ebb861a4a2a476c87b116e52f42418ebb230623b2b29c6df0dba16a27f0c1f306024cd47f056518daa13ec38252bd86324af2b27c54d0af159363708714ac971b84b24c3eb2372075c23b564790f64772945d3c925164772a5ec11309f652f2b21c3eb087558b614d80bb0ce658b48c4538783da4e1a2ffc5ff2c8524163e18309120a034ab22c44d08f1590e30491eaac831f343ba563f87d64ec2b1ec30d23b958ee7f782c11ffd427e84f90829e573cac68f517383f645cc3b981a4ac73007c22c56378d8620c2030c1a500bf01fc15b400180c2000402f56358fae15e2b19c5df0f6958c67a1861699b7196432d8cda835f1ca40d741018fae15fa07dc10101f60e6493081e102b64b82b17c215050d58b69198286819f133406784c4ac57))) (q (ReplayFast.packedGroup 6 0x155c10f846b1cb114167348e53037e156428285c30b7613bc98e8dc68a0b39a428288c108de394c0df85570ab2238c25084bb1cb20fac73d48c1878e0f141e188c091c739b42538ee30e6616a4225883903ba29d43da450588de39a472981bf0ab6156425884bb1cb20fac7318dde89df06fc2e184ee88df394c2ac855b1c1239a423784a111c513be2dd845088df39a4729850503a211bc9b784ee8a0b112c7348e53037e156447785050f461a8423b83eb14aa0f140df85590b52170c75345059cd214141f58477094257f2282c557037e39a428288ef08960f1475b85a90b863a3a75bc0110b2a0f6474745058d4614b40e781d30a0a5952747ce691ca606fc2ab8559094214b40e781d30a0a595423b83eb1d1e3a9e2dd84511b8d3a3e734847707d623bc22583c51ca615642d48e7b9cc628d2738c7330b52112c2974e699146394e2bc8e530a863b4a729c579232e071c0e48e53254a150c7474e53a32e08147298579037e156c3c384b10976150c8d2849908a22f247068d4b0bce388a729c579037e156c25884bb0a86396494f83eb1cc62c82714c1690e760d12713c31f04060eda70ec92b110245c20c2c307030937462df85bb0d1d360e1d28c49864e1bfa53ac7a109be3a2a277c0b103ba075c2ab87b509de0f0c1fb83eb037e156452a87330b7e16ec3478a699e32371a277c4ef0a4e11c2477c66f07ee11da228d6872d090f8e1e285bf1d4d087eb2a86a30d3e076427541bf837e087c1f18451043e06fc343c7990a864e342d5c1c70af514963cd87992c91129e2cc859d07ee3b8a24dc5430af511462af855d1be6114410f81bf0b5615742a1954d0af215ec9ae87db038a0724104844b23c611dc5238b2d1c0616a424583ed1b85114610f81bf0f360f8e2a18578843f087c343843508a21a1c2ae855907d6380210fc4510d0e06fc2d5855d0ab20f0410f83e307d60fbc53a84a9094e0f540138e6d089a02d441c43e3878215742ac84a114ea12a425383d5095e39b44778477089a0f8a10fc55d0ab2114434385ab043e06fc24d84311cb2380224dc3c1080e15742ac8f7b087639ec7b8849b07d60fbc1f68eb714ea1ccc25e803b11c614b4226816288a31a1c0df821f0b56157c2ae85591c3a29a453584510a4a101c25083d51ba20fc421887331ef639ec7b8852909365a22292c4510abe15645358a690aba38743438407037e087c2d584a107aa37441f983f108621ccc7bd8e7b1ee2126c75b84bd0a5a01e40b1c163004d114634381bf0b563c0421e84350bae15642af8a6914d61ccc2ae8e1d036a4d2425084c309922ce46aa85330a8e03a46248e2908a223346c18f7d053e348a228c55f0ab2151c7148a6914d61ccc2ae8e1d1672312407485332692355425081b52326149422884570b3e389c0078d2305620d24acb8d829c4f157c2ac8a6b14d2157470e865109d61b8469186bb1c4d11462ac855f14d229ac399855d1c3a2ce4006801d08a216a438381089ba31284a7493bd09d21e8437481cf0ca216a422885308d0f157c2ac86871ba2394c7388411085639a2738cf57082a39c2729c5590abe1a1c6e88e53043e175cb494e538ab2157c3438dd10b56394c2004687837e1a1c25088a29dc739b423884770896075cb2f85a888133b8c7a384091ead3b8e208841d1e7d394e00583d91cc51a1e2ae85590d0e3802726c1cf03ae39342984687837e396434387a90f4611ac9f284ea8d0f39641fb83c3037e16ac72981d710721a1c291873300220f642614687843e1a1c7bd8e7b08561c4a343ce591ca613940df81d71072112c1fb83c3234a1a1a389c5591b8d1a1e08e855703b21ed477185ab0aae1564343920f0faa1c4c3ec86472ba635345e5912906023cba343c21f0b563c040da85590c2e1f3c3ee86871c2a367c7fb8d4d1efe1d14a328e129dc7156452a4e539cb20fdc1e181bf0b56156427587a10dca3a2c41c844b0b5200441ec8a351ca639642d584eb037e112c1e1855914aa0a8a745c1d108da14c20dfc559037e330a72cc4e909ce075c3d484769c43156c2ac8e391bbe157c710855d1c5a1ea4333922b2a2e2f842818f7a9c470c148ce41bf837e3b4a24cd3c70dc254ba0dfc55f0ab606fc6fa43a1a5ca0e820dfc1bf1c4613ac0e391970fb61e6c9e381d72a12139c735821f0b563c042ad83eb07ee20e472c86171ee212643f6888b28323e2474585a3089e19440148ee3233e57e2771c21f1dc60f347a64e8ba3ca57e20dfc7990f52465c0e481bf10723a2a0dfce230f32465c0e384e9078608148e7929f0dd21b8437287a9240e087c2d5855b2496325c3128e8b07d639647478e0d037e2f2264bd6390b5106fe281868f047602640df8e71025e3c9a0dfc55b0a0606fcaf78c96837f0c3428181be9c47388c769c55b0aba37fa735c7d12c9d388e2af8e231c3e3b4c1f58e6a9da73b4c2bd8ee9895e10d2769c55f0ab6071c0e484ed0f523b4a749c3ed0cde11da711ce1f1c46156c749879b0fae1f6c72c82090af612bc6e28ee38b56157c2ad8e530c2e175c769c4771be9394e10f8e529d27387c71183c70b56156c2ab855d253e465c72c81cb1d16199c355883908ee37fc52684df07ee47843da4e8f8ab63712745c55f1cd7156c6fa4e599b8a2cbc2458e0a9ca73dec20e8f4c9c4707248cb87db0ab6) (q (ReplayFast.packedGroup 6 0x46c4070919aa83f183cb3c541983f24ed2a07c5bf0c95500ea01905f057e4132a01c2bd059242a2a00c7670eb61ed29f2d3e50a0613f45c353e59a1e14045c053c98eba3d7a9b7cc89059a31f29aec47b1a5d4d2eb2e90d4a68f188431187b4a68b5584a7c533b8c4a147c2df83e3266b1b1c327531d8f2e1ac2986c7570eb6133297fc7cd0e39236e29b88daa5cb067499e4cbf95b232fc66652d5ab0232d273cc58f1cf12ebe07291a497372e6c5d7830105fa340295ec7a90f361c72227c0b5089d49aeaf090d30b5a4342911c6c30d9216a28f0d0e10df243926c1c7d91b052ebe5c482fb175d467628088da9dc31f4c7704b9b99de2e6c1838d3a9f1318bc1a24f7f8bbe1b842024f7d80660f3a7bdc19b2a3d3dd63cc82f69ee3367c2798d9a9edb52345a44f69816202ac22b4f678b62172c1d4444f889e20e27abc48317a93d4633395889e9b01fc0654f47823a3cfe37084ea9e5f1bb4a6f4f2d87d6229a793c73906913c0602294209df7178c11a91a904653bbe91d85f28a4718b429184588c6301ec31882529dc716642c886169da71b8c95e4eb78cce0fe423b4e278fb2389a758c24f016a59ca753c3012619308e91186d0983312ec0d34c039806308caa98c189d1f0a64a2c4e8b853e443273dc56525fd39a697d82b48c8f1644323451f899a147c2644e63824e1bb411482f69ca71a4c068926a9c9b1394202447580e2576c23a4e3b83f6069a71cd14717d5029e5e580a7178938de0e581d9028d38be3df81550a722232716c731242d38861f595849c3f16c42138f82859b0d641664de182be506c2a581a7283e06a26d9c6b30ef136c612780732aad360e1898d818dc61c72696ca17142a009a4b9c97312e2009a661ccc32a622f3a661c309061a2e0a642c13b03de4cd25f0c62508b12a3e5d38d3505fa33f253cc6010c1616a253ac5a30b2a193a044d345011129a62ce85950c2d299e12f900093e327c465d8353190927c61b4834f1b0125f62d895e4922f163420148ef992253ac65c48ed8b2e163c30b48e3842e58ba460c30906ca1aec16748a38c221f5418b871c90bb583c86947e3872a0e4ca07479398f632441818cb88f2307bc0f98aaa81a71404244887b122622dc40d830d091a1f0ca5e81132ca2034c9e485af008e23b2108c21100ca1f8a3c6d47b01ed1e1e2b28567086206d23b1c48519791c4e9a389148e0f1344a00468780de16ae01b94028a0b16e4344864889df1704a0c42cd85fe0a7c39386bb09de217416644ef90c621b4ad844a78e9a1e2c33f448f86ee490a228c6cd0d8a16a20dfc3990ce21ed20dac5d707f9059e0da855f0ab637d42ae855f036a06fc0b384a11be5059e24d81c50a8614b43cb857882c7059c0b14409823a087e0fc8146837f157c2ac8df7036b06d427785ab043e1a1c2928712836b087c3cc86872a1214942d584090e0e1e6c2ac84a7036a123c2d4844b107202c453441b58ec6087c3cc86872a12102425385250b561c1c3cd8797037e06d42ac87d50fba128459c9349271a141491581cf0896492c29685a9097608645458a2112fa564451a89f108a20d247b385e728c91d8e10f87990d0e542420484a70b561c1c3cd87970ab21d8c3e78a8f094216a422585048ec7087c3cc86872a12102425385250b561c1c3cd81bf0ab2123c2d4844b26ba20e43b180b11e3237aa343c55d0ab238042d5c409043e1f7c3e887db0aba16ac3438e031b36381c2a181bf0d661e340da87870aba59ac99e8bc7187a0c341b588ef28965632343c5ab043e1f5c2ae8e048b571024343821e8813087c3cc81bf0ab6228c20487911da61e4c2d58e628f271f7c17c879911c614945dd830d1b1d1e462ac855b043e228c204855d1c5a0be43cc81bf0f222f8491584b902951e462ac855b061634b2204c21f0ab615742ac84091c5a1e442928dde8f231024451821f0ab615643c987911c761f4c3e78db111de38da3c8c79311461e4448d88810812156c0da8559122e23046d84917843e156c2ac87dd1c6e18ec664479391461e4448b89030812087c3c9855b036a1e1c2ac8a672b8238da533c7cf0fba38ec5338db08f2306fc35987910f0e1c0421486fe94cf246c44088c1a7e634b2204ced3043e1f6c2ad88c1081214946f04409843e1f6c45186f10f3206fc20384ef0b56102422883f70c2d16ae25a84bb0b5613aa460c21f0ab614944608dc491df06fc3598791036a1e1c33e8d829183087c3ef88a3037e1acc3c8855b036a1e1c2f686ff123622041d28d9c9147087c70f87df11460be446087990ab61f5c6d988e32a622f8a471c11d040a59ac0a484b32455228e10f88a31183156c2ae85591c5a1f5c71748a39146087c3cf879b0f2e06fc2ad85570ab238e4b2591a10e1e377c79684291e4d228e10f855b0fae3832383c7071da6087c45187db0fae1c1c0df86a30f361e6423783eb09d6071c2bd85990b22185c0df855b097611446e248a38ab2330c383c1bf0d46087c3cb87070a5a07140e7857b0aba1564a868e008e0f087c0df85590a8612fc2a486c511461c1c2928c411796346c7fb80ef1d6114162388e8b107111be5338476843f06fc7298e6908de1414351869f118229e41f5821f1c9a13aa10fc1bf0d4616442ad85570ab2377c25d86c5043e11442f38e20918306fc28286a31cd2) (ReplayFast.packedGroup 6 0x135c1db9597130e27944d18109038a27ec077834105fa0d648334a6d840649024c7ca6d1d4626a41b6898e9d470d541ab898894db26944e9835b13150d661ac89a513a60d744f2435994da0d641b789a894db27141aa8a1094cb1b2c38d49c7a0ba0ae4853494d842a2992334c9c70cd20a2c4a68a6d09060a344a84a6d91c60a3453646698cd2271c1468a890516253273bd28506f933563df9208929b19a44e388e319aa253c240894c920f57344838e309c4b12b4263435386a626a2711ce23133e2a547178a809c471f2471189a3150e05544464e238c76262471789b89bbf07cca5b4d859356289c1ae89fc8cd3271c1458949138e085410b8cd514b619a414381c90b0133564e388e31523121452048e3817619cc4714a8d8e52055c542c1ed0f82472253ec2990c9529ee2ca85a30c9529de30791be94e714e4aed4a6b8a725702532c3210c2a08f2531c7bb0c761d324e6c16913991d5610485330af519b633682868ea71d543c0875294c314049aa4a5d854e0d2252cc013048602449874a518f864802524c6732ac529161bd9216946f4ecc7094a3380261b2c3d085ff106128b61a28341143718bc72a402582ba0f041a386ad0049283e00987d50c1e496a504c5032a05281600980b1240a10f48a68071007245d2147c4f5051d27e62c2863c93e737ac61a85391bbd278601a89e093db123456749e1a43a0f3a4edc1c903a24de2486c7bf121a0e7a4e7c1eb03d2079c58949cd8432085c39d8348937b07a40f38940936f14ec3a849858a4a46fa4bfc5b7079d25ee3ea942a92f31f54308871692ef448c7dc49758f461de24b7c38b02aa33524b4c6e305e9259605092cb251525861ba84d692bb094c1a3494384061f4c1bb83b692430ddc14d48658dae0c0c380485f8f421de22d2c7c10bda388a2d0c1ef296d166e3de836924ba48649c045938c6a4ba220bc0ef082d157e18d952e878f1f4494743c58f8625e21e1d27b2c290f061ba9590851f044c7514101874e5842012c79705620c3c26b401b846608f2009ce25004a0f0400983c700360404a7584c501d2042400d81011436553408094eb14360f0c1e38d850036169401283c10562130c9cc86b3051e0be4a978b7c851f164c1e183c7020213a40e3801b2a121e642bf94eb0f520f140eb847912ea1e84294810b0da6286c6c2855f130a27e45428d1f141e07c40ab829f05b621a44328f8510be273c73b834d051d157e2c983c3078e040427481c7003654243cc857f29d61ea41e281d708f225d42af87a10a52042c3698d850a021f0c4b2897b12c225a41c78729053e3ccc432886710be239c73b8661069a0a3c4ae459387860f1c08084e9038e006ca8487990afe042ca758a1b1b0a169401285930b420f042cd801312fe2a344f983050986131435980e922da2484548810913c24e64504829f1e66219442f8e7706aa26f2490c01b078e0f040808a1b098616942c9873f0da1040600d89212bca0404a6f8a588203248451b83c700360f0426185a50b26081408092f30da1248600d8921128629dc4b78551251a55324b7c01b29f1250e00d94f90036250c51685512a99250e00d928d14b124861e083c3146625bc490960f13d92486519896f00360f1c1e084c30d6616942c985a10b3625dc2808a7b29f21b2c9b68a7d13b629cc29a87bd0e4a4edc1478943139a07f4522834b06ea1d3c4db8a05124209049cf4a458fb20f041e195fc946716942c985a10b3613c427f897692df28cc27a896e945b25fc27d8a8c93db13cc27a898492eb29ac532897493930dac7174999816211e24b9c50b117e0f2a4a5c6150e350086190814a8037006c4a584cf2bf1006eade894b003628b427b952714c1006e4cc8025003600840098a2d09f225ca4ccc99929de29824ccc0250036008400984fb12e5252e5248a1b29d6252c4cc802500360084009962f12e5252e1e19509078a0f1c27481cf0f4214c40b696390aaa53ac012801b0042004c4b989ed03ca0f0ca8487a9078a0f1c27481d708f2073c3d08531071e071c3cc8a1b14c229445228a630ab605543dc87250b024a7c52e894b1392028c8e456398a9a53ac012801b0042004c4b98a1b2c5f29642808a60946f56f451b55fd876e1c442195423a846589a996c38b265a57f2b07c615086557f643f8f76abf32964af2c3c1078629242788435145926662a7899893db0f0c1e38d8513d957863718718abb707a40aa817eab831c943df874ea76f16942c985a10b3625dc5398a7d0e4a4edaadfc085111956c60ea87b4ab2f1b8c178559182ba0d02a46c76d0c9d38961e083c31c4a5232ac6c4c90ee21312ac0c19b0125228e37188a2a91b56f451649c98cb619644e4948d148946b68d6805caaaf1e843cb871894df1c5c50bc7a10eed250e00d8013004a008469641c186ba0702147c943051e285a532c50109ea29bc50d8a64aaa704441c792cb270555362d2859307820f1c36884c2aa5f07f41bd924092870a244a154f9804a0f0400983c702121312511d0eb21460aec8594a1b8dc254224a1c28d1286523450d8485144553be30a95bea9d70f0c1e394e9823a13a2a6fc205020115f63e8857ca91b19cc1e183c5017611e2a3dc1cf038e069aa33d0c50eff1dfc87454658cce11c29b6c15f26d9461e05d9186a74b4e948ea5421a8e2))))) (q (q (q (ReplayFast.packedGroup 6 0x4e12227c66b089d269600982690cd249824d1c9cb272926861c791c8933b1ef499c46af8b321aba4cdc53929d9264617f944e931f0bf4a60498b9f82229a2b7c30d0add06160f78184930f0864aaa495f880e54ea4adc3072a65255618295a692a302e4acd493f8602374a220c7110da109ae4d8826b042e19a4540844085af055c9c8426b8432085c135925713620b5c1a78a0085af285414a82d6927b29542408a4086a702c441c42d786a60b5c1a6834f13490b5e16b8a1486a7086410b826b24ae0b5c4a889fc85af0a5c10c821704d6495c50082d704d60d4c0fe952f1bc224fc1aa86690722169c2ca85a30b3a0c7418d830f127a26fc4dc89c312b6269c050865b0ab62a3249fc2d704d60d4c0fe8de12a5e19a41c8893f13c62774050865b0ab6055c394831d06360c3c68f895f150a27424a8c9d306c226a249dc023002215f4084492b944a25444f4488d9f3625aa16bc9b105ae19a412084418432085c135925714010d6649e89bb091a26fa1a9c66904d20a6a16bc219042e09ac92b898f042e421a169ca211282120c50c426b8cd20d4c16b824105a6085c53a9611220e09acb3242d785ae2802135c35304d618ec194c29914b50b5e169826b06a6086410b89cd06820d640ae82d7065227bc4c681e90a7238bcaf8871e865324ec10c821706861e5c1a0815d139a09ac2208533251e261c29d83288883086410b834102ba110403f893b05ae09ac3df815106861c844e682d3111a24ac14c8e2292571efc974875103ee07bc495899d12ae2204a93839f06062682220c44112770d4c16b826b0f7e086410b8341038a0d0c3cb872102ba2734169801f0022024c49d960710f2242c3a885330afe25544c3c99b0a6a26724aac751136e0ca629c8a7e85af086410b834102a205741ac89cd05a609ac1a983290cd20e4400f82150022287c4f489910ab614e44aa8941012626f4042896520260b5c80f49558882086410b834102ba575a220c2d306a616542d1821708825842169c26b06a60ca410c821706d20dcc6c29591132109ae1a983290432085c513826b069e0d9c5089591134509ae1a98669042e09ac5408a1084d7085c84382d305f20ca451386690432085c1a0815d134607a41ce887710fe2734543855b06b227ec0a883430e4226bc4aa839104d60c8454b87c50dae239432d8299152909ae1948a27134607a44f286690722008c10a8011130e042408880ef038609ac83042d386a619a41948a270432085c1698241142227341a0835902ba2a1c0a889fb1346156c0f489e505f6262c43f839c85a70ca45138219042a085c87990fb21fa0b4c4fd89511f362a5c1868986935f19a41a98329042e289c4d78a11069e2a061209086935f0ca451381f30cd2028405f83530722086400f8215042e00444e6834106b20574543815113f6024c4d1855b06ce0214809901f05a60b5c60f839c935714e49c1499f93ce2544506498b8cd20e4410c8215042e0bec88690f521fa0b5c13581c292771efcb138f7712750d4e4d28329135627141a9899f13122a047bb88791216086410a915b13161accacb8a6b134e26e44d789cd13512a067bb88791216169c10c85950b46167410b823b134a33944d489cd068626e43d087210f2e14e453592310d661c544e1499f865227141a989ab133e26a454089a519cb1efc10c82151d46269c7978951062a26d44e0895909f63392751c2191d170a7c84d4a81933e26a419489c506a626ac10c8215134a262c4d79597134d26be17d8e8a933f086410b959086a726ac10c821706a60dac1a0815d1311262e2d382190b2a54b24a8c219042a0c5cacb486bab6628840f8896a86a70d4c4d5484f82be1524955484d83f226ba3cac55d0daa23921e0c03328110d6610c8215042e0d0c1a087a129890ca614a8669043216542d18217229a2134194829713ea0d641e089e70c92269c31d835d0482441a1acc84d0652453414b898d0b2a007c2d182170022192404989a706e65842194c329052e0d643ca89e286b30ca414b85a70432165400f85a3042e00448ad86d10fb2389c26b83b7038a0d04324809306b2584485582fd12b11e5690d893f091a277a194c84d0cd20e4418d831d12a2196c3dd899f127e347c4af80a10dae07b44c58a8113a61c9c75181bb0f2a24c4427886b242a0ca4a614ea38cd2196c05081ed1502274c9b589a4950319a41c88219042e27341a183411e6627724c5c84d1502262c1b989a49503086410b8a80933f0c6c18e85950b4e1b4410c8023042e00444cf940302122a061e08358933f213418d831d0b2a169c36889510cee08642d18217133e0f0454082cd0d7619244d4863b227d2a063348219042e283414f90fb048227024cfc0230022042486586bb1342260c4c0c0ef20a125464cf8297130225424cfc29713c5260633480a10432085c14b8981152607b41668a0b139a0f041a08a81133e05442ad853906e2554a426d14d12aa27ec751831b109a0a5c54a4ea39d46169c10c85950da2456c4f2514d8432085418782f105de448e3cc81c7076d21364c381ed1d462a5c33480a12246284442689c4a2471f04334865b0722086410b89cd06860d045438f338e4205442ad91c8909b261c7518a970cd2090490a884d10ce530c14f89e49d4708640118215042e004418e87d91c4e) (q (ReplayFast.packedGroup 6 0x24aa169c9b103760cac16a82d30cce09ac2ca85a306b20de4b32864f14d608ec34743598cd20d641208a0086b306ec19583592cca085c7fe432b8fba0caa1acc1bb052e25240dd82d306b2199c347823b24450d6616a8a750c6a154450a8a5504d60de4334834b274221e442289b114020904131432b8f2e1f3c4ee42d584d606ec14b838706fa168c00f82d3139a085c10c928503a2199c52041bb83764872160d04f058242620ddc9e70b4e08642ca85a3042a167410b82f903760b44acb82f105de2a4c3d081cf0692267c4e19665065506ee4f3826b0b2a007c2d1801103760bf418389e9134e0b544cf837506ee024c32489fa85ab06ec17e89a713ea04ac4a0826b0cd2086410b82410656498486682bb058e418a0ddc9e70cd2086410b896706b2212c0dd89bf05aa27d2425c6690432085c4ac82d512c50d6633485a7043216542d1859d042e27dc4e182d5853e090484141bb85f225040dd85e70e3506ee3348269129a0a6c4b382f9129209ac00f801103760b541bd8093065609ac1bd83591276052a195c94904d60d2c334824113f6485431a918f10950b564a4848b147d06ee334865b0f760b5447f8849242a09044d3829f03750b563dd86690cb6008c00c801f0022122c33f863b135906ee393826b069619a4424886d12460cac16a81bb27e126264fb82fb1449259e4c682f912ce279c334894901422504135839104d20a6c4e089bf135226e41d7865b06ea0ddc2ad8989138a079c0aa87bb0e4a4d7c4da89ff8dc21c624b3c2f913ce2524334826904d60a6c1d7904712c228345058967129a122c4ff50478b2a007c2d180110126192c4fdc219042e27ec15d8fff2043420c12e90a693f7250493089fb1423097487849fb928208649349020931b0be44f38949128219a4134826b0b2a007c2d18011133e284414d925d13f60dd41bb898d012619248234a119292086415d82c7209a491c7ff89a7131b19a4134826b010a0a6c1ba898c93cf252413586690432085c90e82f906120bfc185888d075e49744f386bb05760b1c841904d0482491c9408a111ffe02144c649e7a43a0be417f830b0612223492e826b128219a42ca85a324c2090494089fb13ce0ddc324927b1f714a0610c8215042e0bc47cd82ef0f4254844b3527ba43a25044a48219018642a4934c9410572417c9239010a4c3085c84b525d843208544d38f9b12b14876334826904d6253c90e4ead8fd2089c1688eaca4b7044c360524784d6007c0089580a43b48741358219003e004484c82c1209e491cac09000a48f2524911c0c31f4d48764a090b8942309ac4b0837b14212a2e3928539121926ae0aa89aa94b73cbc19149eb83f24aac081924692a712ec21e494f874e0a6a462c539118925064a0866904d20a6c903894e92832504169826b0faa18448df876f14e9250635982d304d6169c10c80190b2a08542ce8217243e1b443ac8765243a25044a7ca5514b625224a0c6670d1e179c30982970476488c797894f12a625042448a1292a709ac1a587cb274221ec4898953147627ac18495f692a707dc244895315ca13f4ad4494f929e2a2c51a8a2103e60c24ad4842b1f4d488e2b3840308ee075c0ee82ef2c3d296e2468a5aa43b1dc42a892f3123e071473b4a918392465a520c45910710b4e5208a9114b6487414b82d2a43b007c01180190022481c6964a419522296c90e894925d6290290ec949042e08641cd826b070e0df494281c525e62906520848314a92a465488948a43312842744ead8be63ab402e49b9935227344dc520f852e0df2030c1d303960182904cce5028d3c7e0288f1e830714e40c15205843617842ec808ca137432c160909a8a9707f43e9837b02be3dbc2a59300a40302e401351f783f2073c0d191eb811e024467251c98a92057c426517789424e342a39524918b055494088c526ad45d62738f450dca0ac253ec0710072025c2e0862514f9453603695508bef1ea43cd87168beb150c2bf81c72719160e2fb85830be91a5e0168696a297176cb195145846e0a1a255c4ab0d4a039a89fc309286e4fca009c013244529e60098a7888a3004c2284c978026325a738c0131ce11cce00987328547004c15141638026058a75dc0131d7544360099310a20f004c98745ff802617fa0d9c013036543ee009965281f7004c07d50f3802659ba302c0130c09418600995baa03f004c94450138026544a7e0c0132aed39b60098e6c9e47004c7914f9d80264faa7b2c01327ad3cce00992e09e3b004c9c74efb8026452a75bc01322893a8e00992c09d23004c9b14e4d802649a2717c0131f39388e009920e9ba7004c8fb4dbd802647aa6c2c01322ed339600991748ca3004c32840278026009a2d4c0130b51307e9718752952f20fc68f4a95ac764042546c013234218bc2284a878b4e16542d1859d1d21223610c8215111a27a253bc7d514ed2a168cd8380945f28bcb028a3493f709ac4f389f506ee27ea540cffb04ba41ba4fdc63b13f529ae10b95f2879700cc1e54a5d8c1e289e370849e943f074cad84a198de24f124cec1eb13391abe2c886ae93fb0dac53549ef80a63bea4f2c72f2b5d278e78e95a08adf1f142b749dd9eca09aa4e9c16114b927462ef8e4c939702e475b483b823220ea3c8c1f70f2126f636e9636936f1f2c6de49af80de) (ReplayFast.packedGroup 6 0x155e3d281d52732518c1a444418b7e1ecc3d281db0f3a1eac17982f7043648140468e4d08810a7e2b08cb51af60d5414f8f1b0ede0a5c1bf4293836202942b089b714aa32d411187b30f4a076c3ce81d50f56279c62086c70ede39341b68f1b068a48146bd82f72b2506c62b18565107a159c3f8856101e326dc70480ed9dbe143c77240a986421c72052c5630a66159405289e7019a20f40548103098d03362b089b704463bac4d6897b02062f2a054c223136e15845e5897b0ac6159c3f88e090aca20f44d340a58ac226dc11180a5019a0be42b087ab061225e470940a58ac226dc2b18e090f4a1e74299877901da02945e5834b0aca38042ab87ab015206f40d881151a9a03c41bd83791b3e35ec1ce872910ee0c549a740f18ac226dc2b28e01015204546a687a50f3a14cc3bc80a51796088c322864314aa076c3d58297051a0c541ef8f1704620df4179915d0b5102a62b089b70ac638243d2879d0a661de4076834b044603c462082971b3e07a405440f18ac226dc2b18e090f4a1e74299877901da0d2c111837b1b3e02a40f98299166103b60aa815718820de46bd40cd852e367a054c38b0ac2159c6fb8557073a21fc7c281c30526337a052c7a50f3a14cc3bc834b0e7e15842b189b71c12295c52985671bee32d42b28e010446155c089897b105a31041bd83791b3e35ec1c581ef060e1ca40ab80a919be26a407880ed019a0a742a091d5119621c405281c2935315842b18e0902ae07bc1c585651c02044c2b38df70aae4d44149c0a305262cc2416c5650ac226dc70081130ac6382411180ef02aa20b44d494be92f704ac2b285611c021eac07184f912f6371a416c689048902a61c680a9105a4b7a4e1d58b184d26e66618da3174e0c2c67e49b78ad63baa4d3cf630a1e3daa4c6c299159d259e59b8535165d256612e8efc90330a644f14311852e309a111c56312b2088c0b6896713ce20644dc898d0ac238443d580e9196a0db432c89a71416384c3e085651c021b540b689b7062221ce14a8098862315842b18e0903b6155c3d58e871c8e0ddc6bd8729125a24c46a6887306224d348ea49b78ac201fc0428f551661269e2b085631c1205547088cb503be07346cf8f8103d221fc413817b00fe02140658b309033088c0b689e712b203a42998561134e32d4708881913f6367a40cc561134e2f2c111816d12ce384432c8cb513ce25640748533137226a440c87c11c260c7476548198ac22f2c4d4836d0ac638242b28e010f4a1eac40c80e327b6234c18983771a9a35ec36d892c903315942b08e010226158c70481551032021414a8b309353076c3ce85610f560be418582fd1c26353436582f5046e1c5a4d3c22302da270a111c95901d215842b189e9044629049168103148a269c4db8a3f13ea4ad408984f50ac6159c4d481f10a6a0dbc3608d9c948b193407485610ace32d46fb8d9f225238545e5865906d207bc79e95c70336179c1228e96948327a477589590a66088c2b580e90ac232d47088d9f020627ee68d8561179607bc2b28e0102261f242b38df70cb21e943ce87ab06c21b0407186cb03721dd42f386352b8d088e2b08a41044619344fd422392b203a429987a50f3a15842b38a4506f654bc3bc91550476088a520c95901d214cc3d2879d0aca158c2b38a4114d61f1c2408df31bea2f1429a81f11bfa0deca97877911a60be435989191bf529ae520895901d214cc3d2879d0ac215942b18567245a380c5e6837b2a5e07c43bc88d305f21acc51b8571123129060818958947f505c5e449e98ac2158c4b3898d1881256629981cd03aa158c4ac81a512ce26344f44a0b863e4f6a4f4ce9b0a6607540e68959034a158462089b901de51bc5e549e78ac2158c4e2c9c51c2a382429c8c40938b27dc6238535187d270e2b189e692b325642998561138a27a44e189fba2523bf24e1c5610ac614cc4ac89c513d248b42b1856713f614d44e149fb8ace26a24fbc5370a76383a4fac5610ac60b5616a8d2093d31e943ce877507ba1b2c00e8023289a516477585610aca075475180e2938b158c2b391fb138a3b7a4f3c98d12cd271677285610ac6159c2878e0b1c12270e2408df4937f47a465a49b98ac2158ca4249a9890237f24d3ccb30a6a32ea4acc5630aca25644d489ad107a269a4d6c0cd1d3526a62b08567133f267c68d40cd819a3c0a4d3c53312b2131a4cfcd1d090234524c6c481188614dc70549898b3e164432549598c9a158c2998565039a07542df876f0c96069c2cb859f289a38f4256920d0a6607340ea81a70ac6159c8fd895913123aa479a8f5302ee50fa4c4c533039a07540d3845f12cf15842b185671bea37dc29b8c3a92b3075429981cd034e15842b38eab1e6e05dc4a6cc411876120462149498b82192a4a0c045008e312a49dc00b28a9161e0238586925716bc78145938b261a3a47fc0a325f1136e36d84da917b1a2c746458789a204c40688507117a22444548586919b02d405c8f1c911b03647bd484ba2ea048427443c98b761c4475943598dee108c1e4888b110e23f43f4889c82d305a439d87eb068a18c4195c1ad11990b56aa58d1a85a709c43c592de8377275c0dd89410432085416982f9052e0b541958359111a0c244c18f9b13ed0d6616882ff13110cae17c86110e350b5618582fd060e))) (q (ReplayFast.packedGroup 6 0xa7c04680a51de2076c2b08565039a347c41f8147097e3c0a14fc1b1048a02340528ef103b615842b281cd1a3e20fc0a384bd036209140468d1f0dee3bdc2b28561107e076c0e68147020a029477884b301d20a7c2838ed4853f02947788ee509663a6a122c61504890a4e0988e52848b10ac3ce87ab0e2a110c09880a51de212c477b808d09763b5477284430b6249da11ccd8d09ea2e920efc4f31a3d06c62158d07011b1a740ef8eeb052602340d8803f1e063b6472d8e9b005a04c411c8ef71e1624ac21786f7247d08e63c384c8836302341498eeb03be15942b38f031db23a6c90689a907fe171c77b840712561bdc7778440811b0a4c12281b1011a029477880e9033e15b47628ed9111a08e2149ceeb0d3a077c0528ef11e060a4c77284d107923b5414f88950fda127406884bd1d350a7e7758e5b08321a74772829f05790f267758e5b08321a7477281df1e060af47a7888511220a7e3d28707105a3af2122ceeb0d3a077c0528ef103b607340958147097a09142078f031dca3b5472d85b7005e0f3c442888f1116224440088c30f4a1412122c1db039a051c0528ef1097a04ac77581df1e063b5472d8c4b005e3d3c2128045081508e674289a90489077e0d882bd014a3bc43b884430472077c14f83c91dee3bac76a80350b620f3c44788010883396c4a08696853f02347624239814a3bc425d8407014a3bc425f82bd03b615842b281cd0472110477b8711053d11062118440847306c40528ef10ee20af40468f211e920f2477b84271ce5077e05284bb1de106c672d8eeb03be3bdc21781b11282029477884bf09763a6c34b8801111e119476a41b19e0606c476741df84760af20d8c6bd0d2602341648ec50a123b542db81b11dee3bac21186f71cb617bc7a78efd11161d14a3641b18a123b5415e8eeb03be221444881b10471077e7a78e5a83633bac35e85090362002c4d48ed91f5a1e920d8ce5b0d7a142476a82c91d360234762869d057a06c40528ef11dd63d3c44788010a0e1afc2a9819d03be08e611c8ebc83bf3a1472d8425005e02940ef8561039a158c06580c323fe2cc493e8b368a0f396c7a7888b1186223c40088851122109401781db0256471428280450f4a158c02c8ed91d0a02fca1289a88a0b312c282804707ca3ae428345098592142474d46bd9dca1a760528ef1092a12c425987288aaf007412a42bd83623b2a046c08d057e0af47818443814a110c778408d83620234765440b9ef2223a046c40b01d20a740528ef104763bdc4d6808d1dd6396c022842f0d2e2004447846509763b5228cc88b0795116e5558aa909e62aba205cecf1d36029477884bf08b63c0c0cf84b31dca3bac2058e850a3212f476a85b7006615b44d485571db115b600593608a333a140528ef109663b940958e5b0056142476a84251e9e221444788a9100214646258563808a030c02c4509814a12f4778440b814a3bc4205812b1816396c0528ef109663b940cf8425005e3d3c442888f1152200428c8c4b1db201144d48059002a02fc967440b814a3bc40cf85091dfa12cc772951f097a005c76a89a91db2102c28c87ed11163e1a2abc40b2506146222dc1b108b63b2a284c0a51de215842b188c688b7029477884bf1dee24ac78584b304263b9478183bf0d3a3bac37b85570e7e1dcc35e8efd1212116c46f45059dca134462541b1836225640528ef11e06141462584b31dca0be40ed879d0aca07343d58eeb0e32134437d814d1cb604dc5ee4443897e3a6a0d8c4431d3614140468443014a3bc417c89b70ee207340ed81490b7612c42b282b91dd63b946258e5b1d8a06c426884191d6618545dc450585f21eac0ed821b05ea14144db80a51de225643b884b11dd63b9474d813305723b1435282b1002e12ec76a856d0b7626a47598ed90de214222b6c5051d3625640528ef109763b5401a8eeb1dee3c2c37e856c92b33c0c1638e9a8a0b0be43d584430f3a3bac38c82f90f56076c10d82f513ce27a49598443134e3b1478182c51d9e4dd41978ec101b20ac42cf8b8f111a0ddc742850512b1142620587a52d0214224f4c2f903b615842b281cd029a49c24f3c443134e03a412280a51de20be40ed81cd1d0a3b1401b819d029a1afa221c0a50885205640a889e936f3b2c74d82c31d9d26a62b2856712f5269e15d8f0292f7175c20248cb85fa34e2207c8cb1ce6103c7a448cb8832102c73248719bd607545e1482d84723bda2abce9b048a155a3d9c6030b511e9626891c28e53158c2b289ad107a3b922abcddb1d090a4e349869505263b9222dc61b0c3a3b7c22d8ec0888310b473243dd85164e8a14fc14717b50a4ea1a8ec484472b0c55e8535157d075627a84ff1bb906c609881331cbd03c60f7925a81db07dc27986d5227d02962b089b7014a346a066c3011a9902962b18565019a20f4052856101d90336052879d0f4a14cc0788775019a279a078c2230a6607340ea80f1036212e41ee8e8f034906c605285610ac603b64db8e09196a06c474280ed08b63bf412e8ec0836315842b189b71c12159c8fd80ec81e3279c3d280a50f3a14cc3bd822303aa06c4078845b0692483a0d8c9b70ac2310425c83dd289a3a140ba8e9a81e315842b180f0814b26dc11180a50b7e06c41498557053e167c99a429f8ac22954220829f1a99) (q (ReplayFast.packedGroup 6 0x4bf63768bdaa5f718cc2d452f9839607640a252e3894a13a2970c5b90c954b7e8c6844305c60d2296ec03702954b5e3e087049acf16dc6b390f0a59716ec3ac879ca5830d2439a914aa56b16ec39486d0a56701c423c4c1786120bec60b4c119856301417f8c10a29b0cbc0d684550c65314e01b914c8a2b145429d853518a546163d4879b0e312ebe5d791a890b3175cb2f4443872a102c2219184854b0a9442c93fca51b1cd41a452818f424a02803d0070f694a2687d87148dcb1f3c372840aa50720fc324510d811e443291fc62f247d4a063199114a4fb078493dc0dd1b1949de39d9490a1af065486b52738b7e39e432452698f0e026a930c7292715497633184512a79418e00a9062a4b7138c1e4525583161e1c44a800b012d1b9649284030dca3932923c0ef259148fe19b825094c307c4530522393ca1162820c58d0e0d40f681e86f9208148760468402a41b07ec0d252058f420ccc17b4fd182623f42814c75f205147fe32187cf0c8a1d748fcd11508150b0616090b8a3d31f7c90851d5801644ca8e9c08d07fd470e01e8026815f09a4334818b012202ba8d0c7cd0d794656a26951e909706b4425518f81ce009a465ccff11962eb28c6c623230b1cd42d4517b9cf61ba42d45175970e0c146764e879d0e36da2cdc5350b35331e82b8cc721c945961f885e49f03120c6cc48419082017269ccd391f0236da8aecd9100ae2eb2550c1f11541454e35584caa2971ce42d45147873224948fe50298ed6102a812d0250dee40a289ec0df0342131a899c925080144661be83870ed2363494251158dd61b9c2d4433584d219a41cc8247066a33940f0445b901e116a888c1630a5d43a622894d8a1af516404b81290f0d433e316840a9bcf1f043e18de6a14f1c2c387840aa1373ecc8708427219d422e377840aa107189c2d45063803a04a276fc773070d15962b2819303123b7a823c33506f9401e19a81e0847308e46c84ffd8eba1da42054f879a660bfc6ca40af873233940574f81860a2eb27bdc37317653cf609b8f3c9ef301cc05e4f539ea63de489e86fb226d3de637c86fd22753dae0fc81a29ec7193c39585a89eb73d8c7ad8fda9ec73d6c20a91329eb7104c2168fd29eab43ec38b4f53a232445437b91109e9320fc3f6864e9e8701bc516824e812701b40494f3d825e41aa79bcfc32b96444279ac21b07121784174883f0b513c8603695049e3f086c1c481e11b0a1c1a78dc7cd0eed3c2e8838e3a9e131f2c0c24f039f7210b48764efd9e2a11ec5884efb83a23bde0e481a69de31e843cb87169dd73bac7d5842d21a13bae20f84211f6d303e0cb818d03c127860988c0f13c2223c00288010d2d3b9620d94b89dbf04a40f04ed98b7e52323f4cf4f0dee1fa44434505a1f6141276acce510593b3e3b087289d9700e404b43a98b620ea2762c0450b9650ea761c2c721953b063c380969d7b18443ea922f11463ae628382329d57127c38d85bf21f53aa606c80269d47032406381e09d37403c2d6900c9d2f07440eb80e69d1f36f43ba4e8d854e09340134e8785fe34e2568c3031a3d257e4af8ad09d0b4f9468f4e7382c614b271cc7330a5136ae16390e49aaf451ca0a8e38997b36ac1808d56994325a417a85d50c2d257e4af8e731941257e4af847f19792b465688ad69ce7120c6534e69a4e61272732c65109d106c60d88d1e9007114415e46798cf208444014e5fab5a2bba6c6c5e1056134966c68d2508fa4d72692cd8d1a4a121c6914e5b89f238ca723c33f04a9388ead58b0c9c1f1ccc2974257867e095a694d1b1255220f23c6c0310f1a516a0d8c1b109fa13dc6944ddda00242cc0ba904e9bb7401c86b825d211536c6848900b04ba43a26c6cd111a1212046874cc5998a32ac65184f3194d30ce29d85351865342e0b28161004d1fa63f48582998701e422c4c4b8af615e40e393e898173d940654bdd83924b5a561c3970236078255ecf5b06852abe0fd856281f704740fc80fb028902be10080af03c12aae84d905095270cbc8d845458fa215142bf4a8d934a0a1a53ac2750c6129ae027804b03c1294e0e891f922ca19ac23b4a4589022aaa505c0470836282a520c5af22f5282e097802d00b9281619c81e093f74f3c08f84ac93eb061c0f049e98ca2041c59d49e78fbe4a7a4dbc07703c126b60fe815d06ea068a4d4cc9f292e372222ac45708aa18b429649418dc21c72495c92b1282269e09b89598262413a4a0cfa702663e62495d5dd1f6502360468f1e924b02348a548bd811a22f2484c08d1519231e046965a9187023450248a9811a4b7244ac08d268920fe0469346905b0234a0c47ed811a50023dac08d1b611eae0468e68837f02340df47a5811a3b0a3cec08d2c6103ee04680fa8f0f0234ab046ab811a1aaa394c08d2ca91c1e04691528d7b0234b36469d811a3c222f7c08d1e85112604684488bc3023497d4567811a46122b2c08d2759158e04693b48ac3023477d40df811a037a288c08d25f9142604689248a0f02342f04505811a388a223c08d2341110e04691d2888302348ca440f811a4632205c08d0f69078604681e0879302343559254857b43ec38c429f8c4e094431892a8848b161422341db861a14420e6cdfb166a120c70941b19a1e13cc685408d811a3baa052c23b0875023672d81b1048a) (ReplayFast.packedGroup 6 0x502415745218a4212b2afcd0cf08b156fe5e68e0309f6385a28fc51f0992167c22584aca2ab1f3438b5109aa6a1ca2867c629219d2f56314866f21d12ede8aa95be88f744245db8bd508f62f9209dc0ef027547d673688a6a2ab47d459984831bf13c968aa8f24aa630c34a9855f78eb256f2adcc7a906a63dfa73dce7b1b8d2a9e06c95b8948b2ab45228aa6abe318bc31590a6abcb1db493955e3954a2f34aeec48d179557461cb86e3107d573668e8aeb2b97123468d55938e1e564aae4c64d0f9a56ac38a4ca399462db427d8caaab8f571c31851f98f9a1de2836c39723f140ee81d817320d9548673d95211795571e9d89192a84b00cca1255bf966237dc2428e10ab7b1e843cb8714ab771ea43d186b11cd956ce65c8b6f09f632c2792cf251b8d544e3e69512ab63072c0d155af9cda11daad6cc431b423844a658e18ab5716fc3b0883f0c95569e70d8da306d63112323c59f0c8d56865528b3509f62cb2acdccb7159e123465a55938e1620fc228558b98e231bc27a8b6698cf2fbc63a835f18cd55060e381a28a2b15a428a49e1884a27823f4c4230fd13a3610b8e8c8ab707a42ad4c2daa8231b25f8d46917e12fce6168bf2a317177c8c554ef8c4a53ba93dc1d924f502be04780ae90cb1f1443251f784d647da8a2c67322891abe2cf86ae93a301444e855538c8a190c14c81bb0b51141e10d850692cb079c4b2542383ce508a996c539265925be0f295528e2700bc389455b8ab625ba360c1ef0d8100961ba802494131f24504558186ce56fa0edc4fb03b524160fb8904aaef55dc2418dfb0a022f12abbcaa50a022cd2ab8cb0f1f02367a97dc29903764beaaaacf711b45554626484cd0a9212b2923cd071b9a372c6178bb51b8a07949234c0daaa255541b2836b1819428e15f90a2aa370bcca8d8d84aad309ac7998f6aaac314c4257852eaaab33fc1b88c28aaa331646dc83631a61383e29884b31c1d553617782f504324452aa5c531095e383aa9ecdf117860c346cb4f879f0e0becab84d3986120bfc69a4be79c26346c1848d9e97471aac2754b99970e2f9c5d18b9917d10eee1dd8d3891970334465553ba7f20bec1838b90819b03345e5553381c20782470c01d02ca2382a96c53b1b990e863df83a0a8973c4c861491d8f7e512c48e55258f721aec37f4dad975a13e46d64b6196c213e4626552189f23802a59c6cf1c5d4e7e32884eaa5f738bc97d5339a9664ce45d2536383e22e9a8bdc4c501be033a689cc0719f60dac6894e7b9cf613c427f8bc69cf74e7c5da4c799956323c1818c789c9b19143e78e4d1b7a39ea64ec7cf04360e2410a936297ff45ec2054bf397fe2fcc64e499d86be2672a8fd0fb0371544e87d92890eae102aa84c08f0122009a5aacb5516d52abe1c38aaf06fd5416092910caa0707a41d24bfd97fa0dac6695361937a1b2c0dc87a10dbe39349b054f98e624d825bcc7a30ef52d565bc836b16a953be2e0864f07b21cbc0068be097ff0d941b18bfea9db3f5c2169136a2631f141cf4f2180723c827e9cfd30856105489854eb8d1e5316331866508a14f0e8f68cc49cef39dc1c3511ba22a179250cca192b924f0a208c41d0822446a962d5692589141e1c4850683bf31c40ef8c6ea58b4b147174a0f815602b478e46c9a8d61b2450754c18e4a2432a5fc18b1d4552e601c9268a92f2dbc65884f5196952462cb9333080949763478de58cca4972619c5af1d8927ce4f98c33187214dc6f2548dac9a12d479f54898412032aa37c1630a554246805825921210f2e0e7807d1b0902260198089079529661358a59034d51b61ad8c04a8d30d3c1b38c1ca8b757140a34f558c8a190c345868921f63d543ab88bc82c30d1c0b08d8d06855156861900904b2423a91cc55303551ef63de9238a89f090c90654378b7e340ca1b543f85623d82a1dd5f51b3d50de9ab90a6a86b28fc5e5542b887655eaa14d1db108e005420254159b8650546e55425806a3fba971c6e90bc9048609092e2a2cb1ba48b254198aaa067c264541780fa441c0b28382a82b13cc6e35409872a0782a00c6cb2c814ff63e7868f0f46578a9fac79f0f621a3a9f9c051023a10129f5c5cb2912089a9f4c79928d14f962cb8404a7af3e8c12d8fa8a79358848495095ac22403c12c9094a033406412d9022a5bb4b748304fd39fa610447eb53c58072026a9dbc6511b0a35a29dac3f3004d4eb60648ea3011a2742837d06f04b641d29cfc4f51b854e563178250a1ef011c02290f6a723346c42d8cfca71f18bc20553839a3e2e0c9bcc5011a3549f6687924d19f5445e1ca833924f9440e806825d212543f687e825f04b2440a87ed11704ba43f2502c397024e28148d4536d823a1bba9b5cdcb0d763732601d36b180535a62ea86ee93e327c46b4835d1b494dae1b3837306b635ba9b1c23126b94d863e78776a6bf35145e08b9106062e92616c36106da0dbc616535d8c8619146de91f8a6af1d74311864ea6ab371466c8dc71b124e9c6b84d45a7ea0c041868d4497330b345cc534f84360e2411993c91d714d36a1480009b6f2eb4ae88db6a68f370c6e68d071b12372c0768dc6a68b2f0c5d28b5b13922eea99cc4fd17612bde0eb8838927f2c34593893f15ed4cd6124832f2623445417b530f85fa357a980c305061633b28a9c72922a5)))) (q (q (ReplayFast.packedGroup 6 0x33b659880851881331637d86fd20890c0e3468d1f19fe0c0c6764c799c2613dc7004bdd9b7a1dda346ce8705f60c246af414599ca0152066c0cd0d1a48440a245fd919a2f720a2c0cd052e184c6628145278631e20a2ccc50c2603342fe810302893bd67c393f88d0b368c69c8cfc8bfb46bc6628613052e1a343448685019a0a640dd814d244249e430385fd051a046c93d968521363bd24dbc073136d05163428299028946be14c8099019a040c14c80cd0d0a33143098145828a49245ee92f9235d4fe67e28d1ea35f0474b57847713c531e69fd814d244247b4858811b2d5e3eb463c4ef5a5820df2662cef50c260a5c6624ef5819a07e414b8ef506fa0a342fe8607039607240e286130d1a1a2434282990376052c04c909b25825b7caf7941501b24f846c64fc599d20c0c67d45118a225aa277ad1af019a07e430982970d123bd484a8cc5998a42c46368cb906123242662ccc527c21e4c7e28c9ea35f0a340e4861321371a1414c96829ef71e1c9674f5581b21e92066c0cd04792d967aa8b6516b13d561b38f7a9a2706d4201801501722f8441c40cd8c220a5c30980cd25d61f6c14c8e6b0af2150c4dc90b11f8a3ef46178d891b9a27246e24b77802e02f4a9940cdadc22ddcb7480cc95632ac46068bf30912344a682cf550d9657c2066c297235e2ddc066843d213634ca601cc031a0934ce9fc953b174a0bf469956e98dc6127aa75c299037653aa86bc097002a435a9ebc8392a4202e42014dd79bae2ca42418dea96cb0da45b252b3a7ae3ee25bbc6112dc12b9e03592b2956f2da45bb82ff16cd2ac65588ae7156d5b9e6cb8d12a71f504c9c78c5cadcb0a5ca5056e38cce59fab70d1af1f860a5ca4a94a0adbf217421089769c47388c6c856dd996a2b3c2448c9ea35f033485843cba35e0f3a178c2f105de44540eb862507955b6e0eb83caadb3072475d81a4adaf01d40f056b787e246345ff52ad9d9e1d5c4929552a21f1cc41be4c1b9b3e306c70944438bca110a87eccb5195e120c5674dbf97660c2c6df49f193e2341287ac0ff030e02340134fc38c2610f24fcc4a91e510ea61e789f9075136de14c81bb08861e849ce4dad805e3e9a5c8d0b721fa42aa066cb91019a1a2424f843d1a8b1b84b434b91819a0a64344843d052e2e44b6b4b978ee64ab25c2cfc3221e4f7c87a40cd85320a5c6a296b72db22e4424f88a30dc2033411cc2391b5a13fc2788baa819b54ec0668b8509fe13c417d8b9697232f6c6db93e117215ade6a296b72daf5b5cb6ccd4508795b566d18d9f0a022e9a6a2c297053218443098bdb1b6e4f84b6a8b9187762bd42448d4517220c0c5e056d79f8a3efab6acfc50c22184c7df523da47a17c25d1c6c70d9e16a2151c8590b520a8c5d1509da13a0aec86a56d39f760aec7d24c3596c230d2b68c1d71e7d586eb0d81b4ad9f20f417756cda39e0262b65c76d0c995b2625d891ead8f12ecb1a56c5979a2a942428bc4ad871f4432656c1aa660ac2b5fc54d0ef95a2eb4590b0ad7b00ec83056bb8fba46fab5cc2030fba0edab5bd2bd2d1d5ad610190609213085c48456b3875e48fc2055279839249e2b58c3f300a95abe2eb921cad5b555cb20424b84960a1ab55c5ef0b5144e60cd8098a20b5184a8a8286906b501c41a8a40a07f19ccb55501da03a40fc8858259227140fe12f825d2209407680e903f04b640c2847d08f21c55aae05d8286ad534bdc2d44fbf9f7e371a891c4e7224613a2b53c40b124a1bba84bd11505e128468088a11212d43f612d9084a05718ac3178446a03343f480c902a94cf299c85b5499977e18ec5e1516fa93236826a8c3af075a48fc6a8954922de102c1769006ad4b138475156a38e6245fab50d533056940b606380c9081d299e53390aa830718ec3dd8182a04b4094816569f83364652b4ec06f2ab709e4aad508fa11e096c861569b9cda0d4a5a2c53916895a66260843cad270d84926569185322ba25c2c4f109fe2e121dec08507795a2e86182c521c95a26a9982b289af1f6426b5339840e1f641db4db7a67236da694cd290c621faab43cdfb1cf55a1684a968393c618c441c567d9b1a06b406c84c6aa4339b42384d97acfa365c1b88c249bf7101ca904df39be637ec5e2813d1b315a066e3885b1b1159f61b283631871363e6cb8d910a6a363ab03d0e32c0e4022b3dd1390cfa44daab1c68f237e558ab39cb0f090a3662b37ccdd15c15996b328e10acdb044c2ad566589ea3ebc701560784be430a84ad60721290cde19b837eacbf402c2b59008acbb37ec6f984fb1789596e7a8868eacaf2fcc67e8c0906d63482b2acaa5166213d4596565385c20cc40f05403a1aa0afc84e4aaba8062aaab28c7610eae41b2b27c6732b115926a2e91889927120c6495541839e5502b1dd18924c906660cc818f03c158e63e795530d1d148626685210991486690c8bdaac6f058c2984f57948a12347ab56338f5a1e7c38a5631832a062c0f052818f524a0293ac58d24e958be15995350f4954ce06e9532ac4f13842195621ab5619323a4c74921d5587e8b28dbcac2319942f24d818fae3602b07c6e30e2957c63d6879f0e2d328e0af8ca2a13f427c84b54adabe21142651c54924192dc66518b71295a2dda5b8c4f70a062dc2b02cd2f171213d469555fdab0e1a94a04c0e101ba) (q (ReplayFast.packedGroup 6 0x2c3a725d733053505963268e6b2b9a193472581650a230c6c53641659c960594288829b047608d421e85c100765454a3080fd1519392e0b28e4b1aee262432681bb27121f4ca368d3d22b65d1c2e084bd2ddd51b618782892482456c0e28f0f0d7e48dc0068846a713392c0b285110646193414d823528da170401d84bd220a1afc42f9388a8db0594ba38511931219348ad8f0f01b234f4a3685b928c2144491b8799039e48a414d54c9891a2aea0b2c165257e052c18d94c90b820a6c11a9104a9930594ba3814a99e7189c97694f32d8254aa0b2c64d02ca21bc67995cc81c30ac415780e1246d52d610d823c99e70594326898915563b0c18782b1055e06b4070923728c21704264416599e60592a36c23d272708a414d4511a8c254546bb898903760acc79a851103a25d22679c5c11aee19340dd95a32b9a35dc0dd85c10c9a568c1ea864b0c4a54544c48aab1d860c8c17183970fda131c072972697e32fc4679946d18d1132e0428c6c82cb1934a6495cd1c962aac761912f06461934a648ec315560b8c17083971312193410681650c4e52d43f684cb23621cc419c939303c152d61cb8285296a5a22142c28529e505962668ec315560b8c1cb8099131219343f681652d125b5e13f829a82cb3b0c55582e1037648dc1538165007a009c4a88bb6a473330cb6b8be09c97193491c8e4b032200dca2c92f313123b740dd974d0b825c9aba6d2391c961934ba6819125e65732ba6d2391c9600dc4c4864d234e4c24787915b2e8f08ec21e4e4b8c9a15447258aab2b99392e91c94591312193415882b3072e4c249d194611c9609dc2e085b9047a0b8460784cca47348e40819746905b3c3c69e811b10595d1e326974703fa3784979864d03fa5d348b189750352330cb8557478c9a154414d92390c9a26240dd974f064608d42a9916322d625d442f828705ee3c3c06c8247176e5d1c0838026ae9f0a6c91c89890c9a5d348b5885f245234f48ad95ccae9b154c326574b84524f82ba4d105053548e691c864c9d875d24161c2c31d864142161c2c50586417aba4d0ab21720b2482753c38f324f0ab9fcf0f2e7d5d1e117812312a153de0fa94f6ae8b46341a35267846e499c1195743adb60bbaba0c23727c15cfe8ad8c031ea6347ab9ec23105e95cee301823104793016602830d16ad5ce621b97379e6208f2b9ad53305595406861950120ad52bea5784e6aad755ac70a54ed87e2139a817d1cb0a9e06aa7edcfdb29d93f567ea80c3205d5cce8fe9265050d59ceb398da0aa8b5514613573183ba1ec441c4fdb885210ac7ed572f87da19bc238572d82b601f2b95cfe3055d5ca63118395232205847f1c39705c620fa688cd1b09e6345a61ac83908e619bc2014aef95de3f8c68840959df602525afcb5f186a30c427a8b5aae4f2edcb92d2011cda20e2b91d45103491ebe238847300961eba488d0a5085a520226ec4fb0daa044c48884dcae4352942578c4aa94b139c27487992949568e3e88dbd2b455c7e4668476ae3b0c8c8d28bdaae37598c8c487f4a1ab54845db497d92fa43542d790d0ae333bb40ba8e98ae2f347c68b84fb17055c561718333081534be900847695df2bbc57884891a5d2bbe245848715dd4c4e1ca82ac82c7058c91e51d39fee13f427f8bce962b177c9894b1196222c5275aceb523a50eae1d587e0ae27130c06d84aca1eb064487a432b86560aba588cb1116255c4615686ad068d5c3e039970d809a02f277bc7570ec21e7206dc0db0999294e23b8a531ded524ea498e10ae1720e45db4145828a009a166cb4b15de2d3457e82cd1611587eb0f8bfe927f24fc551570985a20c8ab83c7d725115c160e493c6ac7758ec21b57038dee3eea4fdc599107a27ea4adc7c912b55c0601780351f311fd628691a51e61089e3fa8226a62339e49888322adff07440e481a2a8bf01d4a2f4aa98a0613dc554433d85c20b8c19e8a1f03c13df68638da7a1861bdc8654b61a006431c83a90bb1f52089c3fa8f7c962312042468b1096bf2d8427f84f116bd2f968b681ad09892f4e2428da6948b29145e9848517c923a632d88e88a2b123428a56f5adea102a900c0b524015bf60258476a2af3c648ab56fb88ee02d45f04faf9c063ebc7004a0fab8a08040658a0f028d25d63cd89748f5754cc3d556f99b120d8c61756f78f36179242fc79910bd455e8ab8dc8a5c70fdc971526fa78613aa7f1cae9091a343a4bfc97f0b6e49ba20ec42b083a10a47f156f58a0e19d2b79c07d0ca15bc60618e56addf36f43bc56eda6ea34f4b75c6ad27390cf60f0833d2d115ba66c282f6adc30abc55556a99bea382c2428b2eac3f1e8cb0f56858186400ab41d547297957c63cc87a10f522ffaaeccd3d0562045c0a350a3a1464312a9dd05b059243ba7bec97d1ef9502637b900ca7f313240d68aaaa147428c87542bfa186439415f90a0a7871e843d487ad17fd330e3128cc2a5f3502415851b3924a16a2799d0c520a205d48014c7fa9b2363455548959e6646ca31fc1911d81065e0cb818d11290f2e1e5863e956f2adc17e830b18fd391e6368cb906162dba2abc0771c8d0cee317833b0aae1eaa91ec7330a61033611e8611019946b60178045235937666ec83e8a35f362484dcdcb0612341a7c3d4692bb2309a743c0450b9648f2066c0cd0479) (ReplayFast.packedGroup 6 0x35dcb77406984760e04100806904d600e4904806f028e045c95f9227158606bc010831b0d222aac1a08d1f15562fc47be4691ae225762249c25f20190f5e88190ec877f1704a304381a57e57aa18fd487070101a61d3831f07aa080495f8069042e24bc9044069863e4afc100814707a60a640108e3727c6489c5618387290e1cfc0d7828b047608d42038119025639dc10c95d9035a1a4435484c7205254d422e88c3017e0efc7db80010fee2264849806921b50efe05f83bf07ae00043fd88a50926227687186f721e10f5eb818fb2877f02fc1df80010ffa200447e88f3113a160c33e90f0877f3e847d88fb91f76083c2e583bf0b5a423446f88ae83bf077c649431f84024afc9138ac31c6e0c6c18f85910b2a0f5cb6092091cee24be03780ca90cb327ca638cb6835f13040d7814a8c8f2fe45fd4381aa3a3b5c32341af835e13042e1831f8402467ca2d41af897613042e18201244e051c08b8119035e270c25d81af0982489c18f91e30b86268a18fc31b035e12ec18f966b138a26d468d41af863e130495f8201244e2b0c0a381172b0e04641ea84bb096a1b2c363919b25e60e049cc92ab2ec654243348a07144229fc54481af13750e0618d92bf0402489c5618147022e561c17c85c305320e04a7f8e12870308040a3810b257e489c56193e31a36367c6a68a551882380470481e92a6e055443d887f10ce55646bd9243250a517419a969b19be3e146fb431f898208040a38119022e489c25d85c3125e270c49788650982489c95f83d5097612d41008a0327ba14ac4e0831f070209ac9048071019527062b4937d1381280e497886509760c842b489c51383347c18d89b597e60e1c862492f90ca130495f8201244e2b0c0a381172b0e046425d84b50d96466c497939925565d8ca848669144a2a0c50693a7138124be43286cb1a3e12ec2609227096a466c4978201257e0be414c831b0ad6385c3e38da31c1a31140aa8f4d262d24be2b484c10976170c4978201244e051c08b811921be26d44e1d2ab2a12169c4d149b5a44e27148f189a386421b42497c8650982489c25d84b50d96466c2b490df19c6119a432c31b134615a4260922709761bc42e186d123c608041ea85a724125d944e28865028e4f8c17c892f2ebd219618d86f1257e08049138ac3028e045cac382f90d661b448f1886493471bc42b484c1257e08049138ac3028e045cac393e307aa0be425d84b50d66466c18d886509e6268c4978d10934738ec9cc92ab015e5d948f589a3143a29c44da93a7140524be27987c3125e57146cd8c3d1bfe01fca4f492f925e30f2432c569257e08049138ac3028e4f8c43290df290a4aac4eb91ea90cb1f0c86f8f131386220c43d8913278221946a449c38232045c4e18d2d2ecb023c955576386f638ea550c79115412eb63c88bad03da2c4aacfc6d72b3d5d860818386a9e353c41ce575f9a224e42baec631212934a641e8d29236134466888d1e975b1e445508bac818b06f406254aba95639c263bcc7710b631f29cfc66522c9129600e84a5273d144e668851315b9212e7a2884aa2371914321911b1a6d5d6e30a843caeb30afc69e9500954f2a9c6c65403a80642eababcd770dde56aaa43cd77131254543778ffca6df4dbc667540987d654825e9d40920212c465889487091a2f4ab70c1e3034a55ca9d5c0c304cd4c4e1bf96e08dd71bac5654aa183ea2a821d0c36907414ba61b492e8a3670e4c9d54d8da626363231fc099006e18fa7a8c83f2365324e634885b18e12ea63d48f2f05ee048c7a846eb992632620dfc6eb037d2e565ca8ba8aeab488493c807ca6fb4df470d5753966213cc59657498a762cdab7bc507046534fe17e8d3eab5f458cba4556b8f325bda6bcc7270e4a35e28c7d107231d559e01384b101cd4a6e0f9929b0189259e4b38b309ef3038c15f4c05980a347a140c2811ef1552e4bd84349d2f0a1c74b8a8c9d571a2475542c5a166431416290eaa9db0fb4ad754179fe613a29d5ce3706454d7662084f318794cae3018ba29a6f0e5c9ae4cbd9a6e32f2530c30b14c135be9d58ec293ef27dcab547afa30e1eba640cd6f19014b8e05c932a8dd31ba4a7651458cde4b8a4fcc54913f13d763eb894084971efc7ae40b38166092a770c3771dc102ee05d9144850b18ac1424ea984323aa2841c21721052a260dd829915110ca619481ba947306ec14c8a38a29b0cc48a653ad802a505a707c7331c1d25961c88964a6c31cccaa5535d8f9e4d7252cc1fb14b14b2e3b292caa66b085c99a4f1f842a3c7a79ac2191e694cb60f4932ca1171eb49d64cc984d64d8232bc4212acd191e32396190fc2422a32ac6550cae237a5fdccd1199214e45fd433baab60ceaba8c23d1e6210eab79cec30d7e456aa6acec31a7a456a8c6d18d273934de1868d36997f0fbc6974763997e53543b18ad6a12342448624ff3839e075cb79417992ea54720bbd06702f205dc7f955e9abd23ea263ad10703512fbe63a8bef0a7631c2ba7c235207e0a6a6b5c00d1ad55d36aad840a9adf0d841aa836f1add5d26b969113820e03fc0134c8d86ae0dc46465067a0ce444c0ba9022ac17582c1b683631931582e5fd836118513e1e7c3960aac93480441c43598b5e0d62ad1c6272a564bb2a36c54709590cee19d840aa85f592481f5389a85e))) (q (ReplayFast.packedGroup 6 0x2272846c29513762aac11a96572186006c8469103062e3cbc54b5103acae006c14c832329b23f6c4cf83531eb243ae21e8d06a11b595c861801b0fde0c8c7979716a0b7524472a5041914e3c927c4c01b01c53e161b3956e97df0fcc5f741a383f6068a7b4c4af09d52276775889c8347090c0d14f4d9f6e04c482d4f1388563eda777c977085a0f5a04ec5db013930de61b8d951bc627246f84ed7a1ce10b47da489d80360a6432689a920ba438c7dc90ed113a50b2762c01b05322864b04964324e13a2e75889c29c6f0fac9384e1f996a121c65b4d73a7664674ab74d6380a204a262fc08d18be358c2634d43819200e48cf93d30b1a3a8c0468d430805359e33e8ec496ff07c40fb8b7e9ac713840944d4987ae10bc4bb4d4389c2131a696c2e100d20782457c8af1bb60f5c69689769a734154a4090a529ba34b62e4804700b611047774cef9bee4b9c66f4c939c3618ec70b4c5fa27a5132618cc37186213ec5ad4bfd935243225fdc6e110612fe6098905c97df1944a674b85815a02c49f28f6895a35a2417b4a89a9b21c546c680171efd1a9e26f85df0d4e1bba542d2a30be52a0e3cd87a30eed29fe3c486fe94e353cc7c487b49477438433e90e292bb5cd469e86ad0b3e257251ac9250805287e79793cf08090eae3b583aa84af01dc50f862f04ad28c6b7c8d06945f17b43814a259caa3d0c2cf92f8829f359c0a74a1dacae2aac50e4a21842a014c0134a1da4ae2fc24eac26b2e8923f64bb885d1ace1fe2479d3152bb5237e73b83409077097c7d4468584360e2499392490e0d0ce610d8389107e1da43ae8ffd04fa5bd2198c97710ba109c1eb420184d636f48fc40afacae31c45f7924d18d101a603b833928ee5a2200dc2010036040c1988091011e48248e2811700d24f8c8fb81a1019e27340a585a72aa21acc057859d023638dc91392bf05320c6c010837f0dde15f447e87650eb2102c04e97471f5a27521c0d355193d0cc61c0801baa72237c100801b04d60cc496e807102960414074814d022e4fec93c883b0ac248848f6807f00d204ac14c829511e6101c21e84351c5618543068603080a5c94b3f89890f361e8caba929f068e300c5c287930606423c2b5868491e70cc414a88df0296041400d820127f649e441d856123da01a435788f306a25a8cb7348f384020cc48f688df003609ac96e8071107649e461a80690d5e0a2c14a812b053223cc11b8b8514063bd2479c14b244208f4119858d0b3234f45168f250afa549c368973e866301a4ba388df06620504063807f00d2080462988f2942748ec00048f3856e0782357ceeb27fe3eb2198c8df0036080471b922727c601a414c832106360a2c11d86af145a3bac5038d0727f2431c4798330940f0d4492196e68663432433e8d731d16350a00dc295140e0df41ca83870afa080419891ed01d20d2c46f8069003620ec93c92210ac239dc0d6916d098614cc4a5807f05321a12507c2fb0612358a342ca0f06061a149d0924d10fe34444138d39027e3112507d0b12aaa524c718887f104e04fc9ae8c448037281c1be8395070e0cc446f82010532031c145883b2442158473b801b2d821aa49ed4a0d95a233ba503c331029524f64238e768b5724f4194433191be031c2d588df00de01b400e800d00d20c6c73b837d2b0e06b419884c88b57281c2d588de93ab284c51a8a31147624144ea4a0784024f8c18d837d072a0e1c46f80690402051c91386af2b1a045c942828b0c62395447e859f28d9280e3f78f248037006c69e49bb852a0e1a46fc9bb0402237a4efcdf51b3223146fe49bb840226ec979921304d6283a4ddc23b137527665198f1a9387093c128801527c926ee4dd8069087927060dc87990f4251fc98249bb80d2080414c823b1dd6480c5178a0e936b1434143903f2af11abe0a3811b0d5e576247ed29122f523ce93989892ead1a3642e83d71c3e25da0d7d20305323c92034c06925b606ba0a4cce51e3a0522162d1e1216106be4798f59040201a40a6811b023a04640ec81d7039e06bc14c88fd07a6052c4a584bd096e1584b35852b052a0a2cba884312b0a1a341628989134753544cf42c58efa2714162899e8d1b561425e81cf01d2076414c834b070e0c7c73b896d053a49ec3db899f2b0a0a64ab7892f0d1a0c249d9492f873e21ec43082ca91fb23cc1008069029a046c0ec81cf05163d048cf9041047923ce100806911bf57140a648c3a7ba2a12457c3d712ee106c6ed401b8b32164430b801a914b2ff41b4836718bd01a6034810304022294048808f115e086490448af80d222940478091020606bc10093e3028e482408b91f7042e169c33481a1098e59ac2569277074e008411d837f115e230c852909f19c6280437b824121d615ac4dd48c39a3e276427989de915f331c4eb48a580d20e0608183808e6f110487685b321dd11062d785ad21e101a6034810502820804220826b0e6e511c9348a0e8e6f11041358069097a59ac25b81050282283c39b88a5290a3d6471e946e914b080418d9269072a2fc479c473780d2110413581af020a12f4507966b02820afc851856b04020c6c934960b1d9911061d3806901fa04140a0820124260df41ca833124d21cda198c39504320cc47b284408e6f283c1218217250914a69ee923304aa1cdc29446918c9a) (q (ReplayFast.packedGroup 6 0x13d46b989e52c9a37fa4ddc25d20b926ce00d82992c8205ac071943307d625dc1eb80a7146e256e09886f720bd24be00d82992c12525c488c0b12549230e1be8731003655cc1a5914f05f20a6433c88c3184e310c5ae8c4109025a4c61d853312da59047968c4503b630f2461c34b05f2006c14c88c30a662444b498da129ea2e9a488c01b053238446cf895b1795230e39895c5003605aca1995ee8cf3006c14c80bf17ee32444d98b6f18c632dc1ce87c90cb621ec43f88772a1e206c4138849037a043c08693430cf209c2457c2432b8a0be400d829913ae267c058934112a20df439888af0ee626246bb8d1b170624449c89485118614bc2268e71095217048e148af8532267cae282f90162006c68d8b83115e244627a92a51a2d22be9c8853324a659048dc85218a42347a44eca89064504ee036829505160564992834b04860be400d8299113a22bc31a877322e65b84ae9839d10f621fc40d8861104e0a64ae9801b125e0d2c14c8911053a0b2c09d8907885610a47db42cb9886121c620413b80360a6409d8bcd01de0b2a09dc48719be2f2c32d813b085a241a457c89d00da0564992873506960a5412182f900360a64ab995d3073a21ec43f881b104e22bc497cc2f0696371c5da841701de37141478547122f230c2508dc2915f2444a198590913b056499282991a0e1dfe68d84871a391cd60fd81ae8b4f0a2c11a82950532267c68380b100360a647758591286618c4999958506a6003400a851f29b2296a2c8ceef1c3d05ae929964128390566036829502b2068cb2b826b051608d412195c505f2006c14c864d02d6077c86491291fb626a421e843b2a0215ac862855507aa0f4c25785910162254495283ed02c618c484a94968b230a64326801b2c12029c84a8d730c6256f4ab041df85321934b2b899f03be02c4ae2801b21860eaca6c92a506a65d74ac543ab8646580454b41dfacae3f6c683416b853219340d1965702d643240ef912d087a26a20efc7ef0532068cb2b864d2192077c555801b06460b8ca809337291202ac104826b2b8a006c1ea84af181613ac153824f212a56ca0efcfdb135105ae0d196570fde3df468f415980da0a2c11a829502b205ac3f7843d2b8a2abc0e481ae82d705643788387289e571455780b1015a07241bf824305f205ac3f781df1efe0eacade871513ba1edc14c864d289e0d2c12195c5003612bc1ea8c0b01ce0a741979609014e55bcaf78977026224ba1d5ceb5095e3cfa0efc2990c9a571455780b106fe453c05f8d39065e22bcb04416bab8a2abc05882990fde267a0acc37f2b8a006c191920513ba2abc05880ad0156072414c80bf0c9a056401e8c0b054e274c50f8631086e3c1c0b58d0682b30a641bf95c500360c8c90289dd070e513c55780b1015a07240ac83ab03be287c89982a707aa302a0efc01b06460564a158f4508763f949a3416b86fe48148a78f61143e2444a4090a504a641542208619008e3b9402d867d0fee403c86e88991d1105661c3854f289d01b600d829900da05ac14a823503be05641918591031a1df442f95c88b23154c71d415984d6031c047809103f60a646c28ea3181e158c0ac877d10be2624aa741df85160a54036816b011e02440d08379297e50140ef8317099a52fc0d0818b018e07ec00d859118be0f4c04d45918f9a06842a8829911f2350c4f2898b1e49077e00d83231b0a0b8433489d71402427c12089b082d701b414a8235051605ac0ef831703f6031c2c8973525f2057439a8a25068d16462c88f4302ba50122c8caab03be1fbc13582990c9a023c04885a7031a441c0af82d5113a2fbc2c8877f18d9227676b8d068b4f564455581df0fde09ac04780911d4619444f885918532193400d90c32c0a30b4864451f922e0f620efc26b018e023c04881fb05f2006c1918d851d46303c2b1815f280a077c8d884c683bf0a64326801b15563cbc17b8799251e0b5454b908f03bd05ae145829500da05ac18b816b26e6062c0638aaf011e02440fd801b0b4e147c10c953325f219446b185910135169e10b8e550ca2163c04d808d20b5147e1bf95bd157905ae1bf80c7155e023c048801b064636142ce85a30b2a169c4ee89cd192e1e5c3d183531fbe16aa04dc43b233d01b644e851f13760a5418b828b0192031c3e68299289a01b497c8d8d13122a0a036c01b0192026ca268a1b00da05ac398925727463c6a0b5c16b0e5e151c8fc4a1b955603240638a25143a10f48968d0681371f3401c809b24d2593483149bb8a3e227414a82350516032450d801b06460b843c39325013600e44dd8eeb087a3efca804c35aba60d8c1b08e1f185d26ee775843d18d633ec60383671375286e00d832315563cbc9928a97218628747a18a1b2746073c7ba87768a43006c14c8d1b19fa34745c181db1a2d147e44e851f052a0c5c06380c90a4226f497c4521937a20c4370837d003638f4a268f21025200e42908ea28a3f227400d8295046a031c064837d0646594c00d83231e5e4c941be82991c7a5134790800d007210f4792851f18693c869e98f20a11b01bc9994f21813601bc942489d852a22724ddc01b1d0a430a44ed08d13763c8406480c70516595c44e83172e6a05a42aa89c52189227600d8323113a0b84a5c4f2180361fbc99b832305c23a8c790889d887a) (ReplayFast.packedGroup 6 0x12fc48f4b7f896e10d25bcc23701992d860f784fb0daa0c347244a5b87b6296a548c3eb0a4a2a4423b4a8987d61e6c3d494a694e3034cb1e4a5b8bce10ea52bc625281d28d61298e76944b47c401f43c38a0207c41e18138867f552c21e42578f6a0cfc12b862b22d1286e00d929f24e1280615682af003a51da4eeca6718d9274e51b8501014d27369c2974c938327046cf81ef179527060fb93629377367c5e583071a3526cea6b8b72930f0c041838cea8ea31efc3a8495d8f362de249ec107034a00e4262492f82960814b5e45f58a8612842fa857f0f42534248bc47108ee075c91c491188160b8c46348fda9e620e2479c6ab17fe12b2360cf312dfa08ca34ecdc9163612146e045a799522b342468ca6883b25549bf94c283bf57a47c7406d87aa00f201fc16b062e0a540368299007e10740ef8243046a0a2c11d9323131235dc3e68d3d01ae568c92185a703f6154436045a792fa006c14c80bf0ada1fbcb26843d08063c1c1a88d072806400c46195e921ee3e0a0efc06d02d600fc20e826b0532077c0ce864d12ea47e41e387cd24b2509c1a98a331e49107618b829500360a64b4f95c504860a2c99189890ed21dcc69e928f0b4e07ec9a0869d019655b4a2f8ffd2b7208ec20e8437035d169e6b5893c81af12f42e08200807f08ec0b588f3007e56f478d403f81ae07ec2d3816b007e10f43f781ae807f01b406b8187011e07ec14588f304d6169c0b58317052a0a6405f80c712fa103c4ae95091dd610f401f96251a0e26a4a018f831fb923ce03680d70336169c0cf81fb266e1b0621e81ae8b4f035c0fd816b062e01b414c803b27aa1b04ae282432682032c14589870b4e29c484a96088b4f05ac03680d7033e169c46dd5bd2c81169e0b5806d01ae07ec36080cb0156090cae2869d052a56f42d346c180da05ac06b93d50076006c0fd83170532023c0cd818704d6031c751840f0ca2358ca6c843b2081035e0b5829500da035c21e86c113820a64b2b912d17f91b0600d843d0fde15b414c838706fa1f34398964d146a536482041df8036465206bc16b00da006c3f78295096e00ec25e81090d7e56f406b96410a5a2714360828b070e428c0ef46c180da006c01d902d021119e625089c48b231e6498e456f96fe2e1c0f78cfe8757432c37b90c682d708ec0b541bd807604ea0b5c3ab00da006c14c95c504860a5411a828b064605ac3268989037a07ec9a0869d0aa2032c055945f108e506c9848f0f143e107421b8f07070110762e08ea0837b0eac14c816b1312193400d8295064601b414582350486571417c8d6b264a211c0de92371e1e0bdc2c8885e837b090c00d828b1ad6211c14a8e770d7e00ec14c864d264a06f420e843d1f7d06f600d828b1ad6211c14a8e770d7e00ec0148edf06960a6432693252ae60be477590eb037a5d1c61796811b9636245da85370ade245c6e2416b875601b412195c502d607ec34e80cb015619e4346c26b222519e61d5816b03f6032c05582432b8a1a7400d8295064601b411a819f0cf2494c17b8219222519e6ae28295046a006c19181fb019602ac1bf92050b4f2774889416b80360eac14a832300da08d417c816b0b4e164403683ab052a08d4145801b064605ac2d382d10efa077cb2b8679225a2d8233cc4b70076469435f8f788b4f006cae2929f2d7e1e64b2b82f70d7e00ec89693370a8610f4923416b80360a5417c9213264a05ac2c8c533097a12cc775843d2e3a5a020b5c01b052a484c992837d0e620d2c14582352b8a03a417c8299017e1dd40b587b70d7e50cc014803b0b2219e434688fd021e5d1c1a5829500360a64ae985a71f7e1b0233cc01b2ae64b5433c8c6c8fef18bc12943ab8fee09ac036803700364654629808f00360a541d58ea29187387c64f48af85325a5244ecb5b06d62e923fbc06d00365a7a282c505199640ea282d06b206205d489a406d847601b21d5cd850645056642d95d2827716f41ec406d80da04ec0ac82950fee227421e843b07562aac21e824305320f4c28284af115e4c94135801b13b20c8c8d280e2915f26243b394610c9648dcb9545058efa131ca30923723610eae992826b00360a641e9899f07da0eac4ec94d90a0a18941a9489d8036068c14a93250532227461a8fdb1cf62fec7df489d80363a146a288308fef01b409d8159051608d414a93250346090cae282f90fee14cca8093908fef006c17c87f72a0252149c847f790be1cbc29684a123f234a4a0e44179a1e301c67d88db1a1904ee036829502b2090c00d82990276105c3b4898922e610f421d85c128c2192c73b85a30c4a3f8cb4d889c8423192c312969a837b006c14c80bf1882367c5e58e1114ae337c1ce80ef0f92196c43d887f10ee3214360881b104e21240de810f021a4d0c138805b04221fda20bc06d02b2105c2a9944e882f0564036829506fa1cc400d823505164c94ab9813b115e0d2c12195c50532230c21e843b125e26cc299876b124a105c6218b5d1882120427a8c3b122230f220bc92f05f2006c4dd80b1254a038c4f2951107a60c5c4de883106a6325c36986311e4e0a7447995f5073a21ec43f8867104e105c5e393671725105e9dc84f5082e0b6c6ac48f39b3e2f2c704839d01de23ca4ddc01b0532029cab780ef073a21fc43b8827109204fcaed89bb19de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x465c0a684b709d62f6a3f1d02305323c344ba8395072e1f8c6b78f2aa0470a6478681d90f3e0e5c3d683930e2a0c8c8e280989fe72de4a1e4f0d80fe130415b4ef7a7ea50f2340c5bf0d023bda76cd2271ed536be0fc9227034d330e0818020934705744d14ca9803606ec830434182ba5bb41a04c53848e0a6a142c471050a11ca61ac2750479268eafe834892eb1eb44bc943c91a7073c0e990068fe31f4c6d74521856a0ce61218211842215b418f82ef12ea217c13582b505323cb48bb95d50fe2518421e83d51fe612947b284ed00fa4ed218fc2b505de0a643ae8769063e36a48f8828b2baa10ec4c48f5104221bb4b9b421185de575418f8da9053226241088cc308750c7e51282b585de0ad46548393007d0ad618f8299056a26242e0864b0b4608441ea93d305de1da414c823d0672422c21d431f85de10f215ac2ef0ada234c06489a3248215b461a8e6b018e0bbc18f897504d60a643cb828b2746314c4c48521087a10ec1ea89ef22fe0ad2290c26b1db2229c1a9967f0a4200dc87a92928a433b0c2904ed9a4ca10ea629c9a305de08f24d1c56d186a00fa469c26b05325754348431fab7a234a15ad5332d420ad4173878685df0bbc3b4826b0fa21f343cf87970f3216e42b682991312477ca308211063e268c21884cd0986314c29796a52e25268e17787990f2e1e7c3e687690fa20a644c485b928c209ac108831f02d610d41ea917f1db23d144d14ed985323e24b45899e863f05ac12195c5046e48dc17a89a285df16e42b68299253e08dc4c492e123be51842d186230d223b6430a91f1107e05ac12195c5052a14bc786843107aa408ca0b84c7063e40b41775023ab8a090c14c951528c212dca2790232d9e0c7a811d3e102424462786c4350986137cb894ed98c2a0a6476c85b925c2168c2b68691253e07643d6801b2816066c030843109da038c7734ed98b720a64a8a92e1107e15b42d18691131208448ef8d771db23c3421a8b9718a6422a786c0c9018e0f549e9936124b63a8a76cc29925c215b400d85b90b461a44b4f84c697b3006c14c8bd3814e55bc1868a368adb2f4c11b856c84230a641084bd3887a0f542e0856d0876014c2a9854d0ee61d9c5e98daf14ca09ac14c898912925184b4d8bd91f0e3b624d1c2991ade267a2b6c54d0a8e154c3b98bd31e1a12f4135801b053235ac2b68be1131208f42dc969b067e4f844d14f0d8a9a1dcc5e9823d0b7209ac14c898923be5a6c14c8ec3133d3b667a98a3697ff49bc0ec8bfe9b5f081c1db4bd3803600fc1c983970646185465445e197a6402219ec5e106792526312894898e319f485a4c6f9e1a3b0a628cec31a3d30de0f78e48958b347c6388ac518dd2f6668592368383196c31d81c097570f8c38d40b38b523adc05949b7a0c626da5b8c79905c63632452c78700de0b84b7643138fb20c4caf043fd8fb61a2414c81bb114a0ff4322876d0c864a221fec7db239e22948cb81e3240e14cc344863507fa12bc2a18bd887fb1a243ed920729f6473c8cb81c903962dc438d8499053202640f185330a860ff45d58fbd2dce484c80143fd8d12583c7af86350c9e18941c383e907fa2f648e583d9001e595c63f8fd31a0d2f667758bd896e33d7ca22829901321a240dd85bf1db212ec7b18e2f2ba2429c7758fbd2dce39fc6999022914b22943ed919703960a640dd8b710c8a190c3ad868317fd2dc63ed91cf0a86481c5b8919703c614cc31a8bd9adce41aa5b8c8a516e22eac7af87db232e072c0e48689053206ec3278f630c4a0fa477583d923aa5c825d5c6890b823baa5b8c8a50fb6465c0e5829903761914321875b2be222f2452c7db232e078c8e794fb240e14cc14c86351cd6150c5b88c51186e2eac5b2850309f222946d74bab9756140c27c8e0497572f645d5871f2a862fb25d5cbab09ee2ec25eccbd909ee2f8a61bcc37268a427e27d8dc2a0d737346e2871f1b11065e49d81970131416e26191cb098d41566899041adf61fc2741c62523960f64327800d1d06131a273d5f109cd40ee7b187790c9d3d8e3118f62a05b036410c801b1816064c35f4fdf803a00341238a8c9fbb27bc2864f75852a0c8a793c5bf2c32547485392729e430a6c1d3823c9e0310947804ee58dc6455276bc01b0131359e0618d6691eb0a3442345f18b5a17c447a91b49d6b43340cd814302823dea750d66119593a2690092a69d0b3adcabe4e7b8f9e1a3a71dd2bf10712f7613587cd0c02182c5ee4e1f8f0612949da42b5804e08bc15a47918f220e92529ca5323cd285e3cc8a169ae7074cad84d638f8a1bfa6acd4590565174639885d09a8b5c8c0d54d43961e122c6d0422d845a0a1a115c22b053534e67e083229a530a6c13d823c8d1b3adc14d43c1a6060f020adc1a902b61a3267ac29706450cb6196832298e70d3c67a4c6984d654148b54b678f521ec44ba95ab12b92b165b38d2918e6123456281db052a31a2694c299158a2d9c538829718d1343618d829a99ff51546074ccb891a315a661d265047932a600d803f192f0e5cb198322990b0d8c1b08bf698bf237c93b8cc2986b1e7c3d38778867b0cf497c4c0f835614145fb4b7984762de2340c7cf0b761d5c32186811d9e5aaa603c67d083e0f2a5fec1ad27ba4dea548d5ff0cfa124a544ca8915212b462b18ad0970f) (q (ReplayFast.packedGroup 6 0xa640dd845307fe146487d84488a3314fc28c8ffd035514fe3d681d30396069428c44538c8a472c32187cf053206ec9e18453117a072c0ec93e3291a0c8a229c7572c9a11264f1928706450f26341864507b2003c3e783c91b1a112498488df18be4d62224c6830c8a190c14c81bb2a3e19141ec800f055a002c8e587cf06464a1c2248299037646cc95f86e508ed11263ae87570e5e06ac5558a1d290a43121e4c64507b2003c32187cf053206ec69b906d0dd253bc57b4381966a2a94587813d16590d461c085530eb61dcc3b6826700c2191432187cf0d120a640dd828d0d060a5c83683c91dd63ef41a8900287932a9ca95438184ce018432286430f9e1a2414c81bb08a60a343418297046a0e0429f875d0ede0df48368395089243ec19192870fc60f242d447e38d56416a1e4c3950b3224941e495c718be23845fe8be08a7f191432187cf0532226429f8fbd1462400a29fcf07225a177c2248f868703191432187cf0a7e22640d5916b0b3203fc3748eeb07011ba62cc8299037644549e7844905650e0608185510f9e34f4191952b0d9649641c0453f8c8a190c3e78299037619dc3ae906d1dd614fc7fe90fb06461ac69558103244d14fe1c48ed11cc23d9c77945198c8a190c3e784491d5a179444c4453852e099c3e786430c8a141c29f851900c2114c14c8ae516fa4a1c2448be68a331a0c28c453f80c2099c22986430c8a141c34182971dea146664e80cc8a0f0a640dd90fb0d9625e2269cd07060e2ed2229c6891f9642b464f8299163618d4146829719b2362405081f30a0e15446e391dd10ee212443684d308a5141e14c8fbd2001114e0b6930908a635c446885192735134e66c823f23b64b9c6e044538e7e4c246b88241258e14fc880426782f65d1c0668683051a5d1c3448c9d2e7105ee0bd8689051a1a0c21d86890dd208f20bdc6830c861a2432282990376141ca8f82f9097a4cbc25b84c101d20f5420380610f9e18d414b828d046a10ec229839508921cc49ee96b70da644542ef8b1510be5a9cb4b942927320d2c9468c5f02a2074441c82990cee0734ab890fd0f8a44c443d8877122621240bd87010e0a40247d9802b0f4e030c5708699165505ee0e6913110f2211443f882710ee05ec37b90e70ad633b4133417baea60e2c66e81f301421fcc358856b19da40e40bd84d318991ac680580c31f69114e3218645053206eca8f932f0f9e4bb4229810306fa22641f681cd2ae243f4a3486b088a7191432187cf053206ec64b83231eaa34dc88a906d05ee0fb439784532db51e9e0618c328a0f141c14686830ade1ba664e8f308adf1a2421d45078c861a2414c81bb0c8a547c28380610f9e08f41468683052e0be421d961f0add1ac61d594548adf1a0c3e792ad0ade39ac35886a7162a131c299877315565d7a358c6450f9e11247a48ffd25da231c67f8aab1a2115be32286430f9e0a640dd8d37222a41b47a4872f13f6131a283c6450c861a2414c81bb2a3e0d3e1c4821b072e46cc11e40618d120a64a2c80990aa60d3c0e981cb0f620e243f181a704361dbc03088f914fa506c283859922ca3892283c34f0fc60a6404c855303a6072c0d3806114fa1ec40ee87cf11f220e41cb94591b1a1dbc3d387ad12761a24aa986b1094612b6202843a869f1a0c14c80990aa6516432286430f9e1a240dd951f069e23e428384cd261a2e5c26284ad2ca223cc8e48cf48a0f0d3c47c86430d120a640dd86452a3e026414b855312761f3c0cd80372226040c44c8edd0b32506c1468507190e0c8cb2897128a0f0a6404c85510d1208f41188f31079311c44f1434f8c861a2414c81bb0c8a02642a9893b0f9e0d3cba392db095a066c88981910c7e226403585070792130c374965120c50f263e79627079112b614c80990aa6516432286430f9e06ec266930d098a2e8c28388f2869f0a6404c85530f9e3b2c53e803900d6506c2568ec10ade0f241a781031b5e1dbc263456f8aa61914321829903763934af886e91ffa12dca3d434f853200e42568ec11d9601bc04c93090c861a240dd86452a3e154414b855300fe1f3c31a8f2b20c62264a3d96510b323c3c7bc8d1f19fa2b1467b856f0f8a0d3c94b44ad85323b2c037809914fa506c321868903761914a8f8551052e154ca2c87cf03c6071c0c8819503f222642cc924f095a131c35996510eae03842058b7d0da62a5c071944a952f2a5c72f4f2b853202640dd91ff21ad397e68f8e4919f9141e3e7872f0a0e03323dec7250a6a1ef2691ce5f08fe12246914f0d83a207240d24ead86fa0e141c98ffc91330a640dd8ba32075117e8d48f3527c10f9e0d58bf6848b2264448804708be09141f349b58a1a40fcb1589b4990f0bbc0c88787024e0c8a5ccc155190d2d161aa82d6950f14ec5a24887953e5274443848d17324c0498748879a3e12348ba4715910a223c443917d10023ab2177c07f056e072c3cf91971dce1c5417781d90f5a12dc54384eb1f120262543c1d9072e0e4c4bad1c506451c561778f0d0f3e1eb411d871485df3c349fb8389043608f42de84bd03b2072c0a6879f232e3b9c3f18f0d0f4e1ec40ee81d30f5a12dc275852d17b62a1c301843108ee47eca2386b10b521e9c3d89413287a18cc17793228fc70e2410d81d90f3e072c3d687e30c26184411d80cd1dce) (ReplayFast.packedGroup 6 0xe24017867718610ade02f8c072822395c15b8ed10c12030c1a88ef2950b52d41c445b196fa006c5724427808a00bc2d885cb084e2a12603cc07056e3be412f8ecc980f0adc77c83950732301c30c861d04a23afa603ced1006631d42d88c0698eb017c7794657808a02fc32b4bb1872e0e4c5be86151a65017e02f91f11fe529063e4950290231be476d425ba0ba096c82548079762434a001c0c300051ff69008472810f00ac21781310005001e02280870dee001a043c42f0d2d001e91d8a408007001c02c8003000a201c04340078ffa1fec4088805000e03d262fc59f08b131363a18e18986713ccb0a4c31884e3d9a5ffc1e910a92f8e21687a697c3030c01588011012016400191bc9763422412d90ba975b55244fd483b9f1e20ec7dc4b9798da0dc465d4a7f811e061c6c28ea28f031e0453f4245808e09125b8c5a91b7a20fc3bd4b65ac120a6487e445780ea480422b40b3803e02ca5aac5b92ba9234e0e888d28adb1db42b64b4385de3ad2479c2171d0918fe0178f008b0f0bbc31f44a5801e129200cc01911e5106620c85868ac30bbc2b04b258fee4b323f1c7d10fc52c863d48b70962f0ddc7164aa1816a59122fdc5fb273d0a065d685691541012e0258280840f0a6410349f583220bbc4fa41f783ee15a4ab9801b29ed1ce639c914c95bf3acc9884ab9801a4eb2553c5d71a250ea62d683a8953339b49eb4a978c425ca250ec03721e90f2e2da83ca82c30e540b049fb87265aca47ec1fb221923ce0058cbe91c309ac63a48dfa33e40ba46ac59f2e5522d61778f7a9133175cb0d485f96ca2d52417c6670c0e1a3a324c299040e464492b86488fc71cbc58b47b38e4a2c823c8cd0f1a12349424196908ebb18343d944138f821eec6f843dd87ba447420a8fce87bb104c2168fc6840f5a54389801b0c4e4b84a3095d50b823bac93683dd0196081c3ae871b29423efc858417782ee419c813817320d11d763899411007d1c4e2df94608dcb536c90d42d787260b5c14a8c9f052e19344c486e9061e341c372915704160a2467945359b9a14d46e246e585ae1b941b68355185e4c246b842d7852a4c6c64f8b1b06960ddc6b88289052e33646e4848d05ae371cb388dc48dd3486c8ab46e58dca0a543268dc901322c6c2a8848d1b8d1b964c4864d052a455c2a88fbd2036486c1448cd9061e038412092571ae1182676682b704b23afa2cec5c112925a6a0e0c7bb03811576806909304b2431a1e8c5c107a1034e36686090e35027e337809f0dca11c41fb83fb0bae0d4c8c480d30a7e0c7414d44f7977a2a8c2468bbe81a719bc2389731013e16342eb859d0b2e034a224c17516bd034ea89864e813f19bc23883f72e5e034c1a983db0bae20e404f81c903ae051c37282f909ee523a069d1892e5e19bc1a9847107b60fdc41c809f0392075c0a386e505f213dc0b385991b86157438980d30a661d741878297074e11243c886e91bce1f1c6f64791994e343c84795e52eb11ba60fa857711b222dc24686e88ebb207c3c881f510b615dc99087e281a719bc41c81c903ae051c37282f92e5e11c41fb8dc30aba1d74069881f903e1f0c3e28d90903f37a43e58d9481a719bc41c81c903ae051c37282f923125cbc1a9847107b60fdc04f84f71b8615743ae816701a61c4a3f1cd95297a2e923c8cde9177a3644a5e95470f21034e6c48dcb176a371c06987908ebb4624b97866f06a611c41ed83f71072027c0e481d7028e1b9417c84f70b320c3c14b83a708923bec67f94530562512c577471385f2027c5938aa316462b7c08994bd03e21f0c1c888bb116a220440f882f11aa1e4409c8577161a14cc0b783a71df62ae22aec66f1072072423883db06a65cbc2c09197240e1edc2ae8b27161a2a8c59294bd2a8e16822aecd8903e60e9443d88b70ab91ba65df94bd1bd915766e594bd176913de5ed8581232e15ec9799207255e1edc2a184f71862370c2ae8d9509f62e922aec55d07162a641d2887b10ee22dc3748155265a1fcc0898bc28dd3378ca5e8bba89ef2f6c95792070dd213dc27c8b6317c62ec49968bec8dd31ba424595be8dd32aa45a146e58cde11c42eb85e3047914fe3ea965a8a3314643e487bf1c3114666d087bb1b49141e3ed965a88a7481c14d44498cde165c31888fc882f48bc95e863286a3109c2d8835087ff08ec0a543c9a3c639c2122c0670056030c122944086a33e0c0018712869f5164b93426780c21a24341868b052e099c7758f5f288a0a640dd85c111f212bc25e84bb07b23a0c8418f630016003c1a88db713e20d3a1a8d083053206ec0c7837f25be50fa1a7cd732dfe3d6c41c913284cf01843448edf0363595c7ed40618d120a640dd87cf0c861914133835123960f64005800d001e0a343418297108e0184257876d0ee61d6c2a685530a8e547c5ff906d07920be432286430f9e0a640dd906d1b1a0d3c5558a1d0dca06c47ad841687931d6c11e834f1d710186133864506a20f64006828d108e0a5c341800f0016472c03086430f9e1a241e48507047a086c64e83891d724d3c798875724c606ac7618a1d1a3e30247ad8fc520cd0f26133864506a20f64006828d108e0a5c341800f001601843218689053206ec11a83c9089234dc88d86e9024e0ffa224c64507b2003442383c90d06002c8e586430f9e))) (q (ReplayFast.packedGroup 6 0x9ac3404d13865e2442687c1bb05363adc4584d0984fa0a6a338c6710ef909767f7825d209508b6116829a8ce3443c3ba422d8ce208b24c0c36d130129fe55d8c3b090a310a014c02914fd2dc60148b709a0700a4a6649b7805226da452c02911491a060148680832f00a40cb42578052095a67ac02924a92b460148ad089cf00a42734cf3805235424e6c029139931a60148c6882d700a40b549178052245a488c029122133760148d2c867b00a419e4cbf8052594a034c02900d132f601494ac994f00a4b8a4c9d80523d4219dc0290675325e0149238943b00a450e4c7f805231fa3d5c0290f550a8e01482a2990f00a47604c7580525a9a618c0292d11301e014967c97af00a4b574909805224225d8c02920552ebe01495f8972b00a4a9941998052066247ec02911f92dde014963096eb00a48674b73805244225afc0292c412d160148ffc95b300a4ac94a9b8052544a548c029200d2a1601494be94d700a48144a0380524b2a4f9c0292439263e0149152930f00a495a49798052498249bc02924d115960148564925b00a4853492580523b3a487c0291d7923ee0148a6a91d300a47a448e780523a8a046c0290119231e0148924917b00a445e48a98052231a441c029115120fe014883e8fdb00a43f647b580521ed23d2c0290f491e76014879c8f0f00a43c346ab80521aaa394c0290e511c1e01487068bdf00a42f745678052159a06fc02901bd14260148508905700a46e944478052111a207c029081d102e014840a83c300a40f0481da71a1284afd480d80520a640dd91c10a122e8a404c8091dfa388a404ce2309123c52402c0292c5e00745bb45d981c2495a054d25f063217640549473029517662ec80a98152389c40245d9a4be0aa40548ed30632006c0dd86cd101a176440485a90c56488497b480d8152389c76983190dc6006c24f9392901300a42ec914b088d02a640487d91da61b8c11b80a890130c643718cc327b60e1a402c6e31da60c6400d8979272515de0f78ea68ab302d4889448f90323c920abc29502ad0f160f881e51881055e187815715f2353c246886f1a99055e18d815706ab2a945e6886f2bb9055e18e815710de4e5a0abc80d02220e3c187831b063a20143e98355166634744378e112c2615643e1899111b215dc29983c518860dec14481fd1bc24c1c5b38ce11c16363405093991056055c6be43c59a3a02141b683c5131e382c0a8815317fa123c6be4355901a0d54404480d83e207b40f28b310aa22aea404caeb10de572a1aac86f06a90f0e2458c2e86ab455c3e086d7061e0c7440282f90fa608ec1d383b105120d5404c8a9107863104676836d01de40d47fa9747098205921e1c1670f821b5c088838f091a14045708abb1322196c07788e70786539c39085331b650d566f0855316ce4c1c6c69399101212345708b2f160a196c1aa892c90132cc466f8e09168a35ea402c86f2b351feeaca88831c211f2e0f381e9174e006c58747b197060bec5c947ad930e2a3a3cfc71d0c16200a3c6c2371e0d1e06245847d16551d4608987cb09ea543a01fc7cd0d9600a4370803f0e311d368e98fbe8c13182425d84b509824cbc3098611052e08ec0a58bdb1f7e3fdc8d2842b0ad62df47e64609898216d630882970476052c2bfc9b92161146e0148f268893441c60c4013805216e438687090c0220fc0099282884f3cc48d2926487832dcc5ba848d15350a169d8863105090e5e01c8edc872b169ca548ad88727117c7984389805200fa177c307191d077601d86be83b34044865825f21e1031602b881d101a03149c341818a721c940aa81e910fe21e441388751216576c0c0851d0a361d4491880d10c761e320e9cbc9179a2d74552818317a1072e3c0874c834f0e44474405f8532280c30b405b975e2882014c02900be016c2e1919f034e393c014805f0976072c26081d3034a1eb40ec84b509d6069c3cf81cb0afe3b9c02d81d91ca239d40a38448834f00a402f805b098207643cf81cb0f5a12ec25a8f8b0afe13ac773814717b61b2c0ee805b072a072c0e9839306fe27c479c81a71e7610bc4f9402983ba3bcc72b8029085a0bbc74c81dd1de60e2477f80071dcd00a67408eff03ba3bcc1c480291cae0e5c77c802b084d0e5e02d965900bd00a60ee805f071200a401c83970cee3a0472b8eff17c63bca1cbc3c1072d109e33e8be2872f017c01c805b039606bc8ab41dd872e47c40ee94491df10e6625e81a883bb0f040ee87b1084e20e41cb8399072a399c02f81d903961eb474096f11cae3afc487880911f616d425e84af1dce051c27596548b6b3a0402d805f03b2072c0e987ad1dda24dc77f84c1096a0694b8c8ee7028e13ac5af442780b6278a1cbc05f00b63d02045ccbd172a2f5a02dc05b05de07640e58147084e0e541cb8393150a0c8c04589f106fe3b32045c08b084f016c177840703b2072c0a3823b17623b22045c7ad0371016e74091f1287a395c061802b07120114203805b0ff620148f886131dee19dc045425980c20f42045d411018600ac1c48ef31d7e1e9c0328eff0116340c12c8ecc87831e7c0e5919686a316d412e83c128ad017e02f8e56856f121c699405f80be0e24768821b072e0e4c77982b7017e006c21386f1064608f215bced100be0adc77983510712086c1cc8f2086a3) (q (ReplayFast.packedGroup 6 0xabe5b18b5906122d5a059c3fb0d4a02cc159801d055e46c4a3985c306f61d9405e8219234a139475b8e6d100a1d943b885790d96454423c820c89cb1a9405982af05661d643b283fb003a51cc1bd80bd0d7a24440a58e6b236246941be84798512093c07195ef2b350fee05980bd241d02ce2e186a5043211e40594121847a0a34b7b40b387f6333435294510ee202cc072919b054e007400785c304321b2c73583d909ca04849e183eb0e71139658a86ef0b2e11642388bb687f71a941bb85c304321a32059c6a5056202cc1bb832f0b861a94a2887710eca1d6410c83fb09ca0a6c0df903f0cd216a431984b508a913962e186a5043211e671786091cf50fee1bb83fa81670ddc2e180b307f70b7c17482e709c902ce10c86a50b861d643b280b306ee0a6c7178ca708f102ce0df80b286f7026405ec6a507f60de4159945907f60de405e92330d4a0acc00e82af28e61dc4a1087650eb20dec6a281c92282333448882e9050e0a6c23cc23d0c12033205ec3fb0d4a0de415982af002e00743b2875906f602f41718911139a11e42af86cf1a1d157e3528219296511e613f84792dad02f635283fb06f20abc159811f002e00743b2837b0abe2ddc2f28ccd05ea139413e96d7105e02f22f2c3fb06f21a94159801d055e047c2af8b770ba2086436792808ba309dc127455f87f60de4a3986a50ee235140e482b304320abc08f801d06f6154436784e50f524a04127828d2e1513963528219199a0bd47178d0887f71b3c1fd44798cce02f21fdc3fb0f9e154c2e8940d0aa60fec3e785d128e651ec3528219260a2dc4717973d047639ea1fdc5530d961a94982855f08f206ac8b694730972041c98491a511da3c5c0d58107261223b48b1882d12ba4c1410c82350476179498481ab0aa20a6c12485a907ea0fec272960710c923b66298ea88bcb086469c85e51d1a16a22afc6a503fa2c5c98382b288f34c142a886a5043211e49848b170ba2469c0078037053651ec13a82490b520ac4914823b2ad6455c1f68bb688f31a946ac40298ec21d5c2df8029081622f4a8a434f8036157c14d40298b7e01843b7876d005206ac260834f08f21b2c325946122c6515472b88ed1dd6327a1a7c0290ede1db40fd81ab0036081c25c916b08f20184365855114ae397c1a784e907e606ba1a7c0e90ede1acca2a8cb9196e32c465a8b6f0f8207c472389188053018434f876f04d61db43658a530322061c01b834f018e239c0148c691aee1bba1a7ca53006e2664a1380610d3e1dbc13585bf0aa20d3a529ca53052a294c4cc94270f520d4c00d806108f21b4c36586b30aa2398467180a72ade0c2461b4e61a84e0d4c4cf4a5380c216fca30876f0eda51ec77d84790d3e1d843658a530536343c8828229248a2df48584a538aa207f41db87871d965d1c8ab49998d3e1ea43b7826b0eda506c7b783e30c4a177c25c8a53035513960818bda88f3018434f876f04d616fc3b686cb0aa2518423c85df07c626642728e5f01c60fe41f9848e9cbf06ac13595ae9caf5d1ca97829b1c564412728c0c711f913963d4876f04d61a7c2ef83e30eda1b2c4cc855100c21d3427284c11df620e407183f311fa2eda272c26b0aa2038c26f84e507e61314889808f0b0d26663b7876d1aa111e60308a570d3e16fc03094610ede1db423c801b0206157c77d8d0f248911e603085bf0d9635dca3087a90ede1db42a88e51133200dc0488efb08f22eda4ccc7a900c216fca3086cb0aa21db43b78d771ca2266414a809715ce2eda4ccc6cb0aa2266411d942b064526663d480610b7e1a7c3658d770ede1db42a88e5713320a6c8c38bb6933308dc2a889991535395e135823d1cae07ec04780c7260e009c9db80549caf0a6c05980969ca31a7c13581ab22c65cb425c8107222639947e086ee9c9f0a640dd8e2e9c9b38bc14d466984d219a475b42d984f255220b3c16705b1069e0b381a692cb059c4b2496f82ce25ba716c16726a126860b389a09c4b059c9f841c382ce070a3f9c1670fe524c60b3893091cb059c4724ccd8eca1d6420545a79d52546a1cac3950b4e12242458ccc8e2b01142e587149c471a2447692e095ab2b2c56b8ac915aa4e949d04de98f2e1f3c7b049db896e488429644ad853206ec3888689095a190c75544ad895a1c4424f829903763aaca2c8625013224ec31386e3257a1f546c68297245e4f5495e8abd13b63dfc54dc43b091d276eb3f883908e228744ed44ad8e220a640dd8eab095a189404c93d50b7e12ec21e849f0dc21b7c36e829903762a644f14711895a37a4361c7d50e1620fc38885bf053206ec3618e2f153537a625685bf0faa1c2c47cc83f0c9d12b63ea829903761a246f488f91d962374b26893b1bca59fc2564de98d1256f43448683053222f436e86e1013251646f4967f012e00dcaa84de981321c6cba393d513c50cf619e8aaa9bc716ec39485a88beb17d43cc8de29bcf3a7c2d1801311d9378e3cb881c84b309644a44de18fae27fa2e7c2b511f10f3601983cc85b31fcc47282d90b9d374e05888fd26812eb61288bad0f6a165c2cf811b26d930b66168d1c9b7b4afc23b4db7a22a22f26d9d583238135ce00580152411351e6a78af9090a351a6a8c1031b5d1b2630789bd0d9134b6046947c875319f41d44c498f8a31245ff4d258ede) (ReplayFast.packedGroup 6 0xc845fb8b5d18124aec1b093aa8b37082c14c8abb0b361224617459b8242129c61d8667184e082c62289950c1e29dc31a8bf71a0a311ca228f5f06d2166c24f924d187e1e842998bab26b504862538c3b0cce0a6455d820b188a04841908b5d09ea122461e964b185d048662288a30b6a1f54105871d245e1b8461e84f1185e4c7c09044a785322aec241820b988a310425382991576082c61786c908fe30ea364c6c9188e082c61782991576549c5ae87d7240e58d461387bf0b6a46fc1fe8fe11826583c446c4bb1dd51b262a6932e84172654997820b0d92190c322868321f61fb2105cbf70416311a253cc411cd631146209207188e595c446952716ba481c61381ef094e58d2446cc43111a311a476c8ed23d23102476c2970f2b23b462145938c764ba2105c74f187a0a642c0932f0fb62aec0f1820b0a66150c6138c3f07161efc1b48cd50e4a1c7c43b88790c6a242cae086b30b6a164ca3586530f2a31123a7c90118860a64a70932f1576309c299854319aa1efc1b48c3f10f21c94485874f0d66507c6229231181124065448c3b1232309c432890116b924665448c3b13ce121455d49018c7607bc1b4848515764cdc253c5330a861c7c61f41cb8f76129c48981cb0dfe24a43c795ce894f1eec4808927094d23ce61783c309123102432c86500362aec1e18c4111e624462468c4291e753a45bf94fb18824afc00d8abb023a120c9528c3a90cb006c55d83eb10ca30ea1e1d4fb1886006c55d88f315120f0a479c01b14fd23b600d94c8911b18ec5fb486588ba02fc53f848329f63102417cdcd1b8a2314617482d8fa24a1a3bdc2c7080e001c80082351ff50cde666833712591c4e3cd87a9107e4b82346c29903763792309c4c30d565c4a177c2ef16d918465bb84e10989181e5ed957b297636d22dac5b50c0e184c389460988ee075c27645b58ef618442da86130e9a1f6c8e7868d0d122de414b823b0c1239ac1c38ec3137227723bdcb790c0e184c3bd4805ae3e36f23c8c4bd09821dd23bdd1cb07fd13f6a0a8c7909e213f47024713a3962de2346c6070c26467c5bc466982663f42111c223150e2d1c29b8b4c848b105412245d3891214d22afc9671e5211e655d974916611036b2b939d13e10fee17681e086f7469454991a88677081456142cf9a461e42070c5b7236d033e16c87a5003a17445ca40b781de0d8c8284069852a1b2c00d832305c2033c03482e3225e02dc11d8299017e02cc5af926b01c2201c77592b31f0601140d1d06f20fd038600d86cb0646033c06480c705c21a946188563264a55cc17c829d0d662fdc6488c6d06c60b3a067c01b0d960c8c17180b704760a6405986a50432033c3b687610b7e1d5c3898c9d251e102c736843b1e0e50aca2a840c819f0a2c05b823b0d4a086406786310d9e5a6c992843d091d033e0599095019e51c43988243068d033e365801b06460be4059829d0d66036415381a3264a55cc7c382ce816f02cc35280cf0f9a1c2c05b82b101c2007419d40cf8b86006c05986a5064612d425d84c105c202dc8d283c70f2e1d840678bdb233e0372067c01b07aa038c067806901bb581c60740698192031c03488e6819f33fc06480c722fe30c205bc6cb253e0b841718299016612d425d84c1051646945af8b670ef61cc49ca8f0511ce3e2467f40b38d4a08643b787650ee251441fd86cf0d9602dc1d380b300364a3c191823b05c60b846668e6d0abe10f425a91a51f1213945b240b3816e08d436787710eca1dbc352821901662f94ace8ca704763e747178f20816f0fec3b880dd17ca56741978377019e0dec66686ed016d0dee067877101ba56741bb86cf0d4a08641bd40b78f520ba4066829b252a40fc05b833e819f03743b88be52b3a0a9c1bb832f06f21b2c1fd86a528a21d943b7801b0cd2033c8cd84b90ba60bac47389b908f1174e3b880dd2b3a1dbc3b283fb0d9e1b2c1bc832f06ee2f9415386a50cd2033c954828b053208646668b751cda174c21e46699c564f82067c01b019e2234947801b0e721a3206ec4b50cd2469435294510ee2466c3b780b3052a130436583fb0eca0864b9d8ba3100a0acc1be80dd150a4832402c295251e006c1bc832f0d1a1ce49e2844f17b21e7607190b08e73038caf7468da51e006c47789bf14364482334c6a528a21dc425a919b0ede02cc14a8765251e006c36591a3281a2df4473832506f20cbcaf989bf1f9a409c89389332201179617382e104790fee3b8876f0eb250041fd455f8d4a0cbc9e5801d11e5139647395ee87f71a941fd82b1002e50341bb87710eca1dbc3ac8be501660a6400d8a03064608f414596f687f71b3c2728ccd05d20b8c3b783fb01660a64501823c87f7139466687650eb20ba417183fb04791396367876f09ca02cc3b886a5043238bc75b89212b3913963b282950abe13943b8928f00362f6c14c8a030d4a51443b782190d9e39b42f2823d05ce0a0c47395ef11de42c22f2c765052a13943b8928f00362f6c14c8a030d4a51443b782e111ce17941bc94732419179614c94332bde3f94206455f89ca1a9410c95790d9e39b2272d1a50d4a0394a6987650eb23d1446386ed199a08643b787710d9e3e744068e6d05364a3c2474479abe637745fb43fb96f21e72167cbf716de31b464880ef29e20b3a1bdcf9d1c99)))) (q (q (ReplayFast.packedGroup 6 0x23ce121852c88ab14b429587a300e2229c22a48ed811e36145bb48e9855a5bac15847a588160ccc3d24095818e01ac04a433d867a3b0a473ce19091a3852463ca85032a321a457cdc5185e14e46e6486f85924172432c0610c95214e5968dc30912380241bc389047920ce1b69382858b437c16284668fe717bc46384388bbf08f414587e685c71dbc73b8fe3180d0a4e5aa87f3087610f441980610fe610ec5aa843d10664cbc2c081c90d061f6c474828d07a20fa43f3823d0fe610ec457920716aa10f441994fb265e16040e486830fb623a414683d107d21f9ca2294630bbe07fc04c81c7038a0e1c4ea8c0305263dfc20286ed06450a4e21e84bd20a2453c33b843b002e5ac425d84af05c61bc44518c7f106e432c86385af1f520a4c8604837a27643e489b903117c63f5a171c7a118ea0b8c5559717218520ceaf388af240e0a6c41b883323765b0c2bc48378c9a1f443b68578906722bc4a4918903761fcc0b287d72e0e5a34ade88c70c4e5cca40bc29b046e19b23f9c7f30af21fcc94f86890c2a1ee23f9c6892d851f9e93284df084d1ee63268795ad961dcc0b241b5836a06f47d646178b6a185a2e7c2990b9d1e3e09880a68b9f173c3264785ab7e597424295a08e9f16d414d46c983a25b6235bc7d524b9183e42989308bd739ac326459ba8c20184a3144a7865e0b0223ac2892ded10766618386878751149c5438f81323ef41c396e720050c463848b751bc500ce019802f1f1d0c169038bb6842b00e403880530bc608547ac80971ca2441c0648b8505163c7a0f6c1f303da2daa169c2fb16d10a4614885b505a50a4614882f90d961c6c15b861505210b4e14886cb05f21c6a15bc2910d961f3417c952f0aa21c6437188cb056e2e6a165c18d0122023c6c288e685230be4a9789b882b707ec983826b2a12056c0d5420b8f9a1b2c51982b50ee9076e74a96010e99059e0a9824105a504860048b6f174e1efc3e5863b06e64a5c0428aa51eee21e44228263047e242c39f812127de1c7c1c38ba10fd62f2209ec085070e40d2090c5330a764cdc5e541118a864cba087ccb11c0e28a46ff410da3e6335207cc061258a034e2da80c580c239ea060c299052e2c3a004c009187a034c0628c2701f231040608c43091a076c3078aba8183031461380c101a6002461e86d501f231040fb84f31c921f148ee887b12261c142f386b310b614cc604913f188e01846d940f98182031461380d30f8a03e45ae801b157607cc1d28879121615f46238c092cae1aecb3585330a86570461f40f981a61f140608009187a1b540f784fb027a0e94617887b116e244ca5e8a5b0e09031606080d3001230f44768b5d09f62fdc0628297188603e4609830f10de311c326863b224903e606988ed16ba0a5455d81ed1812002461e829718861f040628bf709f62644437891f124e311c29986bb06de3f9a062cc410b360a42060c0d301822d741858c088183082c0698309181100260908c2f00120206620848905960a6455d400986221f6c0888c130dda0a6455d8121185e034c1828c2707862d7423f8c3b0cce102c390830d0f8a07bc1d2887f0a06031443d881b2b4a00c49c3810f021a06dc060891310ee0e2c4c98997051a2fdc600808100121f9c41b81670f1e197432f87050e0217ac41986b701f1059e424816712450c461828c2701a60f0c5ae830d0f8a07bc1d2887b1226048461785030222304c37689951886122c5178abb17ea1acc10480b1071252249f091a91e2e11d411b8b95004e00e47e54305824230bc9038c41090e0a4614b8c42841723b46134111824204445ae801b11e62aea088cc2f01a60c140888c430a061b5c2f692d7123622042d08c270b4a0a5455d411181a604441c78299157625540f6841d102e0a74424820b0f0a1f143dc8c27188e0a446008bf7014209c43f9823f048205449428c1c8417034c14c8abb0a063f84188412181a6048455d820b1882129c613886516ba0c34280963d091a21ec2418c43122630ec3648c1314a2179c3a746c987d6471c0eb86c88e9f048455d820b1882120cb218c3a894f0a5c25346c98dda46e2277cffb20fe097c83a44a79886082c62081212991082e735820a82430a64090879b1e5a2534992820b988e1d3c5fb412181a60a6462187c100362d7494f8c41078a25342808295184e58f443d8c091322580460940d3841613bc2538b5d09fe30bc3ca8c4509ea30f437080d3024215a430a83892a460fac4a644ef8d922aec277860f80362d72277c0d305f20484621820b0ad231143078c270b42121c43d8c2f129a22dc18b8615182610ec1ed83eb1201034e0908c430416034c24684ef1575034e2538b5d0242310c1058487185e15a4622899509ea30f4069894d2026592a277c60f184e129c5ae81211886082c2778c13060216842438c2f10f622dc2b48c45129a185495e843b1e5a0f6c480d2d318791e5655d86c98416048448844ef89de183e10581211886166e14a94c889df166c62281211886082c2b4894d091a0b2c6178abb0dc6185414592bd25fe10f41a984ef17ee3d6431883872039166e1058569094e2d7409084f509fe30f461796011299129e105879502430a5c1058299157607d46228c27094e30ec33381210b360be48ee848910f621e4617881b108a592c53b8c3d0c6a) (q (ReplayFast.packedGroup 6 0x1314072814b047a127c14685e517b6181c270955d16ee0e1a2f2d3e9093e528485840e5932e01c414c8e9d26160e5c2da84c50d462654ac193e9101a0a5c775932f070e065414682350c623d8407295870bca228c568955d1e8a4d1a4cccbc3177a2e945dc80ed1781265e14c930b072e01c474e84cc932b01c4b3b8a7d132a0a6403081bb1ebe4cea4cac6250c9616546bb8a7d2cee01c499d48658c4a2194327407980f20782484c40b245e242438c49938d8a39b4223405ba7c2016c3c1478180360a640538a37061a0a54ab7469d8d3a1e046fc847f166526468ab946513c50eee1dd808b0902355a4c6c489090e232e4c68cb6918b0efcba348ad8f7e3874ae0489b9dc649fa1f3c0e90a6605d41f3485788e62f5423b482f8392599a3f2c56b1b8d1e567618aee8ecf12d426085c104d62d940e686cb095a0f447af94631c7224423adc56b21211c96ae390948e4709ac8cc806f030e064475480271e8609dc2074713a11e469cb0347059ea61c6c628446588ca3d3a379d0c70dd3124c876463f8036486cb5c9156800f10bc0034465911e200431f4227844e1192348c5d70c2d1a0641c96d1153106d637481b5248207243e981bb0c2a180c0b286810c422e8a340c8390c4a378a0daca6d0fa606ec0da869100261a02348c5b903761a42372c2950dc91ba690d8bb68dcb08d43728bb68d3706ac7c880088c8b56ecb244587803606ec46683e88abf17048e5451b80363432287c3a71ec10b56ba78e4a857f146c0dd97470b820f447af84b71c72193499782bf138a0a5c909965721890afe28d9747096e13042c380ff03765d1c2e0864d052e0f447af8e39265e3d8ca3188bd16423d8455e89f1218a157c16a8fd5057e42fc28794828b0f146cba385c1037602643268f5f1ec6161c0818711052e0c8c17288bc8a370a6428d83888bb30f743b985d9052e1ba22ecc1b50c861db438d8b7d01ad06d606b829107ba190c3b987670eda16e471185b50e26477ca30898913fe22640da8ec30bb21ba46998bf11fa506d63b38e230eda1d6c2da89ff23be17bc3b9826b131216e41ee8a9901ae190c0da86e91a65190e3b9826b0eb61a6c32286431b6d1a6e1ee87730eda1a6c0b2854d22ad1a6e3b3875b0eda3b9438986bc8bd300747ef82b28b271a0c69b458ba75e37b21eec75b0ada1dcc3b3876d07ba035c3f891850d7a006c69982991736153424388ca8ab75a6c24743dd8036035c3b987f11371035e1ee80d70eda1c6c2a9855b0b163ef404c90251b95162e2ad876d07ba1c6c85880d7003615347df455b8eda0f7438d80610ee615b40b243dd8d120f722a3c1f7139e30a21eec3dd0ada0f743ca861507bb1d9c3ad85ef0b72185c3b6854d0a8e46144ff8aa720aa11c424740d78ece1d6c20380d707ba16e449443dd8a9a101c2ad8fcb095e252411e971b07b9156e203848f0823199c06940d78ab61d9c3ad85ef0ee61db42a6841101ae3b0c344877e8823151c3b3876d216246144ff8407154e10422adc76d0e3514e600d8bb48a0743f4b71959a899f00ac2d6842d1acd12967ab8a44831306240c981e081d74f1c0754469806a4f42075c469037639ac9579207232e15ec3cc8797096213ac25291a5039e133c0758c032b0e0d12267c34b01d715ec25891970f3248ac8d287b7240e4abc23486b30b0239ac2fa8a89099e00245be8461132259cc0758e191bfa121459b44698af6279c00d84bf255e11a223ec18318d9074e0e98b6e88d311a417c89b90c2a3d72234c5331cd6595c00486b30bea118423e80ef08d111f667e8d2129823462234c38720a111865d38bd115162f22152cba717a223145e440eb861a2ffc43c890b0de20dac075853908c227f2075c5f501d6371454496a90bea382c1b5830d17fe21e448593370a660a947f38cb2854b17d435d8d1881d717d4705836b061a2ffc43d89130f8a1bc4281848b145e2cbc07593370a66528a075c5f5099e481c73585191322382c1868bff10f6244c433887703ca05b407480eb054a125423481270dda11f44ef91b9105e140c24585ed165e1c1499b87890a66164c659447d8bea133c9038e6b13220c340f28485165e4cdc257847d0c7632ca23ec65908fa57b49948dc488d3382c5278a4b0d721ad435d830d0716264c6a58dc529861b5c5448df50cb223943a0869b0e4657b442b85e90b150a962fa8a4d1c161aec359830d0716481c7358519099e4694a5284c91326352c6e294c30dae2a2414983f307e20f4c1ea829d1bea121432c8b2f11ca38946bc8741054a342c960911f0fca2892230c4cf240e39ac28c85f513221ad41868bff10f2242c43f8875104e21dc1c581e502aa56dcaed92b113921c949c0849501d601fc8d2849d115a226c98c8461025a1bcc2ad846911c91186359830d08ba42c42308463144a26846a349939c1628246a5499182da368c70d95a71eee21fc43c882710ea242c70689ab0a72576cadb89fd0e4a03ac34991811cd117d62a185f492ab165c2c78616926707e408193e2925317bc30b44f197be13c45f449278f8a1efc72245299a86362212ec25d20b9148e22c85230a4e14a45ce4921825e04c4890491b923637045da80091b8a362458d8dc31b9a028cb36491b870211fc6f94919a12a0d1c6018fd915a924460d589c5212124064a495e708e1) (ReplayFast.packedGroup 6 0x2c7a081bd0b7a043c04f879b0faa123c8ab81572b8a229ca8693fe82af052c247915704865714b4d88a70bae492c46189772be60974272813308562ed204fc12d027600440de85bd02ae12d4362848f132639b404f862d062218142eb8161914e455a04fce6d013e1a020abc161025a06f40a5871913fe1b8c0ab4161825a0a542da9156825b043c917871b0b86130425a93ed07b212ec005800d001e0044096816102ef360c3ec84750479058638d86cb02961acc91781610f321f540bb8611234a5a1c0bd8b3b03560bcc9e5840882f7002473f850482ef052c858904f2d0e3cfc40e89e9138a0024b2b8fcd124211820b0d2bd245e1c7435e86e102af1844b4390b0825b1c6c25d84c102964fb49ea8d812d9200243088e7f02ed043e096868902f6058438d815702f604b414c86830d1219dc19481611a0a3d7c14984c10b82518c1e88a5d095a1bc408784bb096a1d9c71c8cff1c762444a4b416182f604b434585c102c21c2c36188f882c304b40bd84ad021e0a640ab867706521a2c34186890b8223747b192891992583c3d8862702c223545558aeb18da33dc69081df06ba5a120bdc211025a0a3414b810f0532055c33b83290d161a0c34485c102f60f5412c87b104020f0c327883f0c460a4c7af944528c6099c63a86a7231650241f984c721fa0734b1b81970aaa51548c689f10755099e41f8fe3062a1bb45558b831a2e2bac68f8cfd14e2346a108c12d02ae08440bd83c2842304b41468297021e055c34586890b8205ec12c864f052620fc100823d1e621f9c17483e922b649e44dc9383216108060ab856f0259058eba98b34821f04b40ab816f0b824d5c45e886506961a2c34186890c6a0a5c1009463288a0a4c0b188a30dc23d841c3829d0656330c4e08611047a24b46038533021e367c6ce8da528761ef2087c39d021e21ec43393671aa61c7c6a5416382ae0a4c09682011ebe51142e0864f28c60a5c0b79357117a1a2c34481630dde084413380e30afd099e7f1850e84230c5411e416382ae04b40b78689047a08040ab8293025a0a5ca2285c110ca19dc1949357117a1bb41ea8f5f0d121ec490f843b0d4e0fcc8c58163098e25d42aa420180c204b20b7c5c126ae22f43448297051a01842e09463087617049ab8f3105d23d820abc157025a19dc19485c12396052c1ec800b0d161a0c3448299052e0a340698259047a51147af890f04663cd422f8fdd15322644957932f0a86246a0abc5c1233e472c096868b0d060a640ab816f052e0a3406982590c9e188c1008267095e327c1c78a972872237c9aa4201840233fc9978c9f0eb6371a100c69b085633fa0b7c5c107b2003447a812c82af17042cd85c107b2003c9ab812d117a0184590850e825b17040969515129208440b785c1025a19346bb82110b9e130410083bf058a08ec0ab42c593121704a8a864d025a35dc10885cf098208045a283bf08c60b8c3779139007625240dd86492a5e475c35f82c5046e0bc2324c1bb05364e4c54680d92e850b8e09686e482af1da43259515131206ec11a81571a1e3c840e88ebb05c5173e149812d037617044a489890c92173a372c293131217044a481bb0c9350245db45cf93121704a8a864d0b9e2d146bb83bf025a1dbc23186ef052625240dd9151058a10c486a42c5877e04b43268d770b8254543b78b4508c60a4c07189890dde08440dd8f63129210ec32490b105221e0414d8f210dca4d6c1624781a3fa4a52324c15705a9173e149821112921704a8a8d771312193409681bb040200a400480990a0a2edca048e3b0d96038a100c20102c908462e095151aee193409683bf0eda1fb410887b908c718544a586e102ae0b5421d42119cd6455a0b7c69d27ce455a096c5c10c96188c4a4951506a64c8c145829500360efc99289c10c920f74108956f014e2d941c585cf2162413c5c5812d02623f247e6856b1bee384466f8463296e090443f8d7b03864c240b780088b9f1e041808307234233aa108c4c10422173c12142118b8208448e54649a6464c944a485c12a2a0d4c14a801b05f20e240348b5f00521dbc260870b0c921b4c0048f8720a2249e35989c12ade029c51b80ef26f2392241bc06f2abd203600e806f151903e614c81bb01f11f96a988bed06122e323d8c4bd057d19c6181848d0ce11eb6a4d953117120c245f546e79f361b9c78746718ce234ec68082ff1b7519c65078a0c8cdf45c495089268c232a3c3d687b08c0f2d8c1838c2a8bf30aec7ff44478fae182c22382bc8bcb1b7c2fc96108b2b1a4c268849c898b05040a181e0806700cc7d5802b200901e6900802700f220e2204d5ef1185087ea6c866b0cde11420b3c671070d03962e186a51c9d00c6802803120a5037e424886d02cd013e0d0819503360394204821f00720e5c8cf8f4127da231c0638595098e20dc02780df2a1110260d0933d052a455a10fc19b01ca01c4262801b043e102495f814b02320a6c11a84031492571c14344c5834206540c5819b098a557430889f2898b068499e80e5132a571c7d684c50bca181c4d48d3321621f9489346078d965ab22f2c1a104761794afb94008bcb068499e819506fe455c2478389018e229c3d189a2898b4cf49af8323093f1d3485840e585324c2c997839700e23a744ca85b51dd64fa4ac18297101a))) (q (ReplayFast.packedGroup 6 0x4ac45e4852d079212541e984d92652035c5e88ba71eee2f3c5e386d510f6244ca929716810709cc5da92af0012481c0c082f1178a2a245e38aa501ae2f445d38f7710fe21d4413836b0f9614cc2a18bc9054a11844e481550a3a1c7caed84970d76020c98c881501ed0606957800901ae2f449038ba706d63ddc0518bcd017e4cdc0c0854317910bc622e80a32d89096606b825917a109ce0518bcd09162a9414a8ba704e64abc004427381462f342458aa50fde2f3c10480d717a23ddc1b5818109362f2206bc0a3179a035c5da827309164c94552427381ae06e65da816b81462f342438bca81af39ac05195e301ae06e4051816b01c60bc4053416b81ae09cc4dc816a85e30bc47968b552a2905ae06b81b902d642c20dcce6b0d9609cc5c181b906462f2c1398ba70d662f3c4828bc70dda049c0518bcd090e2ed48dc80a683732f2c1398bcf01462f342438bb5174e1acc5c18905178e2dbc1b093a110ee21b417981b900520a6c05e974b27322e4c5d0929926ee2f22179cbcb04e62f3c0518bcd090e2ed45d386b3170624145e389710d8e1b3c1798a572812029a179c273174e2e0c4dc8b6f06c242ac13989b900122e9c3598b83179e24145e380a3179a02cc8d48b930dae312433e90b685e33cb4b1f83eb0f5225b43358ee9295d09ce051829506a906e613981b90e620de49ce82072c2d09ce1398b830d6615445e580a301ae2f3c4b88905178e1b1c36780a705c70fac8fa41b9837209ce14a8ba683730a442a88bcb23ba21e44228ba101462e0c1a680a703f62e84901807f16de0a2c5bd824104c1035e13980d703722e82139c6cb04e60e244a5427383722e8439880090f9a028c5e68aa50d9609cc14987e30eea3b845e48533174e2dbc0aa87c92b0109ce05195e281af1cc414883790d963c6c8fc810f2e8e035a0dcc97104e61b2c2a98a3303725002139c6cb04e606e60dc894a84e725c41398bcb01462f344ec82e3174e123414a8aa485c70c941cd837c84e71f344b882930d961534519877484cf4e6414c80bd29f106e6087974681470a5c05189b911461842051c0a3179616d414c8aa509062f1433380c512e216d413380a317962e9c0dc885b0a660a645528483178a4eec51f8273058b5d1c858427382be478c98f810f07aa0f4cac19111295627e4225845729d906e60518bcb04ce16d414c81b901c655dc4c283eb021e10ca0dcc2670b6a25c46f28273037226f436f963884e725c413380a317962e9c8ee8de517a215ac3ea88791216099c5d385b50d1e18d4087974716de1c6c1b486b30ea5099e0518bcb05322a942448bb484b30da45b740a38b6a028c5e288cf052616d40518bc5119e043c7758bb481470a64552847f05322a945d381f304ce2f3c139805305f2215443b8849021e028c22e87c50b6a19dc5b7828d25d62dec12c800901321a6411f83d7010a450c74d970927d509ce2da8273087a2ed2139c29908fe2a92133c2730b6a25c413387db0d1e198c33290e884e716d44b882930d6d099e5da8215821e16d4775421186ce021413241df8c762dba0b0d09f1b95014e04f805302c2084410a81df0e9909665528b7b11fe2f1210ad0b1042216d414b8053013e10ec7f294a0842305842da829700a6027c108879926e210ec27e90b108763f948d7421180a6077c0b0810f0b6a07b68df881882c30a643ed96cd29f607b40b085b5052e19dc194810f0fb61a3c975901f070d07b62da810f119e0a5c1468677013e2dbc65c8caf1196324463181ed01460c3442a866110ee2124a5a827282c30a5c04f810f1372299a029c21102c2084414c85b500a508462da810f051a0804467932f095e109a100c5b50479077e2da843a82c3027c087848f0cce058423b85b5052e4fa4304927909fa15fa0b0c09f0b6a0a5c11e828d0fea12dc0a581578e9a15fa029c161047a0a5c146810f2b0606ec04f843b00a6178c7988157137242c407192d529fa4ea44f783d307aa38bc2d48e8d0c660854af9415782c20a3411e843b1e62014c14b810f2b064fa40959221029658a408d92d10076169c25b809909d60a74213965b097a276c2c387cf00f60e1c0ab891882c306ec04f810f22ae2edc9cb843b07da0fac0b080e302c6524c910814b07a64b6c25e87c1091a03a426095cd00120f2483281e71c1219f4964815511ce1df474783af1ee22f9cab280c31f9d058604f93972162077cae682ff061205848eb938917cd077e858809f272e578c18595cc832f578c9cb830d2712306a0bdd2c51cf505de4bb95f3025e09720b0caf91a9a12346a7409f821e058495e968f0e3613040a5817b013e5b1caf1409f82f606ec0b0871b0982052c04f843b021e4af4b4784b5245e08f4029819702ee18446c095cd13760c1c9c44197821e4af4b47871b098248bc04f90b1209e19a40988fcf0cfa0f5453284bb2c6a39cc9168fcc82f7058404f817b052a10ec38d84c1096a4af4917823d0516109c79883530162468410a95c526822abcb2b84bb1e6e3cf434d417b8fde058438d84c10296027c21d810f257a5a3c91780a706a602c41f68295047a0a2c10a86c114ea2dbcae291a1155e42520b0c615013d055e4e292db286904b60b0848e813f04b409d800b013e58d43f793c7095e12ec0e48499230a4ffc23b85b50d39027e096813b0022) (q (ReplayFast.packedGroup 6 0x6740cd92e5081208ec0ad930704d6040c078843b087a287426084b707a60ae4038806f0a0619145db828d01f2107c21382bf0646423c79780e281e300dc0c88187033a066c97284090476056c983826b020603a4078911300d601c420a915681e309ac04680f11a5e480410f8d3881e32c7440482cf01f2257c1b08f5b083e0c8c40f942b1e8a373c0788998883f1f5425694eb28d5056e983826b0206056c7b2808d1a72215c54d441587d2123a204c23b061e066c14b8191033a4c1c972826b020600dc2048a1d011e01c43c3906322ae09ac74483048813066c0c8819d260e09ac01b843b052a10243fe80711276444a204c295052e4b9458e43e79cc60c8a1ecc4f327823e4c61943d1803606ec6b943c983a6284415d902085eb1b9c17a43bf8b3e35a45ba43ab883e3d9a1d1c34b273a32021c0ccb7159e122c64f435d8926431a090c26b02410d5603f83e686571a246f34329824a5ac218fc5af10210c6613a8cf286230034406426786f2099a018d425006101ce03985d0861302cc75940bd805202f20f2c1e50f950c060e288d28033005c00c42f385fa028a178cb730b51095e0e2825685d7065467a42e981d23cca16bc01f15710b1e14c859c8573064445242b78ede0c7a152c00b17dd0a3e1a58a0684e7445c3d54259880e1aba0d3c2171979048e2538ec2823f363417487a481db0aec163904c81830bac0f040b1a0be42a415c82c0809f162c593403f8ad2030414c803f0a720a54ae9804f060e341a027c0c1053215a4299804f01da00fc0588c2f052a574c29c872f0ae215ac14c8dc9148221fc413887b1036341c51880ef01e24d0c6e1807f094223ca07fcc71216d00fe2b480c10532096405880090182006c14c8487179a013c07f8d4f0602591c0608299090e013c07680b1001203fc6a7801b179a15c42b5881b116e244c2bb801b05322f34216841529624b4c70b803f1c0503fe243829901fe4d2470140ff80360a642438bcd0ad21d443bf40ed8162030414c80ed090e3fa2076c0b12a5a30ba058c0c1053203fc2b4848f0036013c2b5853302be340c05888a70f463ca459c89f9092a03b409188c304e6121c7018d4f09b622ec440811f034e3862139c569091e030405888a70a66013c0af87a313f20a6407f88c31a0603b40918f29092a2ce400d856b1a82370c26d88bb1102047c6e681a78746096208fc5690a960adc8ee95d281ff15a4aef40b18ad2123c299804f018202c408f846b03f6057c046815b0896113414c80ff090e570c8898dd301da328c8bc850d17ae147c4fc89af0e76230c2918d7d19c209046c940ff8a6615a4247804f018202c408f85710ad628ac07f411f90721e8c95b40ff853237240fd815f011a0f6c2478d03089a112c2358dd301da14346e189f9023e1c846a0852325a61b6c66c88b9034d03b6a849340818315a4299915701f215a424791570376013c2b885730ad614cc06084891b9a14ec00480ed10a603fc13983db052e0be42b48d89074a21ec45b92d31a820a3c18c9346851f028c53883171b9509ce07f848f0376455c076815f0cce11dc4c88aa1039202e488981a504e60b5c388934684e7199c55085b52ac65a3c3ee934681ff123c0dd915701da014c07f8667051e11dc55081d701722254125c92b014503fe33380ff020e092c69740c1809e15a423c91570376123c29980ed0182014c0dd80ed1636092c139428f837603b4286820084e71e34066424b8a1a0332076c15f0cce272c2508b390a561e843cb844d08de444c1fb87331ba2131a060c569091e455c02780c11636199c42985b50ae615c458782f9074a21ec40d8b37037615ac29980ed01460e0414792bb2d1e0c5c074842d1ebe2b645758bfd214903b65878321166a03b457540c187360302027c569009e092c2e9829912cd013e139829504e60a6402784871c1614dc00481fb0ad2123c05885332ba60a2c4618ce1274e35f49848379211a48d2139c5690a6609ca027c5690ad614cc6e285370012013c139c0f922ad013e515804e84b30a54ae9404f80360a6415b848f0162013c858883908e6176c3358ba30711092e2b48535090e48b2027d45d03f60a64065942723ca02442cb85a31186423c476804e82030404af941df874e074e80085f9202106de63d82ff197106062658aea82fb2b6c17f8ac68273324c65c412195061b1ca5940f791b2235c40d8823027206dc0be40d781620fac95392a5086a3d64ae240a381462f3406b8bd10302048407b8bcb01462f3424080d717a2028c5e681df01ee028c5e295e301ee2f2c0e9823f03022e9c0fd825901624e8443c8845019601fc1328b6e83a7074c0fd824b01ee2f2c0518bcd0902480c5e2424b81462f3406b8bd103be03dc05180a700fe03dc0c089c1174e2f2c06b8bd101462f344b8827316f6123455281fb0122023c0588b6f06d2210c1258ba110f2158c4858d8523a22f243f5927703422ff2139c28b03a7028c07b95e2830303dc05182952bc503de95780090302035c051864d154a03dc5e68bd116de074c04c863b010a150c82141818fde06045e740f781ae2f449578533123e028c0908bcc81072f3c957800904e62ed406b8bd112e2481c5d38f7710f621fc45b887503020bc45e28a89178e020c2bc857b0f2e1e6c0e281c9107211dc21f83db07da) (ReplayFast.packedGroup 6 0x10ac858416382063b5a066c163046e006c11d814b098203348ab84bf2cd5058e1ff84c102c608dc1c2416387fe08ec1fb861523de12e4101814d0232475c93c92210c060a2400985b50206006c0dd85bb233218c491e84bf123e0cfc00488391cda1b1c4e28163216606dc6364163a1be524c0b1848d010a44a4821438587fe0fdc30a823b2442180c00985bb077e475c8b6801b03764b040818407025612fc48f86d1070a478c23486470346201c9ef92b288d30e14a3390c517ee323463343bf8d8e0ffc30a83f7040608ec92087d323ae47bc93c9221003606ec3ae8e91077e44e403e43f7803606ec2dd83f70c0608ec93c80130b6a0ffc23484bf0afa1b1c5d1895d102e492cb8544698476488400d83ff02060fdc3b287590bde11a430a85bb061239da234c1bb0e9e0df413c82491bc5110e36b832687ef0ffc0818387047616ec1ff86151d66488408183f70a661b448f189c50c2a16ec75982bf07ef0ffc30a83f7097e43121fbc23b2442040c2dd83c78da2300c3508344828b489c00d81bb028a339407343279ac60c9c42a43c3a11e3954b0343a1a11e5014b0343418132581a14fc26b0072112212dc67115c9085612d905083ab425c5be40db88d2414a069d63508de312a030c4990cee16d414b868b0d06043cba38215069601843b98cc11dd63b7c1bf816d239e15241e1941901a6036c683897d29024d2c85289e10fd2417a06dccc70925034e65381ac80c308540878499051a1a0c34582970b6a018406d8317053e126414b932f0682018410a80db06fe0e8414c810f2e8e034c14085b51dd60d2c11a86830d1606ec17c86350d6616fc39484a10e1624b422191cd0e42363c0ea891d07ee375a06dc499265e0d040308215021e5d1c06982350d061a2c14b897917b6036c24d83230f4a3cba1d0c49900c20854087828d0d061a2c14b85b5062e0e8414fc4c32b7a59e406d86ab287e0a7cb8943a189320a5c997834100c208541bf8299021e5d1c06982810b6a3bac1a582350d061a2c17c86350d661ca4250870b125a17948e68721092e07541fb88090742375a1a0c3410932085414c8b43095a043c341868b131e487c26643418932043c2da8eeb042a08d433b83410b7e0f1a1a0c03309b2402210ac4db09e21264087974701a60a3411a86830d160a5c2da82f91ebe5114250897d09fa0c8c25682152c4a3ea46838341108e00746c6850320050d06b12816d20060d04b7f81ab2a824c4c82890bb0ac614cc4f081ff2d010d061a093750a07500c26a9074842b085424c44fd862e0b4408784990b6a136ca228f5f094225f4278974701a608d434582970cee473c77596250e9a43e47eb93eb226d13c624c806109fa13c424c44fd8932043c2da912d021e5d1c24c829705320e3a278c2972cad139605c85591e19075611c891d03aa21c226dc0610931136683d8fb321c21e9c87241d589e2075472d44a189320a640dd8ad92715126626c84a12e8e12642e081bb0bd623145db89891aee579c7b189012e9e0ecc18e830f18e91366250974709321b92076c3eb01d9132e21084d4894f03c410f9194894317ac24c915689374bf41914499841617ac1c485bf14f6262452b855a892f323c656871f194911d61d8820c88df16f42188690882b1cb43958a791de106ce3e68bdd14dd057e2a891570376154c03081b281a711d40fc8683082a034ca328917109e26548e440d388de11d40af868303f24f8c4f980d31ebd105623a92af091d057e23a92af03f2073c0e8815f192e1052249d57f24f911d6030829708ea006c1c74475852e595c1c385b51fb511be344846f0abe3baa237c0610036040c14b838e88d7154c6a8432b861642c20dac64d00520262009c1b5065616d40da801311361c34384883f04d6180411d85bb1005004e2da8d250ede09ac00941b58b6a08ec30a820b1d5e49cc0da829b03763e742da823b0c2a082c7579273036a0a6c30185bb124a420c14980bb176d118e0bb80a2878f1dbc327862107871dbca1b83c283bf17f423b40ad83be400a055c1fb03a202ac0569113034907be0f7968310a90ce62c7859f0c4a5482174c1430419022e57a8d57090a022a163c62f0aad0adeb038c5d211d0ad63ec966884170ad4105843c856b0adc15a820b0532262453d8b5f058e177c21d42b78532148432642b58712082c21e8299129210ec991876d078e1dbc5b383530ede0a5414c8b5f13a21db45b3828b0fce1d5c496820700d20d0c014801b09820c8c7c38a1f20a238f4174894c841708ec9918339056a4c8c3b087570bde0adc3f8801b0ada0f1c01482990672477c13585b904161b1c5b8969b0da646542318b651f0a2532231d0511372249c0044339a6460ce43b087570bde0adc3f8856d078e3d2c1038243246e3e1c13585b90d8e1b2c1f1969b17b242aa19cc33926450ade15b932288c30a6400d845fa9421eb42438c1a88af006c14a8b7c887f0c7426b443384060c6c8f6442784765d021a4c6e10fb20c74a83418183020022160c3ad053502c605882c081db0d2423840b181da02c2204d1751a3d0d26af381bb13123c8c219433b8b9617c2167c15512c90afe299966a8573488493c833a812700e441b80930691087e00d8143028222d20d9c6cb238206cc6d9418788823a1a0adc1031db103c601b8191030e))))) (q (q (q (ReplayFast.packedGroup 6 0x42c40758435025a038a075c23b2162017c02693310b6a033423780e3096a39645db4083809a4cc40dd823b010642c402f80cd26561d32041c04d2662017c2da80cd032d01564ab896b13060fdc4b1404d80aa01341c3808280ab0154009804d0106017c00685b5019a08ec9038295075e04d407590b105020404aad898682030d2c04c810081d70a2402f85bb047603342da8295037605cc02a8603002603ac09a417380be0a249038013009a0034066849b1cf2094c4398738826b08ec14a81bb240e0154006805f019a10d425a81350f3a128402f8e78826b0f5473240558b6a017c44d404d80be16d444d805f0b76020c184800d046e013409a846f096a0f5425d84c116763c34a2780550376463a09ac04d0976017c25a846f255e020c00685b503163b2c22a82950516262c3f081d4809b020c02f85bb026a05cc0dd84350106017c2dd8309001a01340c4803d033106260c480512225066602f85bb184606ec9578083001a16d402f80cd047606643288d850f3a2df44d68886809b07440eb804d222600f4ab38f0c82e74abc02f85b5052a0a2c3f08173268207565b9927e82e7020c02f85bb026b06840cd8c22810704d40b98083001a16d402f823b077e226c1358435143a24aa0b9c08310e605cc135805f019a08ec2dd82371d6639e40ea4173810621cc0b942819c6e1d8a0b9c23b00be3e9c04180cd02e642ac858885f2b4e04c4280904f181a12fc99b919882e7017c11d90ab1806489493f4135801a020c9e284c1001a020c76584bb28f6017c2378a59046e533a041c173084e004c041805f019a08ec35985e701460a048588a671f4e31ec6488cb9026a110a140c0cd0106082602f89b882e7017c066823b002605cc1ff9607107606de09b80a282e7299c1ca416194ce4b52096c5d70c2e0fac5db40838512004c11d85b5052a481c02f80cd010604b4351927e825b08ec14a826b0b6a017c06685bb2246175c075c61707d639e4178408381c642c4b0383c080fb16d402f80cd0b762554a8b82a317b5003607582950b6a00342278304801b03ac14a800d00fa10d425a8083003e16ec27384c281d70034041801f00be033411d85bb01d608dc3ae86a503a903ae07580cd010616d402f844f17a503ae03e80cd001a10d425d808300be08ec903823708a62df2006c5b500be0034735889a801b16d402f889b00fa007400f800d0b76017c2da95171a5e3b8c11b8955010608ec07589290e620acc84b8457176d03ae06680830b6a017c3e9845e8107020c11d80cd1f4e01f400f801d001a16d409680eb086904b604192af1cd608ec03e90b1019a3e9c21592070b6a017c2dd86b30bce185c2ea812d092e2d6c5d28bc102c207a419393bd0daa2ee2096c4b9025905865ad8bbf17762e945e181e902c2104c44e899a82c34d145dd8ba5178605cc0ba88ac825b01f404194a5047603347d390b1003e007400685b500be06dc075843502c2028a075d0b1097613042bc9337209e1e6c0988d2f2d89020e041807d0b6a017c2dd80eb086a545c09640eb847616d47d390b1019a13043c7904e810708ec858807d003e0074006805f019a16ec697844f1cda1a8c27380e280fb017c066823b0b76175c30b80eb07d601f485880e30476017c03e8fa7019a42c400e800d01064abc0f1c1310212413a03ec05f0b76175c07580cd0476007c22782370b521a9484b807d16f903ae03e805f0b6a175c2dd8617002a033411d86b30bce25ec213828101d60eec0f190b081d7082407541e393a6007c00e800d2ade129460581e31a9a110c51b44a5803e007400a9509001228dc6a683f78dae3122140c05f0b6a00544bd842700fa033411d86b30bce022c8588fa7095a2cf42528b110502140419386d707ed12b685884ad209e04c4b6244ad803a003425f933d02110fde6ae8d55090a2bf203ec5b5052a01f418243b5897e413a178d2070b520bc435086a5075e45a412883b517221d8a1dac76307424acc09b84a480fb017c2da85d7052a0a249038237002616ec30b801f019a08ec22783eb0b521a9484b906300fa26dc3c380e307ee12b41ff407d80be16d42eb8289089e16ec30b83eb019a08ec00f82370b521a9484b9063076a027435080b5052a07141d681fd22d20b6404c807c876b007c00e8015001a378c1da80788987004c1ff82370b6a017c066823b0b76481c14480e3095b0f0c18482c1212e26dc83187872bdd1286250801307fe08dc02f80cd047616ec25685a90d4a425c26192070512094c76587388987017c0668b7c895b017c93a44a18b6a017c21a889a893716d402f80cd052a0f02229c5790af61e64acc43ff80be03341ff84a10b6a126c22944a1819a017c2da83c10937017c066829511dd0f0665b83c113da333c1858ac487ff0a2447743f7abe60e56ad990b080bf16d41ca87ef0c2a577c36286010c2a1c24386823b0b761e7c5ba969b00bd0e56250870d072a12fc2bc4395872a18541fb8b1c872b12841df86150026033411d920707fe0e5424d8498894308ec49583be88d311a44bb449b8936135c8ca909489370d2cb4f8101026e25da24cd08f2d3e57ba24bc23b0709124e4bb95ef08d304dcaf943ff8c021c24386823b042e2ec43cf43f785361804384870d047602ec3398908877f033405143859f4e256485841b78476) (q (ReplayFast.packedGroup 6 0x10ac06984bb218a011c069800d218e16b426090510b860164860863521863ea433e856b083242f407587f5233e09d41aa900281d73ea401690c721860ce483a40d3a19616cc02c90c1008e430c7d480d3218e09147a084bd01d65a148a7905108de04c437882e31ca62a8c1c48ec2848b034c86390cb008e18d486190c50efa1d0c2b58deb240e58d4b35823b2a7a42aa069d0cb008e18d42f38da70cfa034c25e90c50efa1d0c6f881491bdd034e2f380d280b3016425b905080b3011c8618fa901d212d486584af218a0164801842b0489016602c80d2848b18d4299874302ea1df40d58c3880b33d04023c245008e431c2d6840721863ea4b42867d00b242ac09b8a132ce9016602390c7048a400c7d484cf00b109160238245097612f40694245808e431c33e863521863ea486282450ad60f9414c93371c210f9626084b520a204c4051966b1b5e489c708853d001214ac9fe89f6848b431402390c70cfa18d48658f7d0efa1d0c70d946b1899034e86590c721863ea48288705000e016611a9074808f101c8618fa9086242f402380d3218a12f425d84af20a2432c860802d0262106434980d109a2127445988ab1002224c02c848307c903ae85e863521863ea480180eb095e1c9425e90c120a20344006813121962f84459859481d742f412290be81a7430c2b58533086218d400690cb0efa1d0c70a80d3265e4cdcb1a966b01d61e121aad09506a911569548b25272a4d92221c0370e4510d66988d2709062bca210c41324e242c2209c13b05322614b1f874e881342c4af9927087070e0c12843ff84062eb21fec32f2356033e19780ce87ef04ec8df43c382765a3a1c1c509070507b609d81ec878304ec96c43bf8afa0e1a1ddd4fb0aa90ed614c81bb203d0e560dd9111256e50c20bdc299037605ea19cc42f02623a1a184c5c306110cce09d864c83bf0aec6e341578b6a1f3c8df413b8d1204ec0ab843a8277018414c81bb02760ce4755868302ae123c199839508ee075c0ef9218872b055c341813b091e11dc14c806103760ce475590b10bfa0a5c4dc433982ae0a640dd8339091d04ee345868902ae465c0e491c7076a04ec1ca43b5a65e1a240ab83fd1fc90e56345806124224cbcb7283fd21610e4e0f381f318490e3e3d98b288667055c333904128c90c9e2cc82311a7905be087843c82af043c96181570a1a05ba0abc15702df0184344823c82af01843448a27051a1a2c0b78297053206ec2f183271e621fd42c985c10b7e3bac19984b30af2055c081838e86675894382416f851a05bc3448061047a143419987f482df1a2421e806102de08f21a0c28d1e610cceb31866709be2d141468327117a3cc47ee833326921cf2193c5e300c21a0c345828d07250c16272883885e727bc93242f188761f9c11e41bd852a0c120a4c6772d1e51ac51c94c482770184532813b0532123c90396350a9e0e3a09dc48f0fde1a7209ac4c1037a1c6a00ec3210042007430a8134803b007401d814a803b04ec1784017803606ec00e801702910bc638d84c102950b8e19084bd02950b860a981c2859314cc70d929108cd0aee01f924c856734b47d642af9f4e108485642a585c257f2151cbdb21610a06b2b815d13e1094e12389cc842f4f741bf420989fe216a0f1c23f04c9075600683888333006c4dc4197814603bc00441899b021b8c00693d882e72a0483f413589821c6a096c4bd0ef90396b4780e528d504061ee932281d715e4417857a819b006c0514083938e42da03ec31d0c2a4ce490d807d001a16d43ca407d801a0c7490d829500fa16d430a8aee80fb01f43ec831d076e071c04180cd26e9020e3ec83b7038e071471384d71ad6020c066c23712d1020e06c8d3d1b1a1ab4aad834680fb0c748ad405f9f320b247dd404da1420aec8724011980a0abc1858606801b004414a81bb00fa0134995823b019a017c2da804d002201f414a800d010604043b880ea8203481c92081c703924a945db4083a162481c071400d8022017c2da8237019a08ec006920701c6481c9f08a9f293a123420482f31a990036008920700be16d411b80cd047600341ff8cb727c227b44d9400d809a0044009823b2a5e0d0400882890026013411d952f001a0ddc12780992bdd01f602680110fa6481c00685b500be033411d85bb14d2255430b8d25140624a414a828924821cc43fb81c700aa01f442c82b707810046026800d0b76017c2da8237019a08ec041828b264a00444aa86171a4a280c2eb825300aa2df49f0957b07860ffa02ad0b117222862008c23b0b76017c2da8237025a4f8404181011f4e42c402686c700264c9406686b30bce04d400882e3014e01340419325019a08ec7d390b1051616d402f86b30bce04c482784b90012584cb6a92d5232a29043e495c508d221ec43b84eb047e244c42486d30dfe4ecc67740118022008c0f18054826b04b411d808302023e9c8588013009a4c94145800d00be16d411b80cd0d66179c94c8553026a085c2d1826b10d61164710958f199a1b4c0b98131209e066c23489b082e725ac1938982826b0a948898e51289d04b611d810121620134041932500be03340714083819a08ec041810121623e9c05181310769040606682088107013402f85b5019a4cc4041819701d7017c4aa804d266216d4066823b0b76) (ReplayFast.packedGroup 6 0x16a4225969a82e3010c1c486b303aa02fc17c801b0532029c54d83db020212d40b88a3702f205d48d28f7482e302fc00d8299014e2534021838900d201fc18e86cb2ade267c0b88f0882f31f0c26e4175817e0e4a0b8c0bf0532253429d91d880d3010c0ea806882c3595c7d4406980d2010c909810100d20a54b2b8046820310f4775801e81af04c47c740698486010c030801b071207541458295046a01a406b810124863e1c1918fdb1e5e007c21d81611d1642520b0c0bf0086018414c8cb71d8a59ea080c0d7003602fc14a957300860e2403486b3046a0a2c12195c505f20a641a5841906460bdc79786d30f520d4cab78a3701c633e206bc0430d960e2205fd325052a02fc99b401f8532007c6e440bf870e0a6406b8101017e3722080c04301c222341c440d78202035c0708da500123f6c1b98c908203035c00480e11fb60d9c1b58cba81c3075402140d7803e02fe0218089871208ec4a940658712010a00fc065053202244d4801e811301946e6401f803e1d5402182950112019417c83890d66589404fcc1f1c61022614a8d8880cb4c9400fc48f1b8e01949a08043052a0184518801f03aa431c33e90c8803f4d040218295070e28c4121801f00360e24145806908320d4c6c482bb21e61d3200fc2950b46007c10c826b11c628d2032c2992bbe010c14a82f90036371c0448091011e00fcb40874d00ca5a1a044c2950532574c6e387c700fe006c051803f0012061468340659ca21b841fc878280b72dd4b4d40438086027cbad805a8087006c02182951371016e021829500b60664032801b0532134cae94065813e525202dc19908c1010e06b80bf0086027c03280c9008600e4044828b0332006c85880e301c210c41f883f307d636a411e823305e227bc173878700b503860cc801b01c610ec006969f109602c49c1406581c208f4145820b00ca57cc06b80890332006c858843b01c60dec79840e18416035c12195c50112010c14a81990036003423790b101c613b42748799096e12bc906816680cb035c0cc801b00c9035e04f80428113010c04f8043021e022405fc1990036127a044c28b0332006c044823d017e032406390b108763b140718f311722049c50287b4817f06645338ec5216102260218199003642c40718161046e0034135819900360a6401c80c7065223f4b7980d7133d019696a90b080870a540328089079a010c080801b2d3e1332032c065215502261e680131f9636a411e828b017d01961e6834b04d60abc032823d0516022405fc0e1017e42b47d390b5147a42ba070c5bf0416598c7ee85e30d4a0b8a044c3cd055e040410590ad217242cc6d680e10e8e222c46883b91461019614c820b0332372408086350036179c00985b923be05e414583531b1611ec66d960280870f3402182af0696090c1058a312c4a07ec1ee81a880870f341058199055e1cd485583cd040e3e9c856801b033255cc05f8ec72002421403283871dbe1cfc3b790b3217202240ba81710b6e3e0c3fc83e30082010c716823706b242d21e6c3cd1f4e42b485b8657046e41ca1e6cfcb087a0a6407f8dc886a30abc1a843cb98ba18ac9c743b982da00fc2a0439385323eba1c6c37522be2582165c0c701220b2c4768f0a86a33e9c1f1900083331fbc1a8829503310d461a88295264a4abcb2b4351852a4c94957838721550b861c682e0869b115c6f04059880e0162151d0ff0a5d013e27b804f15de0c2c151425181723722122c3b924160f320efc0f905324ae2016c02d0671052655184fb163d02e614680b9255e116409d85b52b0605241cd91af03da1f3c6e38dcd0736341c9b5934712722ce46e240b9817211641cd85b50cee28e409d83870f9e39ec80f81ec817311641cd813b01725894518825104ce0d8463940b98172052422c839b235e16d409d8677218e09141a68b91094e08d49599051034600b40ef85ad21910d3614c814908b20e6c8d7834d10f2211412280b900fe08fc130434da2620e740f98b26848b02e403f814908b20e6c8d78299159a32ac63087c501424a6c85585b50276431c253823520a200b4864804720ea091485d425198d60e6c09d9625069a28c205cc13b017242546358459073609441a89625069b0d341338c8286a309440b680b9027619dc84390c9008e400c1a890ba84a304ec05c909508b20e6c33b8a31210e4324023861d00660f2c85d40b988b20e6c05c8a31072611641cd8a31029246bc85540b9817216d412843938b6a431c33b8047046a00cc85d8f6720e9077e74393eb02565c2205cd2af08b20e6c09d82672c4a05743188149091e0fa405c80b52ad2077a128c13b053218c416c8251049e3ac43478597002a10043ed899083eb07d41c992af1b21116614b8d88829316d409d814883bf1d340ef4457801a3d7220cc6311ced0de69cc8379017a1df21f2c00d04790f8e83984d521590eae9178f6086ab2ddc52c42e387c65a6a122c67d075503ae72a969d152239e41728ccc81a7040c92240599f524314861856b008e42ec0178059087a034c4b980eb21920034865877d0e863854b3580a281d7011c21e90c300c242ac00986fb2195034e0238059218604dcba390aa80b34314861856b1b8e39acb1a966b267a15ec6e580a3115e07140e384fb25ea370a023c047021e4322023d0c31f52))) (q (ReplayFast.packedGroup 6 0x15ea027c0610476560c04c81a1032a077c1d380f1009e159c21d856d0072114420c88c700d60e542b7c9a306fd0e5601c8397072a131c270883d1ec115b6ba38567813206840ca92ef047602e424786672cfe1144775404f8476013c03584510ace3bac05c4567809e01ac2289746809f0e9c0ef837f00c208ecac1809903420654977828d197e3d84037908d08a25d1c247401b8036013a2b1c01b2571052600d81488127006c049437980360de2221c01b088510d600d843489cb006cb6e438f80360e3a00fc01f09c90c1600f8304845b006c116439580360e52289c01b0a25157e00f8e1e84b7006c12d455b80365c32174c01b05d1156600d8d4281db006c0764557803e5ad20dac01b036911d600d8474882b007c20a415f8036057a045c01b01150b0600d82c08a97006c4a7438180360e022a3c01b132105f600d817c859b006c1664447803e111a03cc01f00f1150600d88368a7b006c38945398036151a294c01b0a510af600f82bc872f006c1cb453580361baa297c01b0f09060600d818085ab006c16a452d803e1b22295c01b102d148e00d874e8a43006c3dc42238036088a28fc01f1da902f600d80bc8a3b007c402450f80363422286c01b1a1d140e00d970e8893007c22444fd803e1d7227dc01b0d3913de00f8d0a89e3006c9c944ed80363c82175c01b05d513a600d8d2889cf007cb7444df803e3d8a115c01b0455137600d893e89b7007c49744d5803622c2269c01b2e9d134600f8e8e899b006cacf4479803611e2261c01f222512e600f90968967006cacd44ad803e39ca025c01b0095129600d938882cb006c0b244a1803659ca24fc01b22ad127600d8ab08937006cae6449780362aa2240c01f15bd11ee00f93c288d3006c6764467803624ea230c01b2cdd073600d81cc88bf006c5db445b803e383a22cc01b2ae1115e00d845a88a3006c76540fb803e03ea225c01f1199106600d91a68803006c4e743f980363db21fac01f220d0fc600d945887df007c2ff43e3803e43ea1eec01b2c590f6600d880e879b006c54e43c5803e39b21dcc01b153d0e4e00d930a8713006c78c437b80364b3a1b5c01f1e390d6600d939686ab006c8cc4353803e20aa178c01f19c9025e00d80968133006c04c429b80360a6a106c01b04190b9e00d8aac85c7006c4a342cb8036251215dc01b15d1009e00f80268533006c56e429580362b5a145c01b159509ae00d8ada8487006c585423380362c2210cc01b1591082e00d8b068413007c2d4420780362b8a0fdc01b15c107c600d8b4a83df006c58641db80362b320eac01b163506ee00d8b22835f006c59f41a980362bea0ccc01b1681061600d8b4882f3006c595417580362cc20b8c01b1669056600d8aec82a3006c578410180362bf207bc01b164d03ae00d8ad281c3006c57540cd80362c0a065c01b16a5032600d8ab4818f006c55940bf80362b0205bc01b157d02ae00d8b008137006c5a7409180362bfa047c01b16a1022600d8b1280ff006c582406980362c3a032c01b159d016e00d8b4c8087006c58c403f80362cda011c01b165d007e0dd801b803e4abc01f801f03f6010c00d9341019616ac04480aa80370a5401185ab003e031c04780910036028c01f804305f20a644e0956f01c210ec1ed806506962ddc476805b0ff61944b328e031afe353a032c03f003e07ec01180e108760f6c08082992ade2d9402180f10036028c03082f900ca0a7c60c83f307ea0e4c0f78a370d96069c14092b3211e04c4828405b807e010c0528023003e02442d5808f03f6031c5bb86510726062c0d0834b0036028c02182f90b4221e44858b6501e20a641ed908b00a2159c0f79589098e28dc49686b3199a1c845318dfd09023852011c01f03f6031c02180f1007e006c070843b02020fbc1f683eb00ca1acc25d829f06aa0e9c02d8023142a29544eb8a470252241418b8a5e80b7010c00f80f100360b2c02d8322807f007c0fd8043035e00fc02193ed071100fe11d8100803f00fc14c80bf1c2203341e2804307121acc17c801b00fe01a414a8e130136367c0ed95a916c217b47008185003d026e034804300360c8a034c07f008607541c480690d9a04048cf809b07da575c02d407f819a010c1c48069017e006c14c894d052a55bc253807f133e0c8c73f80b680ff01a40218389094e0a2c06380c9053202fc14a956f129a033403f82f9062e28dc4cf94ff01de02dcab2838706fa32fc07581512509016e02d8042807f006c051817100d201fc0ac803f052a06140048d9b01ee15ac7848d1681ef03dc0b88043071200fc004818502b20be4a658e050d96381a01fc0bf00860be414c8295003e00fc10495d282b313d407b8295001205d40bc81591b4505e602181d5071201843659657070e59ea0bac043071202fc17c82991c2e1b2cad641598ea2347a02dc4510e161c3c36686c500b503de00485010f8607c40b8804307121acc034807f017e0be414c81752c2a0f6446c88d701ee244c48580ef0e061c040bc8185052a05620c2c04303aa590a0bcc6f102f21e243e1804307121acc0c2867d0e96381a0c2c2991a5505e60b88043071202fc17c82990d9e1b1c4eb877f1cda007c79682952ebd05d60b8804307121acc0ea82f9007e14ec29b843b07da0fac1ed81791c0e37fc52386cf0d8e) (q (ReplayFast.packedGroup 6 0xce600e975a866f3e0400184a485d705940d9964107de57da154c209055212e20b3c103024e052a003d00d20223fbc7c780071ff5057e20382eb093e101c0af81b301fa1f34365854d02cd0bae2da86cb03e906ce36581b300c2285c5ee883083671b2c3e681b3082a03740b287792a4e0baa116c4e904590c1661a829a84af073c12b42f782764bea044d15d011105260818564802f125c0a4400f801e005a178c06121290bae03085d883eb04eca3541f383e607d210fc103043d048609d812085bf04ec1da42dd82761a3a133c13b04cd0b6e09d88ce859304ecac142c582764fa215dc70b066d0aae63780b0853316d429542578602095a06fc35b01bd0a3e473803e85035b4c7d3418f8276141a0bdc13b0a7d055e1758098811b101c03592af093d01ae035854900d64abc0fc80dd02060a5c046848f02ae24cc333818f0b6a0c54ac192bf238a14741f4811713e6517408ec599287d0236190806b020607e40bd828103be063404691c5022e0474201858d0b3249d48cf95508503040cb7f8f6b255e123c03582810b1e3762140c1032dfe3dac957848f00d6376408196ff255e123c06e85970b3e0fa4925909509c905ee957848f0cce040c0bd8281255e123c3338ae708a10a0633b85b51e0e09420bdd6ff08ed01ae2da92af00d603740bd406b852e01ac1a58281109901ae081829703f20a3c1bf815d00d60692147d0c7051e3ea214accdd05be0a1a147c677085a09420fbc1eb03ce0a5205bc40103ee02dc29c40c1881e34f414794510181088e28a8222851f0ebc3d241b58f8219fa0b7c8991f5903f606e801381fa004c09d8293046e481c14d8e2300c2555c8c284470c4e5c14336404d809a42c207ec0fd027600a414d40fd82de0184087823d186a0a241148eeb01f9041e0da814a81fb018411e821b00261c6c083813b1b923bd407e915b22b202c47d381b52d3e137406181d2836b48840818e7681fb1c6c77a8d1f19f60aec67481f3296e21ec43382dd170248840a58103051e39dc7a94013802600a690380dc8027041c199876f0eae1db401485bf0276018406e9461002620b41a18f8714ca03f45be90aa820f041c0da82b1027626220dac0d900c20374149814b0666176499841879b56415a0b2c29301b9041e19980dd0fa20184321857881fb018411e813b09e1037606e833281eb4094662903c81db002465c808502e1037609d80dd16aa127a06ec13b1aee043c06e80610c96545426f8625093e117c4a581650a4203b49ad87690c25037609d80dd093d039e09d81b481bb04ec32686cb027619343b78029036a295c2df9461001a018406e90b1021e039c855800910664b5206ec10f027619343b78029036a5b2c52b85bf28c2003403080dd01cf052c08280fd2eaa08f4510843881bb1cfc4dc8e47248242442ae9455038a1bf416440d1808e42ea057c63108a9021e00e8438803f2ddc71e40038822000c14b84128033039c0134003820e007c001814a800b04ec33b897707ae061c0b9400385f216d409d86670d1e1edcb5d95830006041ca7d801f14ee4afc21e843b07d20e5c1ed8315051a18c4af78005238a1ac40ad810b0a660d2c7b08c7719720a7436b82db10d2218c45c887725a60e7c64a400582760e1c05782f701b9000e083801f02965d1c083801f052e04ec53b92bf238e11bcac1866700320fa400192271d260f541e9868f000a0e1c03dc3471806011a002c07b24665174925802705e20aac25484ab0b21000e1cb846f0296489ca7d812b027619dc203816d2556213c25784bb28ba08d41628d11010e000c12e8cb90dee1aec7cf80c30531000e043914f00061bdc2c188f110261ffc07a800501a201747d84003a29e0f5c0018fb6810f453c508905f010e000c7f640879f76030c04342c5a29e04ec33b84071d360c141628f97208a0ce480b43059f1a3fc47438ff8858b403437b8d1f0ef63e3a083c5b5087a014c2da813b119e261453b80e30b6a04ec21e8a77130a233c333801f020e0b14b0380dd158a0bde25d9500858b199c00c813b0b6a39ec9f496bb087a08d453b8323051a10ec1f6868f06fe0b1415382a907aa009c22783d304110b163338de905ee18c457b4107acfe114200fc36b060a041c00f83c10fba1f3c3ed8797027629dc333801913721494b2b82c5007612dc25e84ad138a44d47ec8456858b038c162436b860a041c00f83c10fba1e5c09d8a7706d602d41f48e6f00f626e400f83c10fba1f3c1bc89f1008e5d1a1bcc107003e0f043ee87db027629dc80c842086d7199c00c84c2860b199c00c967f09860dea083c66700320f043e781070206007c3ee879706d6161c7378c0300b1041e08183bb06d611342c3401f87821f743e79761020e199c00c83c10fba007c3ed8799027629dc2da828d047a261421d8f310b4e02d4b3f83e90c6226e4204410787821f743e78107070d007e1e087dd027629dc333801906f20c8c3e787dd070e064c0cf84a706fe199c261801f060a01ec65f8de886f30f043ee87cf2ec101e62078078816f07cc05b40dbae02036a093c04f046a026403081a1024e0de41d383dd0aa2117a093c23b00d610f4035804f0a9608d411d83f108ce0e9c04c81a101e2065401c84510832231c4d283110f4610ecb2784e1024e15bc263406b809e127c04c81a1032a) (ReplayFast.packedGroup 6 0x18c4298823f021608d417c838b00d601dc203834b073a21fc43b88791092211413080c30056010402281c304da41dc83c8517040d02e62da806b000604ec5b2810d00a608d42fd843d00ce0b24162806507a60f5425784b7096a128c2af81f50412073409082f700e202e2090c06f049a0dfc0d5410d8b6a01ac21d84e107e610f40018067058a04ec146820d01322d94ada86791b62140c3da81e107aa13da029c5b500d6014c21e40f980d6000c22c407780ee03e4035800300ce04ec0868fa91076144c29a836518d9043603b80f900d6000c033813b06960dfc5b2845912ee0cbc7d28121042604ec0018b6512ee08fc1468461080e16d4032843b1f660bcc10082f9021a15d49d0856b10ee21e4424890b25ce05e46fe8a43014209c43c5865f0cba243491891811cb9043670a8175021a33ba090c13b051a000c5b28977047e11841a585b5086a1efc21d82f304020be41cf887710924b9c68a407780ee046407c806b000604ec09092b316c904862da82c900ce01ac001828d1ec20dfc0ab81272066080207cc06725d603161c3816080ef3f0c035c0650cee094421684291f65019e2da80670f9e031416f81ec80cf16d43e783f700d616d4062868d080e16d406286530f9e0fdc162850902760a34032867700ce04aca7d846108b207343e280f9024208fc936954907c2099c03b80b7087a12ec541844106960ff48b88877109209bc97382710436172c050820102b24d3426294808243077c032813b212a1dc405cca110dee57ba033c0f9080e16d406281df00ca04ec05c829104ce0b6484a95f30ee208d4191844105a2019a05cc0b900120d9c03440b98b6a031409080b90b6a031432987cf07ee077c09d828d0402086c0af8e6b13721184788845882bf0f34af9843b28660bca05cc13b00ca1dc422084070b6a03140ef823506460b440339433175210ea033c13b0cee019a035ce6b16c9019e0b993eb12ed019603380650132057c03540678b6a02e403281270276019c01c8419279243b2033c5b521a2019409d85b524d6026405c80f1024e036c035828d052e101c87690c70cee4f2472a861900d20f3c1b4863c80cb0194035806702bf000c9758b6480cf16d4033900c82ab5394284944280cf16d405c8155046a01ac001919300ca05b42038fb721b641f40338045018600ae01582a080cb16d40af80650306030c7db41838b6a40320afc5b5052e00240f28069017208d4162813b051a01ac001840705f20f5c37986e9047e18c41c1839d10fe21dc43c8827109221140bc808504223e5481b90150c3601140af8cef29f6028c870932f087a12f47a6415f810a120c1de8df5088a4aa444f85331002216c34b813e827b06ccb2b406b80d60a5c2da8069001204f40af836706c631b20afc48f0cce431c0628386827b01ac004829700d207a404c828d017219dc12882f90b6a04ec16d813d06ce0f5c1ce823f10ee21240af80a302f2021402b8f9482f307ec973817882bf01ac04c85b5027604f43798297077d04f62da82db0cee057c128406b830602e4035933f091e02e411a867704a216d4870813d0e9a37ec20f91452cf2069c0aa4183817201ac14b81830cee09442da90e10a9e123c3a6813d1bf6199c20f835d2cf20aec0aa41838b6a04ec7f5867704a210ac8a441558b6a04ec1eb40b98b6a02e4203815502be0b6c272415fa9c601920aac0b9080e080402985b502aa0b6cb318f0682ab0a5c05c84070402014c2da813b091e199c7e58f07078603141a081550146459c04c83870de50556034812b061a306c2448170827b263465a40b98172014c7e1407580ea156a08cc0390831044637b8f4f117e142a070c1110afa0464a9394fb255e044c17c80e901c2481c004806903ca1464b2b83a510fe209c0aa813d1c164b2470c41559c1a29cc70d413d83ca122c01f92c900450386957800901c23474690847d1a310466089952729f603a49038dc9255e0be4102813d057e046209ec00900d2290443d88611a0e372c0a981551ae237142a28dcd11820a741c38e28823301a40048dc903aa28c43e4942282273dcc0748205255e549c0a692070afa59ac08c84bd04b200246e68dcb1a0e07942a192c91b8904462a1966a80d301a4735833680d3060c09e8337051a335c0af8d9b29f6028c6488113022200246d280691b3a55141674183866e4bac09ec13d0306002209ec33302da36940348c91013245bc1b9813c82bf057c19b91a5092a060c00480690bea39ac6ce95451b4a0554adb88c910520de20c1d2af066d057e19b815f03fe060c6c48a890b0212820c1c33702be101c975852882bf060c6d083370b6a0b6c6cc800900d211fc1628d89192202642c0932f010a071c27585f51cd6057c25884af1b465d1c07a4183866e19dc250855906d5057e0048d9d02aa551419b87d700d2057c66b80a11a6a33f4b2b896f0146537c1908f47096227fa0afc33700d20a346d0815f0fa2369495780090bea060c6ce415f851a12841bd8009066e0a346d08d3500d22a246c4815f1b46169405183951b3a15f40c18da4872b17d419b415f866e057c2fa8d9c82bf0cdc5448d8900d2057c6d28009051a36840c1c18319210dee8e7833686f34a2c648436b9512362219bcd9f00d20cdc1a1435b88d6154c0b386b0868701a46cf84891b11)))) (q (q (ReplayFast.packedGroup 6 0x2ddc0c58195023e07d409487a10f2e1d645d7873b06fd04a64d181290eca0dfa094c40b029604a4271893c823f01d40768b7708ce0a241d7811f0f420bb4b7b411f80ea0ebc0ca818b00e2025c0338baf0816149c49e40ed80ce08d407e8a7513d6036624980a280cf01d411a806f01fa29d40d0819f02ee019c051407580de003407e8a7525664254038809701320e5c01b816d24d6201c10a89e1211d01be11a80d900e2025c01b82bf00de07d403a818080df03640388097006e08dc1cb829d029610f4037407580e2025c01b83f10726049c03a40d994ea03f406c823702460be40fa820714220f5c37c815d212a06041e48d3d0d521c6c5be8103070e03b47358a6b2cbe0c0a06cc0fd14ea08dc1eb815d02460be45089095075e0a244bb81810792036408f83270c52056404e845d1bb649448c1831e82bb08dc07e8a7507ae048c17c89772bde1c6c0a59160824708d4af9407581620ac45fe8c5e80ab11b403a402982c6129c8ca952f2d3e135c90d8029004a0a24a028055211e2e440db92b280ab5014b4f84a700aa129c9d492711c8e42c202ac1811ade2adc26083e524ea499c02a406f925606e2012c02506ea0262012c09902ba01bc1878289076628b41f88d8d2a320092037c099051205744b08797068e39543cc838d087e0814164806f1e2e0a9c0c08e7908860b0c09142c9813205744b08797068e0a2472a859703fa1c1c16482cf806e1062164c3e5057f3b0c0c042059cd603741bb87310ac6485a0d2c36f0303069415f80fd040a0e6c0c04205a55e06920c0c1a51cd6595c1c382050302026481a42c5a45e0034aab41e783ce0b82160c313001a360a15fd20719f9056613e815880b3016400442bba80e011442042a58f5209e4a94415583ae0a92091c0b1024651e2092c155024a0bf404842a1891a390a14ed21b0726247a14dcf3103d900d682790ad010642d401a83a881a702ec0ab408d811a034a14bc23b25b500566e6863b04a1002e005801519510a3e1348156851b122c24381f085073edc33e8fb88007000c18242238006088a116c0030459006e001801a84b7000c12d4139800604e2045c003011509c600182c084df000c2a5426d80060e02133c003196d0986001866e84b3000c3d642578006324a126c0030a5d08ae001828e8437000c16a42138006146a108c003069d06f600181bc840f000c2874205800630b2100c0030a1907fe00184fa83eb000c27841ed800613b20f4c00309d10796001822a83bf000c26941d580063b8a0e7c0030965071600184a4813b000c04e41a78006127a0d2c0030935029e00180a68333000ca4c418f8006117a0c2c0031941060e0018b9a82f7000c1fc417980060a0a0bac0031ad905a6001838882c3000c894415f80060d620acc0030ce9055e001829a82ab000c17341518006315209ec003033104ee0018184824b000c0a8409b8006026a048c0030121023e001808e8243000c60a411d800638fa089c003189d04360018c5a820b000c67040f98006385a072c0031c6902e60018e4080f7000c6b240798006391203bc00328ba134cb0684d480d732145fb8c9b06ae0dc46458ee119a5008e4df800908d214dc042802280cf12fc0a54065907255d41e240638d96236a02ccb9706e60db469040538226052a027c34b0279012e225810500f1007e092801e80834acc217908e805b20ec217960680571b2c1754003852e000a002c04b11f60fecb7b400380ce000c97583870b6a01ac21e800325d61f6c8cb81c500ce0b2403d85b500061f6c16e9197038e4cbc035843b087a0b14aad80151ed2063a001c5b500d610f40338005000624cc0204003800a16d4035843b087a000c03382c9058a49941ef802b005a01048e2815b27e6045c08e4041acae0e1c023402d805600142da806b087a019c164809902ce1034023402b8b6a01ac001843b24ca001421e828d1386140c015854100de00e428f402b800a16d416283df00d6019c146802b02b605a4b2b855500b100ae2da806b000604ec21d800504020c84095843d00ee101c03380650cee0e1c35891c509764fcc22085c7269a073406185e0800b16d4035843b087a01dc001840700ce0b1409d828d00ca19dc0298235000a00ac4e18041005a013c0aa806301c602e420292750646110416893eb20f502e6028832c80c70f0c0bd80152ab5013e16482c50276581c07187d501ca095c1a240418b6a046421e402b808200ac04c4041800a014c2da806b087a019c09d802d2bde0bc407182c9027603947b0402d80062d92015c00500a616d4035843b087a000c1468039059204ec2338b65009e05ec1fa834701c60e82002c5b500a608d4035843b087a01dc0018067058a019409d867707e602e48d284eb039e071c5b2802b00820014027803901e214f40d18449042a110401640058b6a019c020823500d610f403b8407027657bc1788063033e453c12e813109760012031c1a5098207d41914041870e0264178402b8b6a01ac16280b909d6075c0e381cf087a01dc03382c9051a18c42988119005627142aa90df014604c482c803b110500ae2da82c5017213ac0eb81c700d610ec1f9843d00560f541a9402b82da16d4035800316ca0b1405c84eb038e073c02989c101f210f4031802b07325502015c5b5058a13ac0e782c9051a) (q (ReplayFast.packedGroup 6 0xd401b83a7014e1f6407e87170dba1b7c03e85c5249600142fb82b52c3a3c1a053c037006a1f641d389ff230a01f400282890c6205ba03ec043006e0e9c09a8034808700dc1d683a7006a1f64021807d01da0cbc03982d906261eaa021c043006e0e9c01a800500060f943ec80ed014e00948c283131151029e00e920701fa05dc0b54043808601f60068037074e00c2021c035008600dc3ec83a70c1601f42cf82bc80fb00dc1d68035074e0604058800300fa0c4c97c407d83ae25a40d684c8808700d401b83a70e3500de01a81b3000a000c01b8fdb047a0c740c0804f06c20dbc9ea8042806f029c01a8003001a01f411d82bf230a055c01b80978622025a053c00501fa20ec21596068087010c2448db880a309dc0288354813b000c1f24051832227d4028856080df0a340374083804a26b2037c11d0912026a01ac0f9000a122c0b84005834e481c00281a71cd60054128806f01060d2c01a80f71b2a07cc130848510f2375484d8fa7018621140f180d2806b39ac20e80348107069c735801501fa4324038c1a71cd6588a037c003047a00160d38e6b1b9a001403792af018901be1d381a51f510016002807101ee069c7358dcd002a09446ca81f306d2098424288791baa21140ef823f01860992002c1a7240e39acb12800500cf4f541c3405581fa000c1eb801302e500d607e8015216e180430580032c4a34cc8649597030a0dfca2181d705320aa2018c0030479006e1e495f28027055c13485cb0c3d001607e81b3002a4322001c0051cd60ccc0378013046a001473585690006015484a89770062101c00d8157046e09ec1eb82d72bde124c088885d09b608d401880130d66006c4a58157000601548c480668063000c09180130d6608d4002823707ae1be438d95ef092635245e082b9240e3bd2009c235000a39ac0018031006a004c0418a110246425400684c1170e055c0f281f5070e09ec0a4810306620d34a5040838062001413a8157170e001413a8237010600c401a8fdd002639ac7dd90f1002a43bc20d90d8806b00140378293006901be002827500dd00d60018a11001a5a62018c0350106000c01880fd142100c601a8083000a000c02a800d0d4a00c42e196c9045a082404e810f2129027607e8417061100c60068035010600142b48003006203f409183d710ba0974af786fd084604cc4b94083800a09d4041921b02ad020e0028e6b065e0c64a21403581fa00d40c0808301da00340028e6b029624ac775843d0331004e0098004806b043c001814b0036055c13a84628037481c002c0dd000a02740538275046a08dc91f830102ae3cc418c837506ee0cbc0c080350f52556c96880a31ad603b404192bd003500d6002809d014e09d40ab8319065e0bcc798823503020ddc1ba83af060248fc1a585e30006015441c86bd24da163c73c80ad05560a04061845b08f200d2053c00500aa063c8c481571e62475c11a800301ba036204ec0dd000642540c7827502ae060404e81c903fa080c99980a31ad62604004409d84ea055c001818f01ba08dc379823514ce015492083b70f361f6441c815f24da1be473c81d8800b0014142818e800b001406e8003212900160018055000a063c2a391870f5e11cc238972f25c608d411b8271016a1ea408f84370076169a002c275050a48fc180815704e205e41d7800513f500d62aa8a228037060402a813905460c2c4e285552165000e00181591c55000e09480e7001a08d400d827500060094a02401b825200340538235003648bc532803503d202747b04035803608d4094800d0512360c060401b846a0564094800d006a00a401292070512052c060822f275208c42018f070035030605383af004a00a40c0815902520034a068f3101063c1c00a952f0eb238f4b7b4035830204a40068159014e08d40fa81e9013a041cb4f8b7d01063e9c85690b1084a005439f8034814f08d405380251d4a029c90d80dd005208545c892b3025e0302053c1590252003402a815703ca039c053809901f64abc8c4963b091d029e0ab827500aa2e44959815d2312029c09b908e82bb055c13a8b91025200340fa815900aa4624045834d2c7607fa0acc23501324b6c12584c1025308d409482bf0052055c13a8159021e2e44959908f026e026408180a282b308d409482bf0052055c13a823703ea1c6c07e880717224acc8478425087a3bd2094c2350132066c0a5824a81db02c40c04075857e0ecc1d88074813b02cc0fa8387032a57f203ac33d030101be903815680cf07d4045812280ab01bc006805500ce130421e81fe80cf019c04c823501fa29d4076405580de03f453a80670132048c03a8055051208a404e40ed82ee03060a580a2813b0e1c73586cb04b5015653a8067013203f40378075024611740768ddb0bc6027411a827100aa047c26080c0823f03f40bb86850145030604c80fd001a376c0ab83af0e5209c4060843d1fb903b600680fd1dde25dc07683d6813b01bc00680fd14ea019c04c8eef12ee0f5c09186290bba09f40ac809d08ba376c076c5c924a2225c448880111d6282c12e84c124d600cc0c085f3061639f2033c06f00ce081c13e809d001a10ec038d207034d019e11a806f001a019c03881e904f6015448f843b034d01c60338075046a01bc53a80ed00e20fc404b84670336) (ReplayFast.packedGroup 6 0x1cb477082b7142e04c401e909505124e5201ec02907960852019c83b07964aca00dc4fd04790066365800d034e101c00180dd02da006c3b280b30eb200fc04e83a704de09a41be804302560c5402684390fe600cc03483a7208e094c12382770d3e462c35386ef098a0ca401e8018809b1d6405987650d96170c25a804d250a094c124824704ee09e434f847b098a31d41ea8144809b1e449134043874e0df4137875901661d94365800d000611d419183e7037e0a9466682e5008610e42e184b509824cd41ea8e96808709bc1d391470436411c0f0403f80361d64059800d034e000c0b6823d001a0e9c1be80930879006e00681a701ba006c01f818106da431c095816d080e000c11e8fa90426087c134905101e60aec02181a2807f00fc00d40438a8210f201fc0a302da06048ca89808037021400d40238876038c1f5818e803706041b69002801f055c000c0a901ba028c00582110636250c0c091d704061f4c007814b055a00a400084bd0982288c4f2802303a50006051820306360534085814b0052002c288803f12860ffc8eb800f055a02a406e821100362fdc0fb81810fa6101c04f80330002003414d84388003099c32d839113ca01f4140814f122a223c400800100ba0284022892310a20b845cc81c2803706048eb831b029600a404e93750035002e051800b007f021c713400b863600fc8eb92db086602a40058151021a044c02d812080170c6c01f8267029600a421980a90086002c03c808f01ca02142799008801703740af82670636052c04e802901d249e4101800b23ae10cc026813d0122016e27990b105fe0602026c53b06e6027c050808501ea04fc0458821067e00b4424823f0c624a7441c4043863600fc133814b005202a406e813b010a0584807403f8152010c01f8e15009a009465a863b01ba11a4807404d8206020a01fc433015200fc026805b091a09ac27980ea80b7123418d91d7216205f40c0404d88660c6c06e863b23ae438c04e863b01ba12340c0815f09e61aec0d482ff2255010e04f80a90086013401fc48d007d013604f80a90086016c026848d0431013602d843306364b6c026848d0486082c279806680b70c6c06e809f00b618ec0e0824125b614cc2b58223015e442a02dc31b00b64b6c5fb405ba3ae1f1c32d8433063607ac29d835f02a6052c074817f1042123465c84cd1c49010e8eb84330636037402d80430466322431d814b25b600a46108085201d010e02d82cd015a31f46af8d5b008502b6056936f030102b6120804325b602b436b8c5680b7016c7198d611b0e3344050811526d2214496d81e718b102b690a935325e102a63ef92110145021e30a80a90536021a04fc157013e481c66f40a79cd60374260812c813f07ec24681048117023404584310149022e045818f011a029c0a5803b24f2027c045816508620a14069847708e600a42ab879b0f4611343c884bd039e27146d840a7813e0264051808d011610c40b280a6813f023496d8615011610c4006809f01da212c0c080e30111027e04f808d011610c401492db02ca028c053c1cf031e0a14249409f811a10c429193b1031e022e957808d0862481c29193b1046e185411d800d1cd6022c25e8387057d022e9038c4b2cd6114c126808b216102360d39207002a09b2044c1872161015e3788615000a08ec2138189030205ac02b84ff21620c1c244828a80af015c183823901123eca02bd0b11f4e13e402b81ae803b007400f40818a5a458c11a81ec80df139400ac01502ad019675983c6803f02b420380a7013e043c00f86b30b8612ec0a592bf011a59ac17c806f1eb2123c032849c80df01bc2148505010101be05b80b1080e01bc1a1842b2b51007e053801f0302241ca8040b19f220202056c0a71fb6007e11d801e814f101c0708168813f0c6c203863e80ff028c27a813c80e354fc5b5406987ae25dc15d817280cf18ec4ce807e809b123406440438cb60e443dd87270c1e4da2020d42f031d007e00682be802f1d044724015802a005ca478017002a3c4c2148014802f007c00280fd0476003400b802d942257cc37d95ee802f00b400286f103aa255400b800d047600540c082810856013200fc02d000a1bc4020823b12aa003400f868718ba0cbc076401f80823d0402080bb002a000c00f828703a20724159401f808202ec016801504fe3eb4a3e801f1369010600a8eeb072e00b41c982892312123c735933d070d00b6021801501fa010401686f280830104021801501fa3c0a020c043002a3bac01c841901fa01049e44043800a03f411d800d0086581c53386fb03b1010e00a823b0086003416782be808703f4847842b2565005e13c8003065e17a412a4015851201c40348005002e094437891af1bbe21e44228015090a000c131823f207e370200bc015000a1bc48d7825103de0b8c1658043037639ac6e68369226221f44818067002e06d40e586590d6a1ae432a88a10921005e89888811cd637341c582510f821bd433d86f71262027c1c785330af215ecb358799038e4e3400b406784a203f4858823b1475010e2b481a6802b005473581a6806f03f4001883b229e0aec277403584a609241f14005800a00d40218e6b00ce00da03ed09d215900160b480048087029c03e80430052001407e96de814f00dc1d3800307ca))) (q (q (ReplayFast.packedGroup 6 0x8a400e8a650f2603fa00ec181000e055c11e8c35045208f4001838725b6007438d806922da092a00ec267171e03fa003c01d000e069a00ec01d07660ec48cb401d803a001c015401d8042007400f804f1fb5007e010801d0366001c011401d800e00540168007003a008411a81b106460b4451890c71f5203441139074803b008400f801d1dd5007e00f8021000e0604012926b000e08d451880d11f5200bc0194025808e029c6cb4023adce011c0688fa924d600bc011401f8042007c93580db1dd6001c11a8a310065008e11a8032803f00840118321003d008e023800714610086003801500ce1392003c021000e00940788023074e0ec421e8467053d008e010802501e2001c1d38181004e0c749038022804f0c6c00340258042001c1d380252d32254c0d540258042001c1d383b1030208d4012843d07aa12f4470916b12a206f2012c9ad277e2aac18782ac800f10f4010800701e2009c0c080390832049c02392af006a154c25d818d2a76009401195bd045619f41a38174806b00841e9800700724abc0938047083208d40788027030251ec04a8035036600dc3628200806f009404b822a806b03c40508023017a1202011c0232a01001e21e8021046a00d40238007096e029c25e92af02ae27c49ee8040800f011c0c081ab0a9e12ec003802504be073a01ac027046a0f5401080350326067c25b8157010200dc0318f6f042d00de73593d5239e0dfc191879b052a016a01ac027046a0f4c010803709763c340ab92af010e1b2c362870f06fe00d41004037804e08d401084070302055c05192af04d201340438317007a331c0489480804f00840c0810303f2051c08b811b004e059c6a8895327f22aac08c88e8804f00840fc8103028e045c95f835b07a2056c427806d004e07e40ab807706fe0cd4b964033a18e00cc068402590de43c2010c18100420e9c18e830f063600dc2538025289a481c15680a0806f00841448001074e060401b974706360c7402381dd007e540402f8075007601aa01bc02106360c741d38181006e5d1a01dc08f010900de01b8e6b014e028201bc059008d0086ba38037004206040538bf3008d00de0108235070e39ac17480372e8e02cc73584bd03ba25b40a0804a806f5d1c010803b006e12f42608054806f008425e8021098200840a083871cd60ba411a896d00950086010974680673ea483a8715079d00860108033006e010c02396570072060473586cb08ea02840aa893680870e1c3ac80b301260df201bc021046a00dc023804f2cae39ac0434037806600840c08157070e39ac365804301660f9c93880648067008411a8407030201f402395012a76017c0ab8c852cae09a40198091006e2daa03ec099004206041c38e6b08ea055c11a8407229e001c052808700fa0c5ca6c87cd17f620c436f91fd043609cca4080830145001e0039008809b453c03e8007011201347dc8fa105060cec7d14065832e415a026cf4d21c1008611a818122a2008491380a90b8601340238c8500ca39ac0e2960a815302a4109407d80fa4022054c737004245440958235080e060413480990152011c5559501190a54ecb2b81ad006e39ac50b922b00d6542c64c40a98132453c134812b080e0e1c1be873f064a02b4a1980a8815b0e1c735903f031d02a68529481057641248388ce721010286011944a812f1d143a440919e9a04c403a9049106a417a047c83b04be2fe2044c08302623fba043c02320f643848718fb3099e4022042c0d71fdd020e7a6813120ba133c824407d9476136203ac95b1e9901ce61a809e80d329941d5404d870e055c026837c80cf39ac1c340638082055a02dc7990f363f7c273405584760184084838701aa018c929832c8097063c4a8804a807f03f42e1831d061e3acca0684bb162d00f61978a008067043c01c8a83012d00b673584e480574abc037400f8512003a005c0dd02da000c04281a700260264015823d0c2a403c0168289001608ac0b0825706e614ec5308180805b037400183e5080e0e1c019402b82da069c0098099080e0214015823b070e037474d815704d2000c7fd883b0de6522c246867d181a40d2015c16d034e026406e83a72c0e00ac045831d0636008a015d747034d006e144800a80330a2404f4013807a006c00c81a7080e02140b6803f00aa00ac009823b005a0604a1981d2805b08ec069802c8027000c06e8e9b1f1e40342f080131ff5015601f803d0036055c00c81a7080e021400180dd02da1d7c3b5805b047a3a6c033843b00aa09dc13c8d1314d6060482389d100d2078202ac977142257bc1eb86f700a901a610681431529019e3b5800302ae19cc81f816d06fa3f7c124918901ba488a02dc03f007a006c0ab8019010a000c11d818f207e4624a3a81d3030100b606e802d039900fe0b68098807b006c00c81a7080e021406e816d013200ce00181d910763fecb03803304763a6c37986f7002500ceb0380031ff620ec11e8a6701161194802401b803606040d383a705120004077809f01420d2c00c80dd1dc21f4c042800303da180c30684d10a6604fc410882501be202c49a8d751d62124c01489a70111006e00c80dd1dc21f4c0d38003142e1df43bb872d0e56006c019803d007e158c84a403f8fa61ddc5418ee100e60b1c03a84c5014500f606e87d30eee) (ReplayFast.packedGroup 5 0x2e00380150002031c00480be8003001c903800d002a02340c0800b000200740108013001d008600380b92a5e054200ec007003a000400a800b001a02340c0800f05fa42c4011809d2a5e252c03c401d800e000400a800b001a0084a97807900f600260028d828003001c0008015001600340468181001e004c70a952f0011005e095800f801e001a000c007011a060400c8001002e0bf41c280290023001c00a840701fa000c85b9073002208f431b8639041e08740458a672be6400485683ad075e033c12286952131005e00380150016003400b82a12a5e332a00bc007001a00540028d8314ca12346b0400d802e0032008c3e52171003639f808d001a00440c080a30026058400e4021802a043400280208047001c0868151069213d40894021800e04346c18120801b003400a8003047a001407c401d81fa060418590b6801b0054046863b0e7e003400d80fd216e04dc7dc401b81fa438a00bd207000d00560039207039d004e280832a802304ac006c01b000d001637886150009001e0c08015255e39ac5f98387000e08ec0068237004a42aa003c011002a03f4003801300a5005606e8181002204ac1478007002a022c0068237052e053c0a5927900de183430a8027002e046caa682f500420a6200bd3cd0b62002c60b8c10802b03740378013800e004496d9221003a0a3c0c0823d00e6000c0fa8013279a42ac5f992371f0d004e19c8011806e0a3c0c0802d0116003411b80fd029e00542038615002e00447d390b120e642b485c80451e9e00bc442888f22fa2004024805d215e0e1426590012d3e008c5c8401181fa0f3412c80350c7600f473582910026004200bc407001a022c07e814f051e23bc7d390b120e642b485c90b7008a3d3c0178885111e22248be880111ee089402e8585070a0d443209195033a00aa00ac02d001a022c0c08015002e23bc03782af217239ac7504017802a099c01680fd046e0034045828f0de200c476390b120e63e9c85682af217242dc0228f4f005e323c0ed81f3110a52dc3e4917d10ee089411080330b9a1b6400b4031802a06041778057007100b60168031007500f63f28dbe807703f413388ef01fd00b60c080fd051e1c6c53282c5003a00ec01e8183007200b431d836f219100f6855807307462fca01dc1f507c900e60388c6505a500de03080078476001a01ad07f21c63ee4869846521e100ce678858912fd00b601683071a7d00b65d982fb173d00ae85b90b90e8642ca013c4071f4e42b48d69072804b3ea486580d12186119483a400184d20002011c051013d0086124809e803f09a4127401d800e08f4001826702ae)) (q (ReplayFast.packedGroup 3 0x26c00590b1001e04ac903817a800b001c0018015011a000490387d9000a250400b8021027601fc09290b08007001c9038007011a0024005800f070a00a40c08013003242c4000800300220402005c08d03020c2c0074009800e481c0038015011a000400490b10032003c1c28003005202744a58011015500260468017000e00540c080a305fa0064006801d003618ec004952f00160db40778007002a03f4861905706ee35ac00f849880430b040034009800e005400080cb0012033200ec0070302000405182fd011a13d400183b9069206a2001c007002a000400193e100120f62006c007002a00040f880090201) (ReplayFast.packedGroup 0 0x37000e00040468003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40894 : (runProg 6 (evenMask 217) (s40894,get4 s40894 0) p40894).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 44] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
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
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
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
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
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
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h38 h40 h68 h82 h84 h86 h88 h90 h102 h104 h106 h108
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s40894 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3359,(R (R Z6905 u18 18) u82 82),(R u1 Z3 1)⟩,⟨(R u79 Z789 79),(R (R Z4478 u38 38) u102 102),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1814,(R (R Z5093 u38 38) u102 102),Z1814,Z1814⟩,⟨(R u84 Z2682 84),(R (R Z5803 u38 38) u102 102),(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨Z250,Z3619,(R (R Z7187 u18 18) u82 82),Z250⟩,⟨Z1167,Z4698,Z1167,Z1167⟩,⟨(R u40 Z2038 40),(R Z5352 u86 86),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2886,(R (R Z6034 u18 18) u82 82),Z2886,Z2886⟩⟩,⟨⟨Z496,Z3828,Z7430,Z496⟩,⟨Z1400,Z4836,Z1400,Z1400⟩,⟨Z2261,(R Z5539 u90 90),Z2261,Z2261⟩,⟨Z3094,(R (R Z6231 u18 18) u82 82),Z3094,Z3094⟩⟩,⟨⟨Z695,Z4110,Z695,Z695⟩,⟨(R Z1549 u90 90),(R Z4969 u90 90),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R (R Z2505 u104 104) u108 108),(R (R Z5679 u38 38) u102 102),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u63 Z3232 63),(R Z6684 u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3451,Z6970,(R u65 Z30 65)⟩,⟨(R Z938 u20 20),Z4538,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u40 Z1831 40),Z5134,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 Z2727 113),Z5828,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3689,(R (R (R Z7222 u18 18) u82 82) u108 108),(R u15 Z308 15)⟩,⟨Z1238,Z4740,Z1238,Z1238⟩,⟨(R u106 Z2110 106),(R Z5374 u86 86),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u113 Z2943 113),Z6118,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z551 79),Z3873,(R Z7678 u108 108),(R u79 Z551 79)⟩,⟨(R u84 Z1440 84),Z4863,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2328,(R (R (R Z5558 u38 38) u90 90) u102 102),Z2328,Z2328⟩,⟨Z3124,(R Z6432 u108 108),Z3124,Z3124⟩⟩,⟨⟨Z717,Z4182,Z717,Z717⟩,⟨Z1629,(R (R Z4993 u38 38) u102 102),Z1629,Z1629⟩,⟨(R u113 Z2535 113),(R (R Z5722 u38 38) u102 102),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3253 127),(R (R (R Z6748 u18 18) u68 68) u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3525,(R Z7030 u108 108),(R u1 Z89 1)⟩,⟨Z1025,(R (R Z4590 u38 38) u102 102),Z1025,Z1025⟩,⟨Z1885,(R (R Z5161 u38 38) u102 102),Z1885,Z1885⟩,⟨(R Z2778 u38 38),Z5870,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u40 Z357 40),Z3727,(R (R Z7242 u18 18) u82 82),(R u40 Z357 40)⟩,⟨Z1298,Z4766,Z1298,Z1298⟩,⟨(R u106 Z2182 106),(R Z5395 u86 86),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z2990 u42 42),(R (R Z6176 u18 18) u82 82),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z594,Z4006,(R Z7736 u108 108),Z594⟩,⟨Z1494,Z4891,Z1494,Z1494⟩,⟨(R (R Z2374 u38 38) u42 42),(R (R Z5608 u38 38) u102 102),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3182,Z6536,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z738 15),(R Z4306 u86 86),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5019,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2573 113),(R (R Z5753 u38 38) u102 102),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3269 63),(R Z6790 u68 68),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3566,Z7057,(R Z167 u20 20)⟩,⟨(R (R Z1097 u18 18) u24 24),(R (R Z4616 u38 38) u102 102),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨(R u40 Z1980 40),(R Z5317 u86 86),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u63 Z2826 63),(R Z5990 u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z449 65),Z3767,(R (R (R Z7284 u18 18) u82 82) u108 108),(R u65 Z449 65)⟩,⟨Z1370,(R (R Z4804 u38 38) u102 102),Z1370,Z1370⟩,⟨Z2230,(R (R Z5478 u38 38) u102 102),Z2230,Z2230⟩,⟨(R u127 Z3050 127),(R (R Z6210 u18 18) u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4068 u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1511,Z4917,Z1511,Z1511⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5649,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3214,Z6600,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z757 79),(R Z4408 u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1785,Z5047,Z1785,Z1785⟩,⟨(R u113 Z2635 113),Z5780,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3316,(R (R Z6843 u68 68) u108 108),Z3316,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3380,(R (R (R Z6912 u18 18) u82 82) u108 108),(R u1 Z18 1)⟩,⟨(R u79 Z793 79),Z4500,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u40 Z1819 40),(R (R (R Z5106 u38 38) u90 90) u102 102),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2687,(R (R Z5807 u38 38) u102 102),Z2687,Z2687⟩⟩,⟨⟨(R Z269 u38 38),Z3635,(R (R Z7192 u18 18) u82 82),(R Z269 u38 38)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z4710,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u40 Z2048 40),(R Z5359 u86 86),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u88 Z2898 88),Z6062,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R Z506 u90 90),Z3842,Z7450,(R Z506 u90 90)⟩,⟨Z1407,Z4845,Z1407,Z1407⟩,⟨(R Z2266 u42 42),(R Z5543 u90 90),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3099,Z6280,Z3099,Z3099⟩⟩,⟨⟨Z703,(R Z4126 u86 86),Z703,Z703⟩,⟨Z1553,(R Z4976 u90 90),Z1553,Z1553⟩,⟨(R u49 Z2518 49),(R (R Z5708 u38 38) u102 102),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3237 63),Z6703,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨Z35,Z3458,Z6979,Z35⟩,⟨(R u84 Z948 84),(R (R Z4553 u38 38) u102 102),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u40 Z1835 40),Z5144,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u113 Z2738 113),Z5834,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3697,(R (R Z7226 u18 18) u82 82),(R u15 Z320 15)⟩,⟨Z1274,Z4745,Z1274,Z1274⟩,⟨(R u106 Z2116 106),(R Z5379 u86 86),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u113 Z2953 113),Z6136,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z562,Z3877,Z7685,Z562⟩,⟨Z1464,Z4867,Z1464,Z1464⟩,⟨Z2342,(R Z5573 u90 90),Z2342,Z2342⟩,⟨(R u63 Z3140 63),(R Z6476 u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z721,(R Z4266 u86 86),Z721,Z721⟩,⟨Z1644,Z5004,Z1644,Z1644⟩,⟨(R u113 Z2540 113),Z5729,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3257 127),(R (R (R Z6753 u18 18) u68 68) u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3536,(R (R Z7037 u18 18) u82 82),(R u1 Z104 1)⟩,⟨Z1064,(R (R Z4600 u38 38) u102 102),Z1064,Z1064⟩,⟨(R Z1896 u38 38),Z5168,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2801 u86 86),(R (R Z5887 u18 18) u82 82),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u88 Z393 88),Z3741,(R (R Z7246 u18 18) u82 82),(R u88 Z393 88)⟩,⟨Z1307,(R Z4787 u86 86),Z1307,Z1307⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z5408 u86 86),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨Z3002,(R (R Z6186 u18 18) u82 82),Z3002,Z3002⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4014 u38 38) u102 102),(R Z7846 u108 108),(R Z614 u108 108)⟩,⟨Z1499,Z4898,Z1499,Z1499⟩,⟨(R u106 Z2381 106),(R (R Z5619 u38 38) u102 102),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3197,(R Z6552 u108 108),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4336 u38 38) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1733 u38 38) u42 42),(R (R Z5024 u38 38) u102 102),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u49 Z2597 49),(R (R Z5758 u38 38) u102 102),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3273 63),(R Z6821 u68 68),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3578,Z7114,(R u1 Z213 1)⟩,⟨Z1129,Z4634,Z1129,Z1129⟩,⟨Z1993,(R (R Z5329 u86 86) u90 90),Z1993,Z1993⟩,⟨(R u127 Z2841 127),(R Z5995 u68 68),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z459,Z3774,(R (R Z7288 u18 18) u82 82),Z459⟩,⟨Z1382,(R Z4816 u90 90),Z1382,Z1382⟩,⟨(R Z2237 u108 108),(R Z5511 u90 90),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3061 127),(R (R (R Z6215 u18 18) u82 82) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4076,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1515,(R Z4939 u86 86),Z1515,Z1515⟩,⟨Z2454,(R (R Z5654 u38 38) u102 102),Z2454,Z2454⟩,⟨Z3218,(R Z6655 u108 108),Z3218,Z3218⟩⟩,⟨⟨(R u15 Z761 15),Z4426,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1789,Z5053,Z1789,Z1789⟩,⟨Z2652,Z5784,Z2652,Z2652⟩,⟨Z3320,(R (R Z6875 u68 68) u108 108),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3417,(R (R Z6916 u18 18) u82 82),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4510,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 Z1823 40),Z5116,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u84 Z2691 84),(R (R Z5811 u38 38) u102 102),(R u84 Z2691 84),(R u84 Z2691 84)⟩⟩,⟨⟨Z284,Z3642,(R (R Z7198 u18 18) u82 82),Z284⟩,⟨(R u88 Z1217 88),Z4720,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u40 (R Z2052 u38 38) 40),(R (R (R Z5364 u38 38) u86 86) u102 102),(R u40 (R Z2052 u38 38) 40),(R u40 (R Z2052 u38 38) 40)⟩,⟨Z2912,Z6080,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z518 15),Z3858,(R Z7638 u108 108),(R u15 Z518 15)⟩,⟨Z1426,Z4851,Z1426,Z1426⟩,⟨Z2301,(R Z5548 u90 90),Z2301,Z2301⟩,⟨Z3112,Z6320,Z3112,Z3112⟩⟩,⟨⟨Z708,Z4146,Z708,Z708⟩,⟨(R u63 (R u15 Z1573 15) 63),Z4981,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2527 113),Z5713,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3242 63),(R Z6720 u68 68),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3465,(R Z6987 u108 108),(R u1 Z40 1)⟩,⟨(R u84 Z952 84),Z4566,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1847,Z5151,Z1847,Z1847⟩,⟨(R u113 Z2745 113),Z5858,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3704,(R (R (R Z7233 u18 18) u82 82) u108 108),(R u79 Z335 79)⟩,⟨(R Z1285 u90 90),(R Z4754 u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u106 Z2168 106),(R (R (R Z5384 u38 38) u86 86) u102 102),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z2961,(R Z6151 u108 108),Z2961,Z2961⟩⟩,⟨⟨Z580,Z3882,(R Z7700 u108 108),Z580⟩,⟨Z1479,(R (R Z4872 u38 38) u102 102),Z1479,Z1479⟩,⟨Z2347,(R Z5583 u90 90),Z2347,Z2347⟩,⟨(R u127 Z3154 127),Z6490,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z4278 u38 38) u86 86) u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u88 Z1649 88),Z5010,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2544 49),Z5743,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3261 127),(R (R (R Z6758 u18 18) u68 68) u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3542,(R (R Z7042 u18 18) u82 82),(R u65 Z129 65)⟩,⟨(R Z1071 u86 86),(R (R Z4604 u38 38) u102 102),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1917,Z5181,Z1917,Z1917⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z5958 u68 68),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z415 1),Z3746,(R (R Z7254 u18 18) u82 82),(R u1 Z415 1)⟩,⟨Z1341,(R Z4791 u86 86),Z1341,Z1341⟩,⟨Z2191,(R Z5414 u86 86),Z2191,Z2191⟩,⟨(R Z3013 u90 90),(R (R Z6194 u18 18) u82 82),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z618,Z4038,Z618,Z618⟩,⟨Z1503,Z4902,Z1503,Z1503⟩,⟨Z2390,(R (R Z5623 u38 38) u102 102),Z2390,Z2390⟩,⟨Z3201,Z6579,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z748 79),(R Z4370 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5028 u38 38) u102 102),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2610 49),Z5764,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3293 127),(R Z6827 u68 68),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3595,(R (R Z7175 u18 18) u82 82),(R u65 Z227 65)⟩,⟨(R Z1153 u24 24),Z4674,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2024 u104 104),(R (R Z5336 u86 86) u90 90),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2850 127),(R (R Z6011 u68 68) u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z473,Z3799,(R (R Z7292 u18 18) u82 82),Z473⟩,⟨Z1389,(R Z4823 u90 90),Z1389,Z1389⟩,⟨Z2247,(R Z5519 u90 90),Z2247,Z2247⟩,⟨Z3071,(R (R Z6220 u18 18) u82 82),Z3071,Z3071⟩⟩,⟨⟨Z680,(R (R Z4086 u38 38) u102 102),Z680,Z680⟩,⟨Z1519,(R Z4946 u86 86),Z1519,Z1519⟩,⟨(R u40 Z2468 40),(R (R Z5663 u38 38) u102 102),(R u40 Z2468 40),(R u40 Z2468 40)⟩,⟨Z3222,Z6663,Z3222,Z3222⟩⟩,⟨⟨(R u15 Z765 15),Z4454,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1799,(R Z5076 u86 86),Z1799,Z1799⟩,⟨(R Z2670 u20 20),Z5788,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3326,Z6885,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3433,Z6934,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4522,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1827,Z5127,Z1827,Z1827⟩,⟨Z2700,(R (R Z5815 u38 38) u102 102),Z2700,Z2700⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3661,(R (R Z7215 u18 18) u82 82),(R (R Z297 u86 86) u102 102)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4733,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R Z2104 u42 42),(R Z5369 u86 86),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u49 Z2929 49),(R (R Z6102 u18 18) u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z543 79),Z3863,Z7642,(R u79 Z543 79)⟩,⟨Z1430,Z4858,Z1430,Z1430⟩,⟨Z2317,(R (R (R Z5554 u38 38) u90 90) u102 102),Z2317,Z2317⟩,⟨(R Z3120 u108 108),Z6344,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z713,(R (R Z4156 u38 38) u102 102),Z713,Z713⟩,⟨(R u127 (R u79 Z1599 79) 127),Z4987,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2531 113),(R (R Z5717 u38 38) u102 102),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3249 127),(R (R (R Z6731 u18 18) u68 68) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3506,Z7026,(R u65 Z68 65)⟩,⟨(R u84 Z1005 84),Z4578,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R (R Z1868 u68 68) u108 108),Z5156,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2766,Z5864,Z2766,Z2766⟩⟩,⟨⟨(R u79 Z344 79),Z3722,(R (R Z7237 u18 18) u82 82),(R u79 Z344 79)⟩,⟨Z1291,Z4758,Z1291,Z1291⟩,⟨(R u106 Z2172 106),(R (R (R Z5388 u38 38) u86 86) u102 102),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z2976,Z6168,Z2976,Z2976⟩⟩,⟨⟨Z588,Z3886,(R Z7725 u108 108),Z588⟩,⟨Z1490,Z4879,Z1490,Z1490⟩,⟨Z2358,Z5604,Z2358,Z2358⟩,⟨(R u127 Z3165 127),Z6518,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4294 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5015,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2568 113),Z5749,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3265 63),(R (R (R Z6762 u18 18) u68 68) u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z163,Z3560,(R (R Z7049 u18 18) u82 82),Z163⟩,⟨Z1084,(R (R Z4608 u38 38) u102 102),Z1084,Z1084⟩,⟨(R Z1922 u102 102),Z5189,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2814 63),(R (R (R Z5963 u18 18) u68 68) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z440 65),Z3760,(R (R Z7264 u18 18) u82 82),(R u65 Z440 65)⟩,⟨Z1361,(R Z4796 u86 86),Z1361,Z1361⟩,⟨Z2210,(R (R Z5464 u38 38) u102 102),Z2210,Z2210⟩,⟨(R u63 Z3036 63),(R (R Z6200 u18 18) u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4058 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1507,Z4910,Z1507,Z1507⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5638,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3210,(R Z6584 u108 108),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z752 79),(R Z4398 u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1761 u102 102),Z5042,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2624 113),Z5775,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3297 127),(R Z6835 u68 68),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3615,(R (R Z7182 u18 18) u82 82),(R u65 Z238 65)⟩,⟨(R u88 Z1159 88),Z4686,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2029,(R Z5342 u86 86),Z2029,Z2029⟩,⟨Z2860,(R Z6018 u68 68),Z2860,Z2860⟩⟩,⟨⟨(R Z484 u42 42),Z3814,(R Z7348 u108 108),(R Z484 u42 42)⟩,⟨Z1394,(R (R Z4829 u38 38) u102 102),Z1394,Z1394⟩,⟨Z2251,(R Z5531 u90 90),Z2251,Z2251⟩,⟨Z3086,(R (R Z6226 u18 18) u82 82),Z3086,Z3086⟩⟩,⟨⟨Z691,Z4100,Z691,Z691⟩,⟨Z1536,(R Z4951 u86 86),Z1536,Z1536⟩,⟨(R (R Z2501 u104 104) u108 108),(R (R Z5675 u38 38) u102 102),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3226,(R Z6678 u108 108),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z785 79),Z4464,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1809,(R Z5083 u86 86),Z1809,Z1809⟩,⟨Z2678,(R (R Z5793 u38 38) u102 102),Z2678,Z2678⟩,⟨Z3352,Z6898,Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3372,(R (R Z6906 u18 18) u82 82),(R u1 Z8 1)⟩,⟨(R u79 Z790 79),Z4490,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1815,(R Z5103 u90 90),Z1815,Z1815⟩,⟨(R u84 Z2683 84),(R (R Z5804 u38 38) u102 102),(R u84 Z2683 84),(R u84 Z2683 84)⟩⟩,⟨⟨Z258,Z3620,(R (R Z7189 u18 18) u82 82),Z258⟩,⟨Z1168,Z4702,Z1168,Z1168⟩,⟨(R u40 Z2039 40),(R Z5353 u86 86),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u88 Z2889 88),(R (R Z6035 u18 18) u82 82),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u106 Z498 106),Z3829,Z7432,(R u106 Z498 106)⟩,⟨Z1401,Z4837,Z1401,Z1401⟩,⟨Z2262,(R Z5540 u90 90),Z2262,Z2262⟩,⟨Z3095,(R (R Z6232 u18 18) u82 82),Z3095,Z3095⟩⟩,⟨⟨Z696,Z4114,Z696,Z696⟩,⟨(R Z1550 u86 86),(R (R (R Z4970 u38 38) u90 90) u102 102),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2509 49),Z5683,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3233 63),(R Z6686 u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3452,Z6971,(R u65 Z31 65)⟩,⟨(R Z939 u20 20),Z4544,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1832,Z5137,Z1832,Z1832⟩,⟨(R u113 Z2731 113),Z5830,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3690,(R (R Z7223 u18 18) u82 82),(R u15 Z309 15)⟩,⟨Z1259,Z4741,Z1259,Z1259⟩,⟨(R u106 Z2112 106),(R Z5376 u86 86),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u113 Z2946 113),Z6120,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z555 79),Z3874,(R Z7679 u108 108),(R u79 Z555 79)⟩,⟨(R Z1443 u90 90),Z4864,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2329,(R Z5562 u90 90),Z2329,Z2329⟩,⟨(R u63 Z3126 63),Z6448,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z718,Z4186,Z718,Z718⟩,⟨(R Z1630 u24 24),Z4998,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2536 113),(R (R Z5723 u38 38) u102 102),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3254 127),(R (R (R Z6749 u18 18) u68 68) u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3527,Z7032,(R u1 Z90 1)⟩,⟨Z1046,(R (R Z4591 u38 38) u102 102),Z1046,Z1046⟩,⟨Z1886,(R (R Z5162 u38 38) u102 102),Z1886,Z1886⟩,⟨Z2781,Z5871,Z2781,Z2781⟩⟩,⟨⟨(R u40 Z366 40),Z3729,(R (R (R Z7243 u18 18) u82 82) u108 108),(R u40 Z366 40)⟩,⟨Z1300,Z4767,Z1300,Z1300⟩,⟨(R (R u106 Z2183 106) u108 108),(R Z5396 u86 86),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨Z2992,(R (R Z6182 u18 18) u82 82),Z2992,Z2992⟩⟩,⟨⟨Z603,Z4008,Z7738,Z603⟩,⟨Z1495,Z4892,Z1495,Z1495⟩,⟨(R u106 Z2375 106),Z5614,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3194,Z6540,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z741 15),(R Z4308 u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5020,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2575 113),(R (R Z5755 u38 38) u102 102),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3270 63),(R Z6818 u68 68),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z194,Z3572,Z7069,Z194⟩,⟨(R (R Z1098 u18 18) u24 24),(R (R Z4620 u38 38) u102 102),(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨(R u40 Z1981 40),(R (R (R Z5318 u38 38) u86 86) u102 102),(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u127 Z2834 127),(R Z5991 u68 68),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z450 65),Z3769,(R (R (R Z7285 u18 18) u82 82) u108 108),(R u65 Z450 65)⟩,⟨Z1371,Z4808,Z1371,Z1371⟩,⟨Z2231,(R (R Z5479 u38 38) u102 102),Z2231,Z2231⟩,⟨(R u127 Z3051 127),(R (R Z6211 u18 18) u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4070,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1512,Z4919,Z1512,Z1512⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5650,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3215,(R Z6612 u108 108),Z3215,Z3215⟩⟩,⟨⟨Z758,(R Z4410 u90 90),Z758,Z758⟩,⟨Z1786,Z5049,Z1786,Z1786⟩,⟨(R u113 Z2636 113),Z5781,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3317,(R Z6845 u68 68),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3395,(R (R Z6913 u18 18) u82 82),(R u65 Z19 65)⟩,⟨(R u79 Z794 79),Z4502,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1820,(R Z5110 u90 90),Z1820,Z1820⟩,⟨(R u84 Z2688 84),(R (R Z5808 u38 38) u102 102),(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨(R Z270 u38 38),Z3637,(R (R Z7193 u18 18) u82 82),(R Z270 u38 38)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4714,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u40 Z2049 40),(R Z5361 u86 86),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u88 Z2900 88),Z6067,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z512,Z3847,(R Z7481 u108 108),Z512⟩,⟨Z1410,Z4847,Z1410,Z1410⟩,⟨(R Z2268 u42 42),(R Z5545 u90 90),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3101,Z6292,Z3101,Z3101⟩⟩,⟨⟨Z705,(R Z4134 u90 90),Z705,Z705⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z4977 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2524 49),Z5709,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3238 63),Z6706,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3460,Z6980,(R u1 Z36 1)⟩,⟨(R u84 Z949 84),(R (R Z4554 u38 38) u102 102),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u40 Z1836 40),Z5146,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u113 Z2739 113),Z5835,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3699,(R (R Z7227 u18 18) u82 82),(R u79 Z328 79)⟩,⟨Z1280,Z4747,Z1280,Z1280⟩,⟨(R u106 Z2119 106),(R Z5380 u86 86),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u113 Z2955 113),Z6140,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z565,Z3879,Z7687,Z565⟩,⟨Z1470,(R (R Z4868 u38 38) u102 102),Z1470,Z1470⟩,⟨Z2343,(R Z5574 u90 90),Z2343,Z2343⟩,⟨(R u127 Z3151 127),Z6482,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z722,(R Z4270 u86 86),Z722,Z722⟩,⟨Z1645,Z5006,Z1645,Z1645⟩,⟨Z2541,Z5730,Z2541,Z2541⟩,⟨(R u127 Z3258 127),(R (R (R Z6754 u18 18) u68 68) u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3538,(R (R Z7038 u18 18) u82 82),(R u65 Z126 65)⟩,⟨Z1065,(R (R Z4601 u38 38) u102 102),Z1065,Z1065⟩,⟨Z1911,Z5170,Z1911,Z1911⟩,⟨(R (R Z2802 u86 86) u102 102),Z5914,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z3742,(R (R Z7247 u18 18) u82 82),(R (R Z401 u68 68) u104 104)⟩,⟨(R Z1309 u18 18),(R Z4788 u86 86),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨(R u106 Z2187 106),(R Z5411 u86 86),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u106 Z3003 106),(R (R Z6188 u18 18) u82 82),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),(R (R Z4016 u38 38) u102 102),Z7852,(R (R Z615 u68 68) u108 108)⟩,⟨Z1500,Z4899,Z1500,Z1500⟩,⟨Z2384,(R (R Z5620 u38 38) u102 102),Z2384,Z2384⟩,⟨Z3198,Z6556,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z745 79),Z4346,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z5025 u38 38) u102 102),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u49 Z2598 49),(R (R Z5759 u38 38) u102 102),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3274 63),(R (R Z6824 u68 68) u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3579,(R Z7123 u108 108),(R u65 Z221 65)⟩,⟨Z1141,Z4636,Z1141,Z1141⟩,⟨Z2015,(R (R Z5330 u86 86) u90 90),Z2015,Z2015⟩,⟨(R u127 Z2846 127),(R Z6007 u68 68),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z460,Z3793,(R (R Z7289 u18 18) u82 82),Z460⟩,⟨Z1383,(R (R (R Z4817 u38 38) u90 90) u102 102),Z1383,Z1383⟩,⟨(R Z2238 u108 108),(R (R (R Z5512 u38 38) u90 90) u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3062 127),(R (R (R Z6216 u18 18) u82 82) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z669,Z4078,Z669,Z669⟩,⟨Z1516,(R Z4941 u86 86),Z1516,Z1516⟩,⟨(R u40 Z2465 40),Z5658,(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨Z3219,(R Z6656 u108 108),Z3219,Z3219⟩⟩,⟨⟨(R u15 Z762 15),Z4430,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1796,Z5054,Z1796,Z1796⟩,⟨Z2661,Z5785,Z2661,Z2661⟩,⟨Z3323,(R Z6881 u68 68),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3418,Z6921,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4514,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 Z1824 40),(R (R Z5118 u38 38) u102 102),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u84 Z2692 84),(R (R Z5812 u38 38) u102 102),(R u84 Z2692 84),(R u84 Z2692 84)⟩⟩,⟨⟨(R Z294 u86 86),Z3644,(R (R Z7199 u18 18) u82 82),(R Z294 u86 86)⟩,⟨(R u88 Z1218 88),Z4722,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u40 (R Z2053 u38 38) 40),(R Z5365 u86 86),(R u40 (R Z2053 u38 38) 40),(R u40 (R Z2053 u38 38) 40)⟩,⟨(R u49 Z2920 49),(R Z6083 u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z519 15),Z3860,Z7639,(R u15 Z519 15)⟩,⟨Z1427,Z4855,Z1427,Z1427⟩,⟨Z2303,(R Z5550 u90 90),Z2303,Z2303⟩,⟨Z3115,Z6328,Z3115,Z3115⟩⟩,⟨⟨Z709,(R (R Z4153 u38 38) u102 102),Z709,Z709⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z4982 u38 38) u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2528 113),Z5714,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3244 63),(R Z6727 u68 68),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3467,Z6988,(R u1 Z42 1)⟩,⟨Z969,Z4568,Z969,Z969⟩,⟨(R (R Z1865 u104 104) u108 108),Z5152,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2750,Z5859,Z2750,Z2750⟩⟩,⟨⟨(R u79 Z340 79),Z3706,(R (R Z7234 u18 18) u82 82),(R u79 Z340 79)⟩,⟨(R Z1286 u90 90),Z4755,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u106 Z2169 106),(R (R (R Z5385 u38 38) u86 86) u102 102),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z2965,(R Z6152 u108 108),Z2965,Z2965⟩⟩,⟨⟨Z581,Z3883,Z7702,Z581⟩,⟨Z1480,(R (R Z4873 u38 38) u102 102),Z1480,Z1480⟩,⟨Z2348,Z5598,Z2348,Z2348⟩,⟨(R u127 Z3162 127),Z6492,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4279 u38 38) u86 86) u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u88 Z1650 88),Z5011,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2546 49),Z5745,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3262 127),(R (R (R (R Z6759 u18 18) u68 68) u82 82) u108 108),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3543,(R (R Z7043 u18 18) u82 82),(R u65 Z130 65)⟩,⟨(R Z1072 u86 86),(R (R Z4605 u38 38) u102 102),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z1918 u102 102),Z5184,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2806,(R Z5959 u68 68),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z426 1),Z3756,(R (R Z7255 u18 18) u82 82),(R u1 Z426 1)⟩,⟨Z1343,(R Z4793 u86 86),Z1343,Z1343⟩,⟨Z2193,(R Z5417 u86 86),Z2193,Z2193⟩,⟨Z3018,(R (R Z6195 u18 18) u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z621 15),Z4042,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1504,Z4903,Z1504,Z1504⟩,⟨(R u106 Z2393 106),(R (R Z5624 u38 38) u102 102),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3202,Z6580,Z3202,Z3202⟩⟩,⟨⟨(R u79 Z749 79),(R Z4374 u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u106 Z1752 106),Z5032,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2621 113),Z5765,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3294 127),(R Z6830 u68 68),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3596,(R (R Z7176 u18 18) u82 82),(R u65 Z232 65)⟩,⟨(R Z1154 u24 24),Z4676,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2025 u104 104),(R (R Z5337 u86 86) u90 90),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2852 127),(R (R Z6012 u68 68) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z476,Z3800,Z7296,Z476⟩,⟨Z1390,(R Z4825 u90 90),Z1390,Z1390⟩,⟨Z2248,(R Z5521 u90 90),Z2248,Z2248⟩,⟨Z3074,(R (R Z6222 u18 18) u82 82),Z3074,Z3074⟩⟩,⟨⟨Z688,(R (R Z4088 u38 38) u102 102),Z688,Z688⟩,⟨Z1520,(R Z4948 u86 86),Z1520,Z1520⟩,⟨(R u40 Z2469 40),Z5669,(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨Z3223,Z6672,Z3223,Z3223⟩⟩,⟨⟨(R u15 Z766 15),Z4456,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1800,(R Z5077 u86 86),Z1800,Z1800⟩,⟨(R Z2671 u20 20),(R (R Z5790 u38 38) u102 102),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3327,Z6889,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3434,Z6935,(R u65 Z27 65)⟩,⟨Z917,Z4524,Z917,Z917⟩,⟨Z1828,Z5128,Z1828,Z1828⟩,⟨(R u49 Z2706 49),(R (R Z5816 u38 38) u102 102),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3665,(R (R Z7216 u18 18) u82 82),(R (R Z298 u86 86) u102 102)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z4735 u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z2105 u42 42),(R Z5371 u86 86),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u49 Z2930 49),(R (R Z6104 u18 18) u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z544 79),Z3864,Z7643,(R u79 Z544 79)⟩,⟨(R u84 Z1437 84),(R (R Z4859 u38 38) u102 102),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2318,(R (R (R Z5555 u38 38) u90 90) u102 102),Z2318,Z2318⟩,⟨(R Z3121 u108 108),Z6408,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z714,Z4170,Z714,Z714⟩,⟨Z1606,Z4988,Z1606,Z1606⟩,⟨(R u113 Z2532 113),(R (R Z5719 u38 38) u102 102),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3250 127),(R Z6737 u68 68),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3517,(R Z7027 u108 108),(R u65 Z70 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z4582,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R Z5157 u38 38) u102 102),(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,⟨Z2768,Z5865,Z2768,Z2768⟩⟩,⟨⟨(R u79 Z346 79),Z3724,(R (R Z7238 u18 18) u82 82),(R u79 Z346 79)⟩,⟨Z1292,(R (R Z4759 u38 38) u102 102),Z1292,Z1292⟩,⟨(R u106 Z2179 106),(R (R (R Z5389 u38 38) u86 86) u102 102),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2978,(R (R Z6170 u18 18) u82 82),Z2978,Z2978⟩⟩,⟨⟨Z589,Z3978,(R Z7726 u108 108),Z589⟩,⟨Z1491,Z4880,Z1491,Z1491⟩,⟨Z2364,Z5605,Z2364,Z2364⟩,⟨(R u127 Z3166 127),Z6522,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4298 u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5016,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2569 113),Z5750,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3266 63),(R (R (R Z6763 u18 18) u68 68) u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3561,(R (R Z7050 u18 18) u82 82),(R Z164 u20 20)⟩,⟨Z1085,(R (R Z4610 u38 38) u102 102),Z1085,Z1085⟩,⟨Z1923,Z5190,Z1923,Z1923⟩,⟨(R u63 Z2815 63),(R (R (R Z5964 u18 18) u68 68) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z441 65),Z3762,(R (R Z7269 u18 18) u82 82),(R u65 Z441 65)⟩,⟨Z1364,(R Z4797 u86 86),Z1364,Z1364⟩,⟨Z2212,Z5465,Z2212,Z2212⟩,⟨(R u63 Z3037 63),(R (R Z6202 u18 18) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4060 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1508,Z4911,Z1508,Z1508⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5639,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3211,Z6588,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z753 79),(R Z4400 u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1765,Z5043,Z1765,Z1765⟩,⟨(R u113 Z2632 113),Z5777,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3298 127),(R Z6836 u68 68),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3616,(R (R (R Z7183 u18 18) u82 82) u108 108),(R u65 Z239 65)⟩,⟨(R u88 Z1161 88),Z4688,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u40 Z2035 40),(R (R (R Z5343 u38 38) u86 86) u102 102),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u40 Z2865 40),(R Z6019 u68 68),(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨Z486,Z3817,Z7412,Z486⟩,⟨Z1395,Z4832,Z1395,Z1395⟩,⟨Z2252,(R Z5532 u90 90),Z2252,Z2252⟩,⟨Z3087,(R (R Z6227 u18 18) u82 82),Z3087,Z3087⟩⟩,⟨⟨Z692,Z4104,Z692,Z692⟩,⟨Z1542,(R (R Z4957 u38 38) u102 102),Z1542,Z1542⟩,⟨(R (R Z2502 u104 104) u108 108),(R (R Z5676 u38 38) u102 102),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3227,(R Z6679 u108 108),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z786 79),Z4466,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1810,(R Z5084 u86 86),Z1810,Z1810⟩,⟨Z2679,(R (R Z5794 u38 38) u102 102),Z2679,Z2679⟩,⟨Z3353,(R (R Z6901 u18 18) u82 82),Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3375,(R (R Z6907 u18 18) u82 82),(R u1 Z9 1)⟩,⟨(R u79 Z791 79),Z4492,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1817,(R Z5104 u90 90),Z1817,Z1817⟩,⟨Z2684,(R (R Z5805 u38 38) u102 102),Z2684,Z2684⟩⟩,⟨⟨Z261,Z3632,(R (R Z7190 u18 18) u82 82),Z261⟩,⟨Z1171,Z4704,Z1171,Z1171⟩,⟨(R u40 Z2040 40),(R (R (R Z5354 u38 38) u86 86) u102 102),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u88 Z2892 88),(R (R Z6036 u18 18) u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u106 Z500 106),Z3830,(R Z7439 u108 108),(R u106 Z500 106)⟩,⟨Z1404,(R (R Z4840 u38 38) u102 102),Z1404,Z1404⟩,⟨(R Z2263 u42 42),(R Z5541 u90 90),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3096,Z6256,Z3096,Z3096⟩⟩,⟨⟨Z697,Z4116,Z697,Z697⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z4973 u90 90),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2514 49),Z5701,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3234 63),(R Z6688 u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3455,(R Z6977 u108 108),(R u65 Z32 65)⟩,⟨(R Z940 u20 20),Z4546,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1833,Z5138,Z1833,Z1833⟩,⟨(R u113 Z2732 113),Z5832,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3691,(R (R Z7224 u18 18) u82 82),(R u15 Z315 15)⟩,⟨Z1260,(R (R Z4742 u38 38) u102 102),Z1260,Z1260⟩,⟨(R u106 Z2113 106),(R Z5377 u86 86),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u113 Z2947 113),Z6132,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z556 79),Z3875,(R Z7680 u108 108),(R u79 Z556 79)⟩,⟨Z1447,Z4865,Z1447,Z1447⟩,⟨Z2330,(R Z5563 u90 90),Z2330,Z2330⟩,⟨(R u63 Z3127 63),(R Z6474 u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z719,(R (R Z4258 u86 86) u90 90),Z719,Z719⟩,⟨(R Z1631 u24 24),Z5002,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2537 113),(R (R Z5724 u38 38) u102 102),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3255 127),(R (R (R Z6751 u18 18) u68 68) u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3528,Z7035,(R u1 Z91 1)⟩,⟨Z1048,(R (R Z4592 u38 38) u102 102),Z1048,Z1048⟩,⟨(R Z1892 u38 38),(R (R Z5163 u38 38) u102 102),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2790,Z5872,Z2790,Z2790⟩⟩,⟨⟨(R Z374 u24 24),Z3735,(R (R Z7244 u18 18) u82 82),(R Z374 u24 24)⟩,⟨Z1301,(R (R Z4785 u86 86) u90 90),Z1301,Z1301⟩,⟨(R (R u106 Z2184 106) u108 108),(R Z5404 u86 86),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u106 Z2994 106),(R (R Z6184 u18 18) u82 82),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R Z612 u68 68),Z4009,(R Z7760 u108 108),(R Z612 u68 68)⟩,⟨Z1496,Z4894,Z1496,Z1496⟩,⟨Z2377,Z5615,Z2377,Z2377⟩,⟨Z3195,Z6548,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z742 79),(R Z4310 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5021 u38 38) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2593 u82 82),(R (R Z5756 u38 38) u102 102),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u63 Z3271 63),(R Z6819 u68 68),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3574,Z7070,(R u1 Z200 1)⟩,⟨(R Z1100 u24 24),Z4628,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z1989,(R (R Z5327 u86 86) u90 90),Z1989,Z1989⟩,⟨(R u127 Z2837 127),(R Z5992 u68 68),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z452 65),Z3771,(R (R (R Z7286 u18 18) u82 82) u108 108),(R u65 Z452 65)⟩,⟨Z1377,(R Z4813 u90 90),Z1377,Z1377⟩,⟨Z2235,(R Z5509 u90 90),Z2235,Z2235⟩,⟨(R u127 Z3056 127),(R (R Z6212 u18 18) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4072,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1513,Z4920,Z1513,Z1513⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5651,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3216,Z6616,Z3216,Z3216⟩⟩,⟨⟨(R u15 Z759 15),(R Z4418 u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1787,Z5051,Z1787,Z1787⟩,⟨Z2645,Z5782,Z2645,Z2645⟩,⟨Z3318,(R (R Z6851 u68 68) u108 108),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3397,(R (R Z6914 u18 18) u82 82),(R u65 Z20 65)⟩,⟨Z810,Z4506,Z810,Z810⟩,⟨Z1821,(R Z5111 u90 90),Z1821,Z1821⟩,⟨(R u84 Z2689 84),(R (R Z5809 u38 38) u102 102),(R u84 Z2689 84),(R u84 Z2689 84)⟩⟩,⟨⟨(R Z272 u38 38),Z3639,(R (R Z7194 u18 18) u82 82),(R Z272 u38 38)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4716,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u40 Z2050 40),(R Z5362 u86 86),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u88 Z2903 88),Z6071,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u15 Z513 15),Z3848,Z7567,(R u15 Z513 15)⟩,⟨Z1413,Z4849,Z1413,Z1413⟩,⟨Z2295,(R Z5546 u90 90),Z2295,Z2295⟩,⟨Z3108,Z6300,Z3108,Z3108⟩⟩,⟨⟨Z706,Z4138,Z706,Z706⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z4978 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2525 113),Z5711,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3239 63),(R Z6713 u68 68),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3462,Z6981,(R u1 Z37 1)⟩,⟨(R u84 Z950 84),(R (R Z4556 u38 38) u102 102),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u40 Z1837 40),Z5147,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u113 Z2743 113),Z5853,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3701,(R (R Z7228 u18 18) u82 82),(R u79 Z331 79)⟩,⟨(R Z1282 u90 90),Z4748,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2135,(R Z5381 u86 86),Z2135,Z2135⟩,⟨(R u113 Z2956 113),Z6146,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z569,Z3880,(R Z7692 u108 108),Z569⟩,⟨Z1471,(R (R Z4870 u38 38) u102 102),Z1471,Z1471⟩,⟨Z2344,(R Z5577 u90 90),Z2344,Z2344⟩,⟨(R u127 Z3152 127),Z6483,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z723,(R Z4274 u86 86),Z723,Z723⟩,⟨(R u88 Z1646 88),Z5008,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2542 49),Z5739,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3259 127),(R (R (R Z6755 u18 18) u68 68) u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3539,(R (R Z7040 u18 18) u82 82),(R u65 Z127 65)⟩,⟨Z1069,(R (R Z4602 u38 38) u102 102),Z1069,Z1069⟩,⟨Z1912,Z5179,Z1912,Z1912⟩,⟨(R (R Z2803 u86 86) u102 102),Z5930,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨Z406,Z3743,(R (R Z7248 u18 18) u82 82),Z406⟩,⟨(R Z1310 u18 18),(R Z4789 u86 86),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R (R u106 Z2188 106) u108 108),(R Z5412 u86 86),(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u106 Z3005 106),(R (R Z6190 u18 18) u82 82),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z4018,(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨Z1501,Z4900,Z1501,Z1501⟩,⟨(R u106 Z2386 106),(R (R Z5621 u38 38) u102 102),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3199,Z6559,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z746 79),Z4348,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1735 u38 38),(R (R Z5026 u38 38) u102 102),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2607 49),(R (R Z5760 u38 38) u102 102),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨(R u127 Z3291 127),(R Z6825 u68 68),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3589,(R Z7163 u108 108),(R u65 Z225 65)⟩,⟨(R Z1150 u24 24),Z4638,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2016,(R (R (R (R Z5331 u38 38) u86 86) u90 90) u102 102),Z2016,Z2016⟩,⟨(R u127 Z2847 127),(R Z6008 u68 68),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z462,Z3794,(R (R Z7290 u18 18) u82 82),Z462⟩,⟨Z1387,(R Z4818 u90 90),Z1387,Z1387⟩,⟨(R Z2240 u108 108),(R Z5517 u90 90),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3063 127),(R (R Z6218 u18 18) u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z671,Z4081,Z671,Z671⟩,⟨Z1517,(R Z4942 u86 86),Z1517,Z1517⟩,⟨Z2466,Z5660,Z2466,Z2466⟩,⟨Z3220,Z6659,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4436 u38 38) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1797,Z5056,Z1797,Z1797⟩,⟨Z2664,Z5786,Z2664,Z2664⟩,⟨Z3324,(R Z6882 u68 68),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3420,Z6929,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4518 u38 38) u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u40 Z1825 40),Z5124,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u84 Z2693 84),(R (R Z5813 u38 38) u102 102),(R u84 Z2693 84),(R u84 Z2693 84)⟩⟩,⟨⟨(R Z295 u102 102),Z3647,(R (R Z7200 u18 18) u82 82),(R Z295 u102 102)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z4726,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2083,(R Z5367 u86 86),Z2083,Z2083⟩,⟨(R u49 Z2921 49),(R Z6084 u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z531 15),Z3861,Z7640,(R u15 Z531 15)⟩,⟨(R u84 Z1428 84),Z4856,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2304,(R (R (R Z5551 u38 38) u90 90) u102 102),Z2304,Z2304⟩,⟨(R Z3118 u108 108),(R Z6332 u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z711,(R (R Z4154 u38 38) u102 102),Z711,Z711⟩,⟨(R u127 (R u79 Z1595 79) 127),Z4983,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2529 113),Z5715,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3247 63),(R Z6728 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3498,Z6990,(R u1 Z44 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z4574,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),Z5153,(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,⟨Z2753,Z5861,Z2753,Z2753⟩⟩,⟨⟨(R u79 Z341 79),Z3716,(R (R Z7235 u18 18) u82 82),(R u79 Z341 79)⟩,⟨Z1287,Z4756,Z1287,Z1287⟩,⟨(R u106 Z2170 106),(R (R (R Z5386 u38 38) u86 86) u102 102),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2966,Z6156,Z2966,Z2966⟩⟩,⟨⟨Z583,Z3884,(R Z7723 u108 108),Z583⟩,⟨Z1481,(R (R Z4874 u38 38) u102 102),Z1481,Z1481⟩,⟨Z2351,(R (R Z5599 u38 38) u102 102),Z2351,Z2351⟩,⟨(R u127 Z3163 127),Z6500,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4290 u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u88 Z1652 88),(R (R Z5012 u38 38) u102 102),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u49 Z2547 49),Z5747,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3263 127),(R (R (R Z6760 u18 18) u68 68) u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3553,(R (R Z7044 u18 18) u82 82),(R Z139 u68 68)⟩,⟨(R Z1074 u86 86),(R (R Z4606 u38 38) u102 102),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z1919 u102 102),Z5187,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2808 63),(R Z5960 u68 68),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z434 65),Z3758,(R (R Z7256 u18 18) u82 82),(R u65 Z434 65)⟩,⟨Z1350,(R Z4794 u86 86),Z1350,Z1350⟩,⟨Z2197,(R Z5419 u90 90),Z2197,Z2197⟩,⟨(R u63 Z3024 63),(R (R Z6196 u18 18) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4046,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1505,(R Z4905 u86 86),Z1505,Z1505⟩,⟨(R Z2398 u102 102),Z5628,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3203,(R Z6582 u108 108),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z750 79),(R Z4382 u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u106 Z1753 106),Z5033,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2622 113),Z5766,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3295 127),(R Z6833 u68 68),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3613,(R (R Z7177 u18 18) u82 82),(R u65 Z233 65)⟩,⟨(R u88 Z1156 88),Z4678,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2027 u104 104),(R (R Z5339 u86 86) u90 90),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2855,(R Z6014 u68 68),Z2855,Z2855⟩⟩,⟨⟨(R Z481 u42 42),Z3811,Z7332,(R Z481 u42 42)⟩,⟨Z1392,Z4827,Z1392,Z1392⟩,⟨Z2249,(R Z5522 u90 90),Z2249,Z2249⟩,⟨Z3079,(R (R Z6223 u18 18) u82 82),Z3079,Z3079⟩⟩,⟨⟨Z689,Z4092,Z689,Z689⟩,⟨Z1529,(R Z4949 u86 86),Z1529,Z1529⟩,⟨(R u40 Z2471 40),(R (R Z5672 u38 38) u102 102),(R u40 Z2471 40),(R u40 Z2471 40)⟩,⟨Z3224,(R Z6675 u108 108),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z767 15),Z4458,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1801,(R Z5078 u86 86),Z1801,Z1801⟩,⟨(R Z2672 u20 20),(R (R Z5791 u38 38) u102 102),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3328,Z6890,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3437,(R Z6941 u108 108),(R u65 Z28 65)⟩,⟨Z935,Z4530,Z935,Z935⟩,⟨(R u40 Z1829 40),(R (R Z5129 u38 38) u102 102),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u49 Z2707 49),Z5824,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3668,(R (R Z7217 u18 18) u82 82),(R (R Z299 u86 86) u102 102)⟩,⟨Z1235,(R Z4737 u90 90),Z1235,Z1235⟩,⟨(R Z2107 u42 42),(R Z5372 u86 86),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u49 Z2932 49),Z6108,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z545 79),Z3866,Z7657,(R u79 Z545 79)⟩,⟨(R u84 Z1438 84),Z4860,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2319,(R (R (R Z5556 u38 38) u90 90) u102 102),Z2319,Z2319⟩,⟨(R Z3122 u108 108),Z6412,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z715,Z4174,Z715,Z715⟩,⟨(R Z1627 u24 24),Z4989,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2533 113),(R (R Z5720 u38 38) u102 102),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3251 127),(R Z6744 u68 68),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3521,(R Z7028 u108 108),(R (R Z87 u68 68) u82 82)⟩,⟨(R u84 (R (R Z1020 u68 68) u82 82) 84),Z4584,(R u84 (R (R Z1020 u68 68) u82 82) 84),(R u84 (R (R Z1020 u68 68) u82 82) 84)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u108 108),(R (R Z5159 u38 38) u102 102),(R (R (R Z1870 u68 68) u104 104) u108 108),(R (R (R Z1870 u68 68) u104 104) u108 108)⟩,⟨(R Z2774 u38 38),Z5867,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z349,Z3725,(R (R Z7239 u18 18) u82 82),Z349⟩,⟨Z1294,Z4763,Z1294,Z1294⟩,⟨(R u106 Z2180 106),(R Z5393 u86 86),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R Z2986 u42 42),(R (R Z6172 u18 18) u82 82),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z590,(R Z3986 u86 86),Z7731,Z590⟩,⟨Z1492,Z4881,Z1492,Z1492⟩,⟨(R (R Z2369 u38 38) u42 42),Z5606,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3175,Z6528,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z735 15),(R Z4300 u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5017,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2570 113),Z5751,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3267 63),(R Z6781 u68 68),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3563,(R (R Z7051 u18 18) u82 82),(R Z165 u20 20)⟩,⟨Z1086,(R (R Z4612 u38 38) u102 102),Z1086,Z1086⟩,⟨Z1977,Z5191,Z1977,Z1977⟩,⟨(R u63 Z2821 63),(R Z5982 u68 68),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u65 Z446 65),Z3763,(R (R Z7270 u18 18) u82 82),(R u65 Z446 65)⟩,⟨Z1366,(R Z4798 u86 86),Z1366,Z1366⟩,⟨Z2214,(R (R Z5473 u38 38) u102 102),Z2214,Z2214⟩,⟨(R u127 Z3045 127),(R (R Z6203 u18 18) u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4064,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1509,(R (R Z4912 u38 38) u102 102),Z1509,Z1509⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5647,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3212,Z6590,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z754 79),(R Z4402 u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1783,Z5045,Z1783,Z1783⟩,⟨(R u113 Z2633 113),Z5778,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3299 127),(R Z6837 u68 68),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨Z244,Z3617,(R (R Z7185 u18 18) u82 82),Z244⟩,⟨(R u88 Z1162 88),Z4692,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u40 Z2036 40),(R Z5348 u86 86),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u40 Z2871 40),(R Z6026 u68 68),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u106 Z489 106),Z3823,Z7423,(R u106 Z489 106)⟩,⟨Z1397,Z4834,Z1397,Z1397⟩,⟨Z2259,(R (R (R Z5533 u38 38) u90 90) u102 102),Z2259,Z2259⟩,⟨Z3091,(R (R Z6228 u18 18) u82 82),Z3091,Z3091⟩⟩,⟨⟨Z693,Z4106,Z693,Z693⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z4966 u90 90),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R Z2503 u108 108),(R (R Z5677 u38 38) u102 102),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3228,(R Z6680 u108 108),Z3228,Z3228⟩⟩,⟨⟨(R u79 Z787 79),Z4470,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1812,(R Z5086 u86 86),Z1812,Z1812⟩,⟨(R u84 Z2680 84),(R (R Z5795 u38 38) u102 102),(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3355,(R (R Z6902 u18 18) u82 82),Z3355,Z3355⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3376,(R (R Z6908 u18 18) u82 82),(R u1 Z12 1)⟩,⟨(R u79 Z792 79),Z4498,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1818,(R Z5105 u90 90),Z1818,Z1818⟩,⟨(R u84 Z2686 84),(R (R Z5806 u38 38) u102 102),(R u84 Z2686 84),(R u84 Z2686 84)⟩⟩,⟨⟨Z268,Z3633,(R (R Z7191 u18 18) u82 82),Z268⟩,⟨Z1181,Z4706,Z1181,Z1181⟩,⟨(R u40 Z2047 40),(R Z5358 u86 86),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z2896,Z6060,Z2896,Z2896⟩⟩,⟨⟨(R u106 Z503 106),Z3832,Z7442,(R u106 Z503 106)⟩,⟨Z1406,Z4843,Z1406,Z1406⟩,⟨(R Z2264 u42 42),(R (R (R Z5542 u38 38) u90 90) u102 102),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3097,(R Z6276 u108 108),Z3097,Z3097⟩⟩,⟨⟨Z702,Z4118,Z702,Z702⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z4975 u90 90),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u49 Z2515 49),Z5704,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3235 63),Z6700,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3456,Z6978,(R u65 Z34 65)⟩,⟨(R Z941 u20 20),Z4550,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1834,(R (R Z5139 u38 38) u102 102),Z1834,Z1834⟩,⟨(R u113 Z2733 113),Z5833,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3692,(R (R Z7225 u18 18) u82 82),(R u15 Z318 15)⟩,⟨Z1273,Z4743,Z1273,Z1273⟩,⟨(R u106 Z2115 106),(R Z5378 u86 86),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u113 Z2952 113),Z6135,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z557 79),Z3876,Z7683,(R u79 Z557 79)⟩,⟨Z1452,Z4866,Z1452,Z1452⟩,⟨Z2338,(R Z5565 u90 90),Z2338,Z2338⟩,⟨(R u63 Z3128 63),(R Z6475 u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z720,(R Z4262 u86 86),Z720,Z720⟩,⟨(R u88 Z1643 88),(R (R Z5003 u38 38) u102 102),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2538 113),Z5728,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3256 127),(R (R (R Z6752 u18 18) u68 68) u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3531,Z7036,(R u1 Z92 1)⟩,⟨Z1063,(R (R Z4598 u38 38) u102 102),Z1063,Z1063⟩,⟨(R Z1894 u38 38),(R (R Z5164 u38 38) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2800 u102 102),Z5878,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u88 Z382 88),Z3739,(R (R Z7245 u18 18) u82 82),(R u88 Z382 88)⟩,⟨Z1304,(R Z4786 u86 86),Z1304,Z1304⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z5406 u86 86),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u106 Z2997 106),(R (R Z6185 u18 18) u82 82),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z4011,(R Z7788 u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨Z1497,Z4897,Z1497,Z1497⟩,⟨(R u106 Z2380 106),(R (R Z5617 u38 38) u102 102),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3196,(R Z6551 u108 108),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4334 u38 38) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5023 u38 38) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2594,(R (R Z5757 u38 38) u102 102),Z2594,Z2594⟩,⟨(R u63 Z3272 63),(R Z6820 u68 68),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3575,Z7107,(R u1 Z201 1)⟩,⟨(R (R Z1102 u18 18) u24 24),Z4630,(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z1990,(R (R Z5328 u86 86) u90 90),Z1990,Z1990⟩,⟨(R u127 Z2840 127),(R Z5994 u68 68),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z455,Z3773,(R (R Z7287 u18 18) u82 82),Z455⟩,⟨Z1381,(R Z4815 u90 90),Z1381,Z1381⟩,⟨(R Z2236 u108 108),(R Z5510 u90 90),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3057 127),(R (R (R Z6214 u18 18) u82 82) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4074,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1514,(R (R Z4938 u86 86) u90 90),Z1514,Z1514⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5653,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3217,Z6628,Z3217,Z3217⟩⟩,⟨⟨(R u15 Z760 15),Z4422,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1788,Z5052,Z1788,Z1788⟩,⟨Z2647,Z5783,Z2647,Z2647⟩,⟨Z3319,(R Z6853 u68 68),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3412,(R (R Z6915 u18 18) u82 82),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4508,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1822,(R Z5114 u90 90),Z1822,Z1822⟩,⟨Z2690,(R (R Z5810 u38 38) u102 102),Z2690,Z2690⟩⟩,⟨⟨Z275,Z3641,(R (R (R Z7197 u18 18) u82 82) u108 108),Z275⟩,⟨(R u88 Z1216 88),Z4718,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u40 (R Z2051 u38 38) 40),(R Z5363 u86 86),(R u40 (R Z2051 u38 38) 40),(R u40 (R Z2051 u38 38) 40)⟩,⟨(R Z2906 u104 104),Z6079,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u15 Z517 15),Z3854,Z7633,(R u15 Z517 15)⟩,⟨(R u84 Z1425 84),(R (R Z4850 u38 38) u102 102),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2300,(R Z5547 u90 90),Z2300,Z2300⟩,⟨Z3110,Z6312,Z3110,Z3110⟩⟩,⟨⟨Z707,Z4142,Z707,Z707⟩,⟨(R u63 (R u15 Z1572 15) 63),Z4980,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2526 113),Z5712,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3241 63),(R (R (R Z6714 u18 18) u68 68) u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3463,Z6986,(R u1 Z39 1)⟩,⟨(R u84 Z951 84),Z4558,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1838,(R (R Z5148 u38 38) u102 102),Z1838,Z1838⟩,⟨(R u113 Z2744 113),Z5855,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3703,(R (R Z7229 u18 18) u82 82),(R u79 Z334 79)⟩,⟨(R Z1283 u90 90),Z4749,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u106 Z2167 106),(R (R (R Z5382 u38 38) u86 86) u102 102),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u113 Z2958 113),Z6148,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z579,Z3881,Z7694,Z579⟩,⟨Z1478,(R (R Z4871 u38 38) u102 102),Z1478,Z1478⟩,⟨Z2345,(R Z5581 u90 90),Z2345,Z2345⟩,⟨(R u127 Z3153 127),Z6487,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4276 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u88 Z1647 88),Z5009,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2543 49),Z5741,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3260 127),(R (R (R Z6756 u18 18) u68 68) u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3540,(R (R Z7041 u18 18) u82 82),(R u65 Z128 65)⟩,⟨(R Z1070 u86 86),(R (R Z4603 u38 38) u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1913,Z5180,Z1913,Z1913⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z5954 u68 68),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z414 1),Z3745,(R (R (R Z7252 u18 18) u82 82) u108 108),(R u1 Z414 1)⟩,⟨Z1311,(R (R (R Z4790 u38 38) u86 86) u102 102),Z1311,Z1311⟩,⟨Z2189,(R Z5413 u86 86),Z2189,Z2189⟩,⟨(R u106 Z3008 106),(R (R Z6192 u18 18) u82 82),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z4034,(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨Z1502,Z4901,Z1502,Z1502⟩,⟨(R u106 Z2387 106),(R (R Z5622 u38 38) u102 102),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3200,Z6568,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z747 79),Z4364,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1736 u42 42),(R (R Z5027 u38 38) u102 102),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2609 49),Z5762,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u127 Z3292 127),(R Z6826 u68 68),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3591,(R (R Z7173 u18 18) u82 82),(R u65 Z226 65)⟩,⟨(R Z1151 u24 24),Z4644,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2019,(R (R Z5334 u86 86) u90 90),Z2019,Z2019⟩,⟨(R u127 Z2849 127),(R (R Z6010 u68 68) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z471,Z3797,(R (R Z7291 u18 18) u82 82),Z471⟩,⟨Z1388,(R Z4822 u90 90),Z1388,Z1388⟩,⟨Z2241,(R Z5518 u90 90),Z2241,Z2241⟩,⟨Z3068,(R (R Z6219 u18 18) u82 82),Z3068,Z3068⟩⟩,⟨⟨Z678,Z4084,Z678,Z678⟩,⟨Z1518,(R (R (R Z4943 u38 38) u86 86) u102 102),Z1518,Z1518⟩,⟨Z2467,Z5662,Z2467,Z2467⟩,⟨Z3221,Z6660,Z3221,Z3221⟩⟩,⟨⟨(R u15 Z764 15),Z4450,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1798,(R (R Z5074 u86 86) u90 90),Z1798,Z1798⟩,⟨Z2668,Z5787,Z2668,Z2668⟩,⟨Z3325,(R (R Z6884 u18 18) u82 82),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3432,Z6931,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4520 u38 38) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1826,Z5125,Z1826,Z1826⟩,⟨Z2694,(R (R Z5814 u38 38) u102 102),Z2694,Z2694⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3651,(R (R Z7201 u18 18) u82 82),(R (R Z296 u86 86) u102 102)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z4730,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2096,(R Z5368 u86 86),Z2096,Z2096⟩,⟨(R u49 Z2927 49),Z6096,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z539 79),Z3862,Z7641,(R u79 Z539 79)⟩,⟨(R u84 Z1429 84),Z4857,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2313,(R (R (R Z5553 u38 38) u90 90) u102 102),Z2313,Z2313⟩,⟨Z3119,Z6336,Z3119,Z3119⟩⟩,⟨⟨Z712,(R (R Z4155 u38 38) u102 102),Z712,Z712⟩,⟨(R u127 (R u79 Z1598 79) 127),Z4985,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2530 113),Z5716,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3248 127),(R Z6730 u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3500,Z7013,(R u65 Z66 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4576,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R (R Z1867 u68 68) u104 104),Z5155,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2757,Z5863,Z2757,Z2757⟩⟩,⟨⟨(R u79 Z343 79),Z3719,(R (R Z7236 u18 18) u82 82),(R u79 Z343 79)⟩,⟨Z1289,Z4757,Z1289,Z1289⟩,⟨(R u106 Z2171 106),(R (R (R Z5387 u38 38) u86 86) u102 102),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2969,Z6159,Z2969,Z2969⟩⟩,⟨⟨Z585,Z3885,(R Z7724 u108 108),Z585⟩,⟨Z1482,(R (R Z4875 u38 38) u102 102),Z1482,Z1482⟩,⟨Z2352,Z5600,Z2352,Z2352⟩,⟨(R u127 Z3164 127),Z6504,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4292 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1655,Z5013,Z1655,Z1655⟩,⟨(R u49 Z2549 49),Z5748,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3264,(R (R (R Z6761 u18 18) u68 68) u82 82),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z159,Z3559,(R (R (R Z7048 u18 18) u82 82) u108 108),Z159⟩,⟨Z1075,(R (R Z4607 u38 38) u102 102),Z1075,Z1075⟩,⟨(R Z1920 u102 102),Z5188,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2811 63),(R (R (R Z5962 u18 18) u68 68) u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z437 65),Z3759,(R (R Z7263 u18 18) u82 82),(R u65 Z437 65)⟩,⟨Z1355,(R Z4795 u86 86),Z1355,Z1355⟩,⟨Z2198,(R (R Z5455 u38 38) u102 102),Z2198,Z2198⟩,⟨(R u63 Z3025 63),(R (R Z6198 u18 18) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4050,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1506,(R Z4907 u90 90),Z1506,Z1506⟩,⟨Z2401,Z5630,Z2401,Z2401⟩,⟨Z3208,(R Z6583 u108 108),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4386 u38 38) u90 90) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u106 Z1758 106),Z5034,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2623 113),Z5767,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3296 127),(R (R Z6834 u68 68) u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3614,(R (R Z7180 u18 18) u82 82),(R u65 Z237 65)⟩,⟨(R u88 Z1158 88),Z4680,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2028 u104 104),(R Z5341 u86 86),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2859,(R Z6016 u68 68),Z2859,Z2859⟩⟩,⟨⟨(R Z483 u42 42),Z3813,Z7344,(R Z483 u42 42)⟩,⟨Z1393,Z4828,Z1393,Z1393⟩,⟨Z2250,(R (R (R Z5523 u38 38) u90 90) u102 102),Z2250,Z2250⟩,⟨Z3085,(R (R Z6224 u18 18) u82 82),Z3085,Z3085⟩⟩,⟨⟨Z690,Z4098,Z690,Z690⟩,⟨Z1530,(R Z4950 u86 86),Z1530,Z1530⟩,⟨Z2477,(R (R Z5674 u38 38) u102 102),Z2477,Z2477⟩,⟨Z3225,(R Z6676 u108 108),Z3225,Z3225⟩⟩,⟨⟨(R u15 Z768 15),Z4462,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1808,(R (R (R Z5079 u38 38) u86 86) u102 102),Z1808,Z1808⟩,⟨(R Z2673 u20 20),(R (R Z5792 u38 38) u102 102),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3351,(R Z6896 u108 108),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3439,Z6960,(R u65 Z29 65)⟩,⟨Z936,Z4534,Z936,Z936⟩,⟨(R u40 Z1830 40),Z5133,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u49 Z2719 49),Z5826,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z300,Z3670,(R (R Z7218 u18 18) u82 82),Z300⟩,⟨Z1236,Z4738,Z1236,Z1236⟩,⟨(R Z2108 u42 42),(R (R (R Z5373 u38 38) u86 86) u102 102),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u113 Z2940 113),Z6112,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z550 79),Z3868,Z7676,(R u79 Z550 79)⟩,⟨Z1439,Z4862,Z1439,Z1439⟩,⟨Z2326,(R (R (R Z5557 u38 38) u90 90) u102 102),Z2326,Z2326⟩,⟨(R Z3123 u108 108),Z6428,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z716,Z4178,Z716,Z716⟩,⟨(R Z1628 u24 24),Z4990,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2534 113),(R (R Z5721 u38 38) u102 102),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3252 127),(R Z6745 u68 68),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨Z88,Z3524,(R Z7029 u108 108),Z88⟩,⟨Z1023,Z4586,Z1023,Z1023⟩,⟨Z1871,(R (R Z5160 u38 38) u102 102),Z1871,Z1871⟩,⟨(R Z2776 u38 38),Z5869,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z353,Z3726,(R (R Z7240 u18 18) u82 82),Z353⟩,⟨Z1295,Z4764,Z1295,Z1295⟩,⟨(R u106 Z2181 106),(R Z5394 u86 86),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R Z2989 u42 42),(R (R Z6174 u18 18) u82 82),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z591,(R Z3994 u90 90),Z7732,Z591⟩,⟨Z1493,Z4890,Z1493,Z1493⟩,⟨(R (R Z2373 u38 38) u42 42),Z5607,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3177,Z6535,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z737 15),(R Z4302 u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5018,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2572 113),Z5752,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3268 63),(R Z6783 u68 68),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3564,(R (R Z7052 u18 18) u82 82),(R Z166 u20 20)⟩,⟨Z1096,(R (R Z4614 u38 38) u102 102),Z1096,Z1096⟩,⟨(R u40 Z1978 40),Z5192,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u63 Z2824 63),(R Z5984 u68 68),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z447 65),Z3765,(R (R (R Z7283 u18 18) u82 82) u108 108),(R u65 Z447 65)⟩,⟨Z1369,Z4803,Z1369,Z1369⟩,⟨Z2229,(R (R Z5477 u38 38) u102 102),Z2229,Z2229⟩,⟨(R u127 Z3049 127),(R (R Z6204 u18 18) u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4066 u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1510,Z4915,Z1510,Z1510⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5648,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3213,Z6598,Z3213,Z3213⟩⟩,⟨⟨(R u79 Z755 79),(R Z4406 u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1784,Z5046,Z1784,Z1784⟩,⟨(R u113 Z2634 113),Z5779,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3300 127),(R Z6839 u68 68),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨Z247,Z3618,(R (R Z7186 u18 18) u82 82),Z247⟩,⟨(R u88 Z1165 88),Z4694,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u40 Z2037 40),(R Z5350 u86 86),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R Z2881 u24 24),(R Z6028 u68 68),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u106 Z492 106),Z3826,(R Z7429 u108 108),(R u106 Z492 106)⟩,⟨Z1398,Z4835,Z1398,Z1398⟩,⟨Z2260,(R Z5538 u90 90),Z2260,Z2260⟩,⟨Z3093,(R (R Z6230 u18 18) u82 82),Z3093,Z3093⟩⟩,⟨⟨Z694,Z4108,Z694,Z694⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z4968 u90 90),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R Z2504 u104 104),(R (R Z5678 u38 38) u102 102),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3229,(R Z6683 u108 108),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z788 79),Z4474,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1813,(R Z5087 u86 86),Z1813,Z1813⟩,⟨Z2681,(R (R Z5802 u38 38) u102 102),Z2681,Z2681⟩,⟨Z3357,(R (R Z6904 u18 18) u82 82),Z3357,Z3357⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40894 ok40894)
