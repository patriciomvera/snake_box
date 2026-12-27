import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s41214 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2056431) (lf 1062924286098538504) (lf 57349)) (node (lf 86322065875085) (lf 1116999920441557020) (lf 1099008059235991612) (lf 86322065875085)) (node (lf 8657575997) (lf 7895981168451274506268) (lf 8657575997) (lf 8657575997)) (node (lf 15906676933) (lf 630578720997998600) (lf 15906676933) (lf 15906676933))) (node (node (lf 1188963496839159812) (lf 3211559) (lf 1062926485121794060) (lf 1188963496839159812)) (node (lf 125356406571140) (lf 963883583041880142) (lf 125356406571140) (lf 125356406571140)) (node (lf 7315529797) (lf 8043618180232095678508) (lf 7315529797) (lf 7315529797)) (node (lf 7584194605) (lf 945837291984273428) (lf 7584194605) (lf 7584194605))) (node (node (lf 1187857) (lf 3440975) (lf 9003056024455457079316) (lf 1187857)) (node (lf 7583670289) (lf 9150359758868735950864) (lf 7583670289) (lf 7583670289)) (node (lf 51132995510293) (lf 9150548929844295155764) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846315699) (lf 111057050353724) (lf 16846315699) (lf 16846315699))) (node (node (lf 10268893319) (lf 3187075) (lf 8707809056576439468082) (lf 10268893319)) (node (lf 1107986125593821334) (lf 6641602569237720039448) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510321693) (lf 1080981565829988416) (lf 6510321693) (lf 6510321693)) (node (lf 17249018089) (lf 1062964968028889170) (lf 17249018089) (lf 17249018089)))) (node (node (node (lf 1204363) (lf 8657838145) (lf 7231871351402665394188) (lf 1204363)) (node (lf 778273) (lf 1080958476085649452) (lf 8117513256112264724548) (lf 778273)) (node (lf 47834057990151) (lf 837755298235498524) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040911015) (lf 1004418174752014344) (lf 16040911015) (lf 16040911015))) (node (node (lf 1812045835) (lf 3162419) (lf 765693305882492948) (lf 1812045835)) (node (lf 15637880999) (lf 1080981571400237142) (lf 15637880999) (lf 15637880999)) (node (lf 44535523106831) (lf 8855364991469339918380) (lf 44535523106831) (lf 44535523106831)) (node (lf 1957999) (lf 1004411579695415334) (lf 1957999) (lf 1957999))) (node (node (lf 3422724115) (lf 3539287) (lf 909818389563260966) (lf 3422724115)) (node (lf 133603213615283) (lf 8855256889685120040976) (lf 133603213615283) (lf 133603213615283)) (node (lf 15101255833) (lf 1116992771199598646) (lf 15101255833) (lf 15101255833)) (node (lf 112434528969722038816768052) (lf 945863680263340100) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 31338296188937) (lf 13086916643) (lf 7748515317645549535288) (lf 31338296188937)) (node (lf 16711622839) (lf 9297969744653746339864) (lf 16711622839) (lf 16711622839)) (node (lf 794719) (lf 1080977167783460942) (lf 794719) (lf 794719)) (node (lf 16980598971) (lf 6124949611188743929864) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1155205) (lf 3293443) (lf 828739302619283468) (lf 1155205)) (node (lf 1826967) (lf 1116991671687995444) (lf 1098989367538090058) (lf 1826967)) (node (lf 1630345) (lf 1080949679992766492) (lf 1630345) (lf 1630345)) (node (lf 16712016103) (lf 882782499154460684) (lf 16712016103) (lf 16712016103))) (node (node (lf 7453250302387237781643) (lf 3522875) (lf 8707691946493453205524) (lf 7453250302387237781643)) (node (lf 12550758539) (lf 6715299469142098378768) (lf 12550758539) (lf 12550758539)) (node (lf 53331750412305) (lf 9298167914032467279916) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129856946281) (lf 1004423674591936554) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 29138736029715) (lf 3195235) (lf 882798990822244394) (lf 29138736029715)) (node (lf 64325524299827) (lf 1134986279256588304) (lf 64325524299827) (lf 64325524299827)) (node (lf 104575551798932480008470554) (lf 102260219052090) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8121147479) (lf 1004423676470984774) (lf 8121147479) (lf 8121147479))) (node (node (lf 6789122479188201341064) (lf 981891930814890000) (lf 8707854095871248138296) (lf 6789122479188201341064)) (node (lf 138001260109995) (lf 1134990677303099416) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101304993) (lf 1117010363385823316) (lf 15101304993) (lf 15101304993)) (node (lf 114852675792889672658419772) (lf 9002677715489687502856) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 10134560903) (lf 3375385) (lf 882782498147827724) (lf 10134560903)) (node (lf 15100813469) (lf 963877535123947578) (lf 9003002015344788996178) (lf 15100813469)) (node (lf 1053962173398212802) (lf 8264952087519248678956) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8255266891) (lf 1062972117002059788) (lf 8255266891) (lf 8255266891))) (node (node (lf 774698310208405636) (lf 3211591) (lf 7748524305053594992660) (lf 774698310208405636)) (node (lf 11611234445) (lf 702640712344371216) (lf 11611234445) (lf 11611234445)) (node (lf 133605361377491) (lf 981883680853590068) (lf 133605361377491) (lf 133605361377491)) (node (lf 140753663541480) (lf 122607895019576) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 99516339626131) (lf 3441009) (lf 97861904072754) (lf 99516339626131)) (node (lf 134702591025301) (lf 8265123208911926280208) (lf 134702591025301) (lf 134702591025301)) (node (lf 9224371956382669815962) (lf 9298239979323086733370) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 66528306077753) (lf 1098989367538212938) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14698111115) (lf 1080971123154092056) (lf 111056043720764) (lf 14698111115)) (node (lf 35738221977645) (lf 9150548914451132366872) (lf 35738221977645) (lf 35738221977645)) (node (lf 1990891) (lf 9150593984532266614870) (lf 1990891) (lf 1990891)) (node (lf 1153060609204256988) (lf 8707691939896383438856) (lf 1153060609204256988) (lf 1153060609204256988))))) (node (node (node (node (lf 90119) (lf 1958111) (lf 9003001974662858768392) (lf 90119)) (node (lf 121506840682645) (lf 819749694678155308) (lf 9002902928456405270596) (lf 121506840682645)) (node (lf 581699) (lf 9150359765465805717532) (lf 581699) (lf 581699)) (node (lf 1876165) (lf 1004393985495842824) (lf 1876165) (lf 1876165))) (node (node (lf 10268778631) (lf 3326247) (lf 8707854071681992327180) (lf 10268778631)) (node (lf 10847144912192639614982) (lf 1117005970372755534) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7315529741) (lf 9297996777246626889772) (lf 7315529741) (lf 7315529741)) (node (lf 132507057873069) (lf 1044916484390510612) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5435957261) (lf 3211601) (lf 8707664934791293583398) (lf 5435957261)) (node (lf 167133283975184) (lf 810727102059282448) (lf 167133283975184) (lf 167133283975184)) (node (lf 65426781003847) (lf 9298140896832749518900) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727597867123) (lf 122610311200828) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14429642899) (lf 3391869) (lf 9003056040948131495986) (lf 14429642899)) (node (lf 66524279136309) (lf 774702704428941336) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725718556701) (lf 1080983764853276736) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056315) (lf 1044956066809110620) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1089541) (lf 17249018097) (lf 765688906493804556) (lf 1089541)) (node (lf 778267) (lf 1116999921515298860) (lf 8560280149878373056580) (lf 778267)) (node (lf 12027664488512300269574) (lf 9297996768450533867548) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9076870068535266164902) (lf 1062972116733624328) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5033287691) (lf 3309875) (lf 801722101559345172) (lf 5033287691)) (node (lf 1908873) (lf 1080983770423492698) (lf 1908873) (lf 1908873)) (node (lf 100949364644900102929432590) (lf 1008900880974118956) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449960527) (lf 945847187588923430) (lf 7449960527) (lf 7449960527))) (node (node (lf 10134659219) (lf 3473755) (lf 801734197529428010) (lf 10134659219)) (node (lf 133602945163411) (lf 837748701165731856) (lf 133602945163411) (lf 133602945163411)) (node (lf 2040033) (lf 8855364996966898057270) (lf 2040033) (lf 2040033)) (node (lf 139104664576181) (lf 1044942872669577284) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10330428900450345582600) (lf 774698303698001936) (lf 891813886658396216) (lf 10330428900450345582600)) (node (lf 16711622809) (lf 8855256894083166552088) (lf 16711622809) (lf 16711622809)) (node (lf 1843423) (lf 9150548944137946316878) (lf 1843423) (lf 1843423)) (node (lf 16846250171) (lf 7231754255613330292744) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1613957) (lf 3211529) (lf 8707691942095406694412) (lf 1613957)) (node (lf 2214830105) (lf 107214598045750) (lf 8707854105766852788298) (lf 2214830105)) (node (lf 1908873) (lf 8265105201110486532124) (lf 1908873) (lf 1908873)) (node (lf 16712016101) (lf 909804096918732812) (lf 16712016101) (lf 16712016101))) (node (node (lf 3020038157) (lf 3375425) (lf 81369229656084) (lf 3020038157)) (node (lf 1417261) (lf 684626313834856464) (lf 1417261) (lf 1417261)) (node (lf 7583965201) (lf 819754092523339828) (lf 7583965201) (lf 7583965201)) (node (lf 70926084186217) (lf 882803389875388466) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 29138736029701) (lf 3342691) (lf 8707746001783609655338) (lf 29138736029701)) (node (lf 64325255864341) (lf 9150512881256066826256) (lf 64325255864341) (lf 64325255864341)) (node (lf 138003542139091) (lf 1116994970222854202) (lf 138003542139091) (lf 138003542139091)) (node (lf 16712130791) (lf 1098987168514957382) (lf 16712130791) (lf 16712130791))) (node (node (lf 3959660571) (lf 1135014318145765392) (lf 9003074058645175894072) (lf 3959660571)) (node (lf 137451504222362) (lf 8265069170114444247064) (lf 137451504222362) (lf 137451504222362)) (node (lf 876647) (lf 1135026961187029076) (lf 876647) (lf 876647)) (node (lf 139105067245805) (lf 9002776794681489833992) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 13355835527) (lf 3244315) (lf 8707745985290935238668) (lf 13355835527)) (node (lf 1008894837687255184) (lf 1116999922454822970) (lf 9003074078436385194076) (lf 1008894837687255184)) (node (lf 8634058124478159274122) (lf 6863008545114027376684) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726091) (lf 1004396185324437524) (lf 15906726091) (lf 15906726091))) (node (node (lf 1171471) (lf 3342663) (lf 9002920916466635718676) (lf 1171471)) (node (lf 129753983303820) (lf 9150287701274697891856) (lf 129753983303820) (lf 129753983303820)) (node (lf 1089990970954113218) (lf 1135006070465888308) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7852679251) (lf 1004413779926663224) (lf 7852679251) (lf 7852679251))) (node (node (lf 99516339626117) (lf 3178869) (lf 882803388868755506) (lf 99516339626117)) (node (lf 31339772796967) (lf 9150593946049359642640) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057755) (lf 1008919572671742016) (lf 68725987057755) (lf 68725987057755)) (node (lf 13872496543863466164280) (lf 120952655151184) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 33537051025429) (lf 878300893853155356) (lf 1098989367538040892) (lf 33537051025429)) (node (lf 68723839311917) (lf 9150566928849641881624) (lf 68723839311917) (lf 68723839311917)) (node (lf 1876069) (lf 9298276023513268551766) (lf 1876069) (lf 1876069)) (node (lf 1056863) (lf 1044909887320457224) (lf 1056863) (lf 1056863))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8658067569) (lf 6789068428839538032652) (lf 77978150488493595035746308)) (node (lf 8117288054694580748428) (lf 94562496806956) (lf 8560199085085080240196) (lf 8117288054694580748428)) (node (lf 1630403) (lf 810733700471226396) (lf 1630403) (lf 1630403)) (node (lf 7047274567) (lf 122604673794056) (lf 7047274567) (lf 7047274567))) (node (node (lf 10268778629) (lf 3309867) (lf 747678906030800916) (lf 10268778629)) (node (lf 12282290311) (lf 119859854393428) (lf 12282290311) (lf 12282290311)) (node (lf 7315628045) (lf 981879282807078956) (lf 7315628045) (lf 7315628045)) (node (lf 139104396091565) (lf 1098959680724262932) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 88520417976457) (lf 3195219) (lf 91264834306086) (lf 88520417976457)) (node (lf 32439284441139) (lf 8043591143241168617488) (lf 32439284441139) (lf 32439284441139)) (node (lf 16577650899) (lf 9150666023434607001652) (lf 16577650899) (lf 16577650899)) (node (lf 68727597867093) (lf 129757338239036) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7896026202252887867526) (lf 3539325) (lf 101160438956088) (lf 7896026202252887867526)) (node (lf 35737953542169) (lf 9150359763266782461976) (lf 35737953542169) (lf 35737953542169)) (node (lf 139103053766813) (lf 1117015860944044096) (lf 139103053766813) (lf 139103053766813)) (node (lf 8389615675) (lf 1098999263142862940) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1409392645) (lf 3162371) (lf 8707628891700623392780) (lf 1409392645)) (node (lf 1319067) (lf 107214463828020) (lf 9003056050843736145988) (lf 1319067)) (node (lf 15503843527) (lf 1008892084880932892) (lf 15503843527) (lf 15503843527)) (node (lf 13282196226605860044900) (lf 1004384090159480844) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 10403029131) (lf 3359031) (lf 8117369114535909539860) (lf 10403029131)) (node (lf 10994736881380184383522) (lf 1117015865977405536) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 1071978770998051014) (lf 8265105209906579554348) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194319) (lf 1044957720237375526) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013723795) (lf 3375457) (lf 8707691958588081111082) (lf 12013723795)) (node (lf 1089971177462849682) (lf 9297996761853464100880) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 136354475983000) (lf 8043744286519220420662) (lf 136354475983000) (lf 136354475983000)) (node (lf 139104664461493) (lf 1062972120760156228) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10268893321) (lf 878301992559493136) (lf 8707773031077955321912) (lf 10268893321)) (node (lf 33539064487963) (lf 9150422813661565763608) (lf 33539064487963) (lf 33539064487963)) (node (lf 1843297) (lf 9150593980134220103758) (lf 1843297) (lf 1843297)) (node (lf 68727732084797) (lf 8117197971152999383048) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 2617319431) (lf 3326217) (lf 76971183144972) (lf 2617319431)) (node (lf 2214797329) (lf 981891933365026870) (lf 1062964968028782672) (lf 2214797329)) (node (lf 7181295691) (lf 9150593952646429409308) (lf 7181295691) (lf 7181295691)) (node (lf 16712081641) (lf 122604942393356) (lf 16712081641) (lf 16712081641))) (node (node (lf 95117487743115) (lf 3522881) (lf 1098959680723976212) (lf 95117487743115)) (node (lf 33538124898317) (lf 8855121781696298680336) (lf 33538124898317) (lf 33538124898317)) (node (lf 50033618231379) (lf 837768491032854580) (lf 50033618231379) (lf 50033618231379)) (node (lf 7584161873) (lf 97862910869554) (lf 7584161873) (lf 7584161873))) (node (node (lf 83417800140907063963435012) (lf 3309929) (lf 1062942977796210730) (lf 83417800140907063963435012)) (node (lf 12416622771) (lf 1008885487811330064) (lf 12416622771) (lf 12416622771)) (node (lf 138003542139035) (lf 963872580610719802) (lf 138003542139035) (lf 138003542139035)) (node (lf 16577880247) (lf 945866978798223434) (lf 16577880247) (lf 16577880247))) (node (node (lf 85232590957988797898440714) (lf 878301993096364056) (lf 945863679390810172) (lf 85232590957988797898440714)) (node (lf 35738222026781) (lf 981868287690965016) (lf 35738222026781) (lf 35738222026781)) (node (lf 106994141370981130044981282) (lf 1117024657037197396) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304224719069) (lf 7748434226463977652232) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 7305658333200028598407) (lf 3490077) (lf 909804095912099852) (lf 7305658333200028598407)) (node (lf 1482925) (lf 117660831105088) (lf 1482925) (lf 1482925)) (node (lf 5436432397) (lf 7896026213243641315372) (lf 5436432397) (lf 5436432397)) (node (lf 16846250155) (lf 122605479100436) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731956871) (lf 3260747) (lf 1062930883168305172) (lf 9731956871)) (node (lf 16040386703) (lf 6862963493724590800912) (lf 16040386703) (lf 16040386703)) (node (lf 8929206034056095482002) (lf 9150512901047276126260) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7718199347) (lf 1004423675531460664) (lf 7718199347) (lf 7718199347))) (node (node (lf 810731505810817156) (lf 3309941) (lf 9002893911361545863218) (lf 810731505810817156)) (node (lf 93696104730989123407855638) (lf 9298275985030361579536) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398294557) (lf 117653516222528) (lf 51133398294557) (lf 51133398294557)) (node (lf 16712130805) (lf 129749620613200) (lf 16712130805) (lf 16712130805))) (node (node (lf 51129237020685) (lf 85766403784732) (lf 129749620490300) (lf 51129237020685)) (node (lf 68723570810909) (lf 9298239960631389061144) (lf 68723570810909) (lf 68723570810909)) (node (lf 7852630117) (lf 9298276025712291807322) (lf 7852630117) (lf 7852630117)) (node (lf 974959) (lf 882780299124572168) (lf 974959) (lf 974959))))) (node (node (node (node (lf 1597573) (lf 8658034785) (lf 7748299120674179547148) (lf 1597573)) (node (lf 990879889489035404) (lf 963877534184423468) (lf 990899676335702084) (lf 990879889489035404)) (node (lf 11953940565910645915652) (lf 9297969746852769595420) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040927463) (lf 1004413776705437704) (lf 16040927463) (lf 16040927463))) (node (node (lf 10268844169) (lf 3211569) (lf 9002758786880050085908) (lf 10268844169)) (node (lf 1515687) (lf 136352529055828) (lf 1515687) (lf 1515687)) (node (lf 12249124504285802430476) (lf 1135001672419377196) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 1080994218402152620) (lf 1004403883113906214) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 87970662170764) (lf 3359063) (lf 882796791798988838) (lf 87970662170764)) (node (lf 102816619602099) (lf 9297969740255699828752) (lf 102816619602099) (lf 102816619602099)) (node (lf 135804116066455) (lf 927841584031465526) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528305913909) (lf 909834883244310596) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 31337759301641) (lf 3441023) (lf 1062950674377441336) (lf 31337759301641)) (node (lf 12416639157) (lf 810731501447970840) (lf 12416639157) (lf 12416639157)) (node (lf 1135030266232520860) (lf 1135043453861691456) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 114248065300118170422165562) (lf 1099005860212703327) (lf 114248065300118170422165562) (lf 114248065300118170422165562)))) (node (node (node (lf 10000343173) (lf 3227907) (lf 9002812825677532119052) (lf 10000343173)) (node (lf 1269911) (lf 981891933230809140) (lf 945866977925791818) (lf 1269911)) (node (lf 8486466157489704943750) (lf 7896134290838605381660) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1621361844068098150) (lf 1004403881369075724) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 13624270987) (lf 3359035) (lf 7453313349478921994260) (lf 13624270987)) (node (lf 11611234443) (lf 1135043458626453624) (lf 11611234443) (lf 11611234443)) (node (lf 6510223439) (lf 8265123224305089069100) (lf 6510223439) (lf 6510223439)) (node (lf 16040911055) (lf 882798991828877354) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161436819) (lf 3490145) (lf 1062942977796046890) (lf 14161436819)) (node (lf 33538930286643) (lf 981863889644290064) (lf 33538930286643) (lf 33538930286643)) (node (lf 67626072694859) (lf 8855446061760190873654) (lf 67626072694859) (lf 67626072694859)) (node (lf 1117027414004498612) (lf 1004413780866187334) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 10268876937) (lf 107212047908880) (lf 1062950674377605176) (lf 10268876937)) (node (lf 94902964506261946789871642) (lf 963853888912883736) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 12987084341976450695200) (lf 9298276019115222040654) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 68727329366077) (lf 666607515668217864) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 2617434119) (lf 3195157) (lf 1062926485121630220) (lf 2617434119)) (node (lf 6509830161) (lf 1135014320695902262) (lf 1062977062656868432) (lf 6509830161)) (node (lf 58829979607051) (lf 6862999537914772619308) (lf 58829979607051) (lf 58829979607051)) (node (lf 7449976939) (lf 1004423672578670604) (lf 7449976939) (lf 7449976939))) (node (node (lf 95118293082253) (lf 3260741) (lf 8117450179329202356244) (lf 95118293082253)) (node (lf 7315365933) (lf 6641530507245635469328) (lf 7315365933) (lf 7315365933)) (node (lf 102157552558725185994768402) (lf 9297996781644673400884) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1153054011731837160) (lf 1044957721042681906) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 83418980840616371454885892) (lf 3244397) (lf 828760193340211250) (lf 83418980840616371454885892)) (node (lf 16443154611) (lf 8043744265628499492880) (lf 16443154611) (lf 16443154611)) (node (lf 9224371956933029675210) (lf 8043744288718243676218) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9150697582724241866934) (lf 1044946171204460618) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14698127515) (lf 107212584943640) (lf 1098986069003108412) (lf 14698127515)) (node (lf 68723570860085) (lf 1134990677303263256) (lf 68723570860085) (lf 68723570860085)) (node (lf 1876163) (lf 8855419057754612645974) (lf 1876163) (lf 1876163)) (node (lf 1153060609606975724) (lf 7231952413996934955016) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 9739988966106397196292) (lf 3440927) (lf 9002920912068589207564) (lf 9739988966106397196292)) (node (lf 1876149) (lf 136352529055808) (lf 1876149) (lf 1876149)) (node (lf 7315628107) (lf 9150404810258172526636) (lf 7315628107) (lf 7315628107)) (node (lf 8389501035) (lf 909808494965243924) (lf 8389501035) (lf 8389501035))) (node (node (lf 13892706443) (lf 3457357) (lf 9002956945263654748180) (lf 13892706443)) (node (lf 15973269646) (lf 7895981161854204739600) (lf 15973269646) (lf 15973269646)) (node (lf 64327135158341) (lf 1135006070466052148) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443662515) (lf 1099000916973879352) (lf 16443662515) (lf 16443662515))) (node (node (lf 3691192343) (lf 3449251) (lf 945853783786258482) (lf 3691192343)) (node (lf 828762948696850582) (lf 7895909108658213191704) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 6510321749) (lf 136347495596096) (lf 6510321749) (lf 6510321749)) (node (lf 141303956283625) (lf 990907373118521426) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 85837127663781805736280084) (lf 963877533110681628) (lf 1062970465587003452) (lf 85837127663781805736280084)) (node (lf 532543) (lf 6862963500321660567580) (lf 532543) (lf 532543)) (node (lf 16443580645) (lf 9298276037806919712880) (lf 16443580645) (lf 16443580645)) (node (lf 2105591) (lf 9002893888271801679880) (lf 2105591) (lf 2105591)))))) (node (node (node (node (node (lf 90117) (lf 2056415) (lf 1098953083654373384) (lf 90117)) (node (lf 121506572230805) (lf 1135014318951071772) (lf 891820483728162884) (lf 121506572230805)) (node (lf 96718788228421268288241696) (lf 8043555121041219354652) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1941733) (lf 1004379691844468744) (lf 1941733) (lf 1941733))) (node (node (lf 9731907719) (lf 3227943) (lf 1098955282677628940) (lf 9731907719)) (node (lf 1368103) (lf 981897981551394894) (lf 1368103) (lf 1368103)) (node (lf 5436383245) (lf 8264979109117012951084) (lf 5436383245) (lf 5436383245)) (node (lf 8389500973) (lf 1004418175557320724) (lf 8389500973) (lf 8389500973))) (node (node (lf 1140973577) (lf 3457359) (lf 9003074038853966594068) (lf 1140973577)) (node (lf 7583834129) (lf 9297933711458680799248) (lf 7583834129) (lf 7583834129)) (node (lf 64327672045589) (lf 8265123228703135580212) (lf 64327672045589) (lf 64327672045589)) (node (lf 16309182643) (lf 122609103093820) (lf 16309182643) (lf 16309182643))) (node (node (lf 12282175639) (lf 3219847) (lf 8707854092572713254962) (lf 12282175639)) (node (lf 1515577) (lf 6715389545532692463640) (lf 1515577) (lf 1515577)) (node (lf 68725987057693) (lf 1117010363385823296) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249018041) (lf 1062972121699680338) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 1597579) (lf 17249050873) (lf 747674509326467084) (lf 1597579)) (node (lf 221207) (lf 1080971124496269356) (lf 8560235113882099269700) (lf 221207)) (node (lf 56630151012359) (lf 8264979100320919928860) (lf 56630151012359) (lf 56630151012359)) (node (lf 16577781959) (lf 1044909887320743944) (lf 16577781959) (lf 16577781959))) (node (node (lf 2885787659) (lf 3195187) (lf 8117333085738890510356) (lf 2885787659)) (node (lf 15637733513) (lf 1117010368419266646) (lf 15637733513) (lf 15637733513)) (node (lf 61028197556295) (lf 9150512896649229615148) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584211051) (lf 1004413778718703654) (lf 7584211051) (lf 7584211051))) (node (node (lf 5570207763) (lf 3359067) (lf 1062940778772955174) (lf 5570207763)) (node (lf 133602810945683) (lf 9150404794865009737744) (lf 133602810945683) (lf 133602810945683)) (node (lf 2040023) (lf 1135007169977516086) (lf 2040023) (lf 2040023)) (node (lf 112434676543674628493180980) (lf 1004418178778546244) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10330320810210796666888) (lf 119859854393379) (lf 8117450199120411656248) (lf 10330320810210796666888)) (node (lf 136901614297241) (lf 819738699360550936) (lf 136901614297241) (lf 136901614297241)) (node (lf 778331) (lf 1135020364117213262) (lf 778331) (lf 778331)) (node (lf 16846315739) (lf 6272523563778688778248) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 13221601413) (lf 3326211) (lf 7748461250260765179916) (lf 13221601413)) (node (lf 1826959) (lf 1116999922052169780) (lf 8117513259410799607882) (lf 1826959)) (node (lf 15637995657) (lf 1116978477548601372) (lf 15637995657) (lf 15637995657)) (node (lf 16712016103) (lf 1004410478438940684) (lf 16712016103) (lf 16712016103))) (node (node (lf 1155085) (lf 3178813) (lf 9002839851673342902292) (lf 1155085)) (node (lf 15772115115) (lf 6862873421732043227152) (lf 15772115115) (lf 15772115115)) (node (lf 62127843434513) (lf 9150666019036560490540) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584211053) (lf 1044957720505810986) (lf 7584211053) (lf 7584211053))) (node (node (lf 46730922074131) (lf 3228003) (lf 7748515309948968140842) (lf 46730922074131)) (node (lf 64324987412501) (lf 927820693713305616) (lf 64324987412501) (lf 64324987412501)) (node (lf 104576584825608357357961242) (lf 963872580610555962) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8121147447) (lf 1044957722384859206) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269787) (lf 1008913528579162128) (lf 9003002001051137835064) (lf 1269787)) (node (lf 102816283967642) (lf 927825091759816728) (lf 102816283967642) (lf 102816283967642)) (node (lf 1153045214564941984) (lf 1135024762163740756) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 114852675792889672658288700) (lf 765686707470549000) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 11208302727) (lf 3408153) (lf 7748515293456293724172) (lf 11208302727)) (node (lf 10805780625) (lf 981891933633462330) (lf 9003056058540317540434) (lf 10805780625)) (node (lf 981897982089117834) (lf 8855247897879028072492) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7181262891) (lf 1098955282677751820) (lf 7181262891) (lf 7181262891))) (node (node (lf 774704907479523466) (lf 3227975) (lf 909808493958610964) (lf 774704907479523466)) (node (lf 15906218155) (lf 7895909104260166680592) (lf 15906218155) (lf 15906218155)) (node (lf 120410953375891) (lf 1008905279020466228) (lf 120410953375891) (lf 120410953375891)) (node (lf 140753663525096) (lf 882806688410271800) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 86321931657349) (lf 3457393) (lf 990889780730888242) (lf 86321931657349)) (node (lf 16443154581) (lf 8855419019271705673744) (lf 16443154581) (lf 16443154581)) (node (lf 1810525) (lf 9298276008120105762874) (lf 1810525) (lf 1810525)) (node (lf 70926621024313) (lf 1099000918181838922) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 14698373275) (lf 1116999920173121560) (lf 945866977925742652) (lf 14698373275)) (node (lf 35738221977629) (lf 9298122867041077215256) (lf 35738221977629) (lf 35738221977629)) (node (lf 1925315) (lf 9298167937122211463254) (lf 1925315) (lf 1925315)) (node (lf 1056891) (lf 9002839845076273135624) (lf 1056891) (lf 1056891))))) (node (node (node (node (lf 155655) (lf 1153058960071049438) (lf 8707908112678497615880) (lf 155655)) (node (lf 121506840682637) (lf 878301994438541356) (lf 909834882237677636) (lf 121506840682637)) (node (lf 614467) (lf 9297933718055750565916) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 765686709819359240) (lf 1892455) (lf 1892455))) (node (node (lf 1122439) (lf 3162411) (lf 9003001976861882023948) (lf 1122439)) (node (lf 1499303) (lf 1135020368882270286) (lf 1499303) (lf 1499303)) (node (lf 7315628101) (lf 927836086473326636) (lf 7315628101) (lf 7315628101)) (node (lf 139104127639725) (lf 1044957719029415956) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5435957257) (lf 3244369) (lf 9002812839971183280166) (lf 5435957257)) (node (lf 1369155863667114000) (lf 7600869285471334072336) (lf 1369155863667114000) (lf 1369155863667114000)) (node (lf 12618104422856248672278) (lf 8855446060660679245876) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 66528306159701) (lf 127558314950716) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12282159239) (lf 3416479) (lf 9003074055346641010738) (lf 12282159239)) (node (lf 35737953558553) (lf 7895981166252251250712) (lf 35737953558553) (lf 35737953558553)) (node (lf 8389369885) (lf 1117012562409111616) (lf 8389369885) (lf 8389369885)) (node (lf 8389615731) (lf 1044957723861254236) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 872488965) (lf 17249018081) (lf 7231889365801174908940) (lf 872488965)) (node (lf 188431) (lf 1135014320024813612) (lf 8707854102468317904964) (lf 188431)) (node (lf 12027736546106338197510) (lf 927827290380304412) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1908841) (lf 1098953083654234120) (lf 1908841) (lf 1908841))) (node (node (lf 5033385995) (lf 3326259) (lf 7231925398996240449556) (lf 5033385995)) (node (lf 127555698213000) (lf 1117012567442522202) (lf 127555698213000) (lf 127555698213000)) (node (lf 131405532717255) (lf 1080958476085788716) (lf 131405532717255) (lf 131405532717255)) (node (lf 13503521126143666995278) (lf 1004418176765280294) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10403094675) (lf 3490139) (lf 9002812842170206535722) (lf 10403094675)) (node (lf 133603213598867) (lf 8264979093723850162192) (lf 133603213598867) (lf 133603213598867)) (node (lf 1843353) (lf 9150512902146787754038) (lf 1843353) (lf 1843353)) (node (lf 139104933028069) (lf 1044957722250641476) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 84122774184073) (lf 774698305241579536) (lf 9002902921859335503928) (lf 84122774184073)) (node (lf 1116994424628740248) (lf 9150404799263056248856) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1827035) (lf 9298122896727891165262) (lf 1827035) (lf 1827035)) (node (lf 16846119099) (lf 7305541231908302716936) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1105927) (lf 3227913) (lf 9002839847275296391180) (lf 1105927)) (node (lf 2214830097) (lf 927848737836482614) (lf 9003002010946742485066) (lf 2214830097)) (node (lf 127556637982856) (lf 8855401011470265925660) (lf 127556637982856) (lf 127556637982856)) (node (lf 16712016101) (lf 1004413776973873164) (lf 16712016101) (lf 16712016101))) (node (node (lf 3020136461) (lf 3408193) (lf 990873288056471572) (lf 3020136461)) (node (lf 4094009387) (lf 7895891089861657165840) (lf 4094009387) (lf 4094009387)) (node (lf 62128917192721) (lf 819754093865517108) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129722695761) (lf 1004410480989077554) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 46730922074117) (lf 3178857) (lf 8117459198623085019178) (lf 46730922074117)) (node (lf 64325524299797) (lf 9298086833846011674640) (lf 64325524299797) (lf 64325524299797)) (node (lf 121510733439131) (lf 1135009369000771642) (lf 121510733439131) (lf 121510733439131)) (node (lf 16712130775) (lf 1099000917913403462) (lf 16712130775) (lf 16712130775))) (node (node (lf 6107144219) (lf 878287699444989976) (lf 891820483057057852) (lf 6107144219)) (node (lf 1126002723126591642) (lf 8855364980474223640600) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 942183) (lf 1080987063388209236) (lf 942183) (lf 942183)) (node (lf 139105067245789) (lf 801715504489578504) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 11208417415) (lf 3375389) (lf 9002893890470824935436) (lf 11208417415)) (node (lf 319523) (lf 1135014320964337722) (lf 9003074085033454960744) (lf 319523)) (node (lf 5436432453) (lf 819749694476828716) (lf 5436432453) (lf 5436432453)) (node (lf 15906726059) (lf 1004400583371014164) (lf 15906726059) (lf 15906726059))) (node (node (lf 5301739535) (lf 3162443) (lf 945837291111841812) (lf 5301739535)) (node (lf 11476983951) (lf 9297861653864642740240) (lf 11476983951) (lf 11476983951)) (node (lf 981902380672499858) (lf 927840484922605620) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7852679219) (lf 101161445752888) (lf 7852679219) (lf 7852679219))) (node (node (lf 6641530511650192507012) (lf 3195253) (lf 8117450195821876772914) (lf 6641530511650192507012)) (node (lf 65424767508519) (lf 9298167898639304491024) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332555816989) (lf 1080977167783411776) (lf 53332555816989) (lf 53332555816989)) (node (lf 13872528070710259417144) (lf 122610311200848) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 33537319477269) (lf 878301993364799516) (lf 115454224498748) (lf 33537319477269)) (node (lf 68723839311901) (lf 8855446045267516456984) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315726437) (lf 8855446081551400173658) (lf 7315726437) (lf 7315726437)) (node (lf 1007735) (lf 1062924286098374664) (lf 1007735) (lf 1007735))))) (node (node (node (node (lf 1106053) (lf 8658067553) (lf 666609714691473420) (lf 1106053)) (node (lf 990879889489084564) (lf 107213926957100) (lf 8707773037675025088580) (lf 990879889489084564)) (node (lf 1663171) (lf 8264952078723155656732) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 882780300131205128) (lf 7047274535) (lf 7047274535))) (node (node (lf 10268778629) (lf 3326251) (lf 7231871355800711905300) (lf 10268778629)) (node (lf 15503646887) (lf 123151745450019) (lf 15503646887) (lf 15503646887)) (node (lf 12249124504285802479684) (lf 1008900880973955116) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 139104127590573) (lf 1099000914557960212) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 720655664502898824) (lf 3277139) (lf 1062940778772791334) (lf 720655664502898824)) (node (lf 92487031319406406334308386) (lf 8264952072126085890064) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 14430134423) (lf 9298239976024551850036) (lf 14430134423) (lf 14430134423)) (node (lf 68727597867061) (lf 134155384815676) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1253401) (lf 3359103) (lf 945857082320977976) (lf 1253401)) (node (lf 66524816023605) (lf 9297933715856727310360) (lf 66524816023605) (lf 66524816023605)) (node (lf 139103322218653) (lf 1135030259721961536) (lf 139103322218653) (lf 139103322218653)) (node (lf 8255266907) (lf 1099000919389798492) (lf 8255266907) (lf 8255266907)))) (node (node (node (lf 4630618117) (lf 3187075) (lf 6789203536828359393292) (lf 4630618117)) (node (lf 1319063) (lf 927848737702264884) (lf 9003074065242245660740) (lf 1319063)) (node (lf 15503909063) (lf 1080949679992602652) (lf 15503909063) (lf 15503909063)) (node (lf 13282196226605860044900) (lf 1004393985764278284) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 11476770955) (lf 3424567) (lf 9002812830075578630164) (lf 11476770955)) (node (lf 10994736873683535806474) (lf 1135030264486920288) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1071978770998050958) (lf 8855401020266358947884) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1974511) (lf 1062972118746890278) (lf 1974511) (lf 1974511))) (node (node (lf 14161207443) (lf 3408225) (lf 882798990016872490) (lf 14161207443)) (node (lf 1089973376486105234) (lf 927820693310537744) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 1794139) (lf 8265105215404137693238) (lf 1794139) (lf 1794139)) (node (lf 1135043461982863588) (lf 1098986069003329604) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12416393367) (lf 878304191582781456) (lf 945857082321141816) (lf 12416393367)) (node (lf 67624059232307) (lf 9297996766251510611992) (lf 67624059232307) (lf 67624059232307)) (node (lf 70925010313297) (lf 9298167932724164952142) (lf 70925010313297) (lf 70925010313297)) (node (lf 70926889558125) (lf 8559919828922833928200) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 4764803079) (lf 3293453) (lf 945832893065166860) (lf 4764803079)) (node (lf 4362346521) (lf 1008913531129298998) (lf 1098993765584617552) (lf 4362346521)) (node (lf 5302214667) (lf 9298167905236374257692) (lf 5302214667) (lf 5302214667)) (node (lf 1974505) (lf 945832893937762316) (lf 1974505) (lf 1974505))) (node (node (lf 95118293049483) (lf 3547567) (lf 7453367392674450538516) (lf 95118293049483)) (node (lf 59927477723179) (lf 9150269686876188377104) (lf 59927477723179) (lf 59927477723179)) (node (lf 63228026216531) (lf 837768492375031860) (lf 63228026216531) (lf 63228026216531)) (node (lf 111225898279995991999184976) (lf 122607492530226) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 83418980732527781374738436) (lf 3342697) (lf 8707908131370195288106) (lf 83418980732527781374738436)) (node (lf 101716973740181) (lf 1080943082922999824) (lf 101716973740181) (lf 101716973740181)) (node (lf 138003407855819) (lf 1008908577555513402) (lf 138003407855819) (lf 138003407855819)) (node (lf 16577781975) (lf 1004418179181199434) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537361555) (lf 878304192119652376) (lf 990899676335603772) (lf 10537361555)) (node (lf 68723839311931) (lf 1008889885857841176) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892581) (lf 1135039055815114836) (lf 1892581) (lf 1892581)) (node (lf 141304224653533) (lf 8707664918298619166728) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1122313) (lf 3522845) (lf 7748542315054057996300) (lf 1122313)) (node (lf 1417349) (lf 119859854393408) (lf 1417349) (lf 1417349)) (node (lf 6241738821) (lf 8043600165833586163756) (lf 6241738821) (lf 6241738821)) (node (lf 15772246187) (lf 882786897200971796) (lf 15772246187) (lf 15772246187))) (node (node (lf 1187983) (lf 3342667) (lf 1098959680724140052) (lf 1187983)) (node (lf 11409866894) (lf 774698305040252944) (lf 11409866894) (lf 11409866894)) (node (lf 51132995625029) (lf 981883680853753908) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577896691) (lf 1044957721445335096) (lf 16577896691) (lf 16577896691))) (node (node (lf 810733704834072708) (lf 3252619) (lf 9002902918560800620594) (lf 810733704834072708)) (node (lf 93696104730989123407757334) (lf 6346382606463792283672) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8389369947) (lf 119852807913536) (lf 8389369947) (lf 8389369947)) (node (lf 136905775554745) (lf 129757338239056) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 51131384569877) (lf 107212853215260) (lf 134148203872316) (lf 51131384569877)) (node (lf 68723570745373) (lf 9298275989428408090648) (lf 68723570745373) (lf 68723570745373)) (node (lf 7315693637) (lf 9150666047623862812768) (lf 7315693637) (lf 7315693637)) (node (lf 974943) (lf 7748515291257270468616) (lf 974943) (lf 974943))))) (node (node (node (node (lf 1138823) (lf 8658034753) (lf 8707529812508821061644) (lf 1138823)) (node (lf 270363) (lf 981891932693938220) (lf 1044942872669454404) (lf 270363)) (node (lf 125357547602052) (lf 819740898383806492) (lf 125357547602052) (lf 125357547602052)) (node (lf 16577798375) (lf 74773166686216) (lf 16577798375) (lf 16577798375))) (node (node (lf 1187977) (lf 3244337) (lf 765693304540315668) (lf 1187977)) (node (lf 1368201) (lf 138551552344148) (lf 1368201) (lf 1368201)) (node (lf 1695823) (lf 927836086876094508) (lf 1695823) (lf 1695823)) (node (lf 1135039063399415980) (lf 122606687060006) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 87970662170760) (lf 3408215) (lf 7748515307749944885286) (lf 87970662170760)) (node (lf 100617462112403) (lf 819734301314039824) (lf 100617462112403) (lf 100617462112403)) (node (lf 9076798001593970114710) (lf 100061195796534) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329169461) (lf 1004413780731969604) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 18143619751945) (lf 3473791) (lf 1098979471933276216) (lf 18143619751945)) (node (lf 101717107974297) (lf 8264952076524132401176) (lf 101717107974297) (lf 101717107974297)) (node (lf 138553297944732) (lf 963883575726997582) (lf 138553297944732) (lf 138553297944732)) (node (lf 16980599027) (lf 1099005867393450088) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1122437) (lf 3252619) (lf 828739301277106188) (lf 1122437)) (node (lf 1269903) (lf 1008913530995081268) (lf 990902974870585418) (lf 1269903)) (node (lf 1630405) (lf 8265069172313467502620) (lf 1630405) (lf 1630405)) (node (lf 1621361844068098148) (lf 76972189777932) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 11476885643) (lf 3391803) (lf 828743700665794580) (lf 11476885643)) (node (lf 15772000427) (lf 5756068777307456864272) (lf 15772000427) (lf 15772000427)) (node (lf 7583965263) (lf 8855419034664868462636) (lf 7583965263) (lf 7583965263)) (node (lf 1958119) (lf 1004410480452206634) (lf 1958119) (lf 1958119))) (node (node (lf 7748434236364146507923) (lf 3514795) (lf 1098971775351881770) (lf 7748434236364146507923)) (node (lf 31339638579221) (lf 1008885487811166224) (lf 31339638579221) (lf 31339638579221)) (node (lf 50033349713947) (lf 9150666024534118629430) (lf 50033349713947) (lf 50033349713947)) (node (lf 1135041812513980596) (lf 108858027147334) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12416393365) (lf 927848735286345744) (lf 1098979471933440056) (lf 12416393365)) (node (lf 94905178124558541550665770) (lf 1008889885857677336) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 106390194929471084095471648) (lf 981902372551442516) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 68727329235005) (lf 7231790284410349322248) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 4764917767) (lf 3277077) (lf 1098955282677465100) (lf 4764917767)) (node (lf 6510092321) (lf 107214866481210) (lf 1099005860212703312) (lf 6510092321)) (node (lf 99740291233317385788735498) (lf 810742495222071340) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742795) (lf 1044912086343999500) (lf 7315742795) (lf 7315742795))) (node (node (lf 95118293049477) (lf 3293509) (lf 8560172037099036901396) (lf 95118293049477)) (node (lf 7315234829) (lf 6715317483540607893520) (lf 7315234829) (lf 7315234829)) (node (lf 102158438002440724053245970) (lf 927840484519837748) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1153054011731837160) (lf 1062947375842844722) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 83418980840616371656237060) (lf 3260781) (lf 8560118010396182773810) (lf 83418980840616371656237060)) (node (lf 134702322573461) (lf 8265105194513416765456) (lf 134702322573461) (lf 134702322573461)) (node (lf 8191345281055680184474) (lf 8265105217603160948794) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2039929) (lf 1044957722653294666) (lf 2039929) (lf 2039929))) (node (node (lf 12550627475) (lf 963877532842246168) (lf 909835981346619452) (lf 12550627475)) (node (lf 33539064438813) (lf 8043744270026546003992) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925351) (lf 9150566962934502342742) (lf 1925351) (lf 1925351)) (node (lf 1153060609606975708) (lf 7453313342881852227592) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1188959098322862084) (lf 3490079) (lf 945832893065330700) (lf 1188959098322862084)) (node (lf 1876101) (lf 138551552344128) (lf 1876101) (lf 1876101)) (node (lf 6241738765) (lf 9297978762848117375020) (lf 6241738765) (lf 6241738765)) (node (lf 7584194661) (lf 1004413777510744084) (lf 7584194661) (lf 7584194661))) (node (node (lf 1171591) (lf 3490125) (lf 8560280123490093989908) (lf 1171591)) (node (lf 130853293572238) (lf 8043555114444149587984) (lf 130853293572238) (lf 130853293572238)) (node (lf 46734814781461) (lf 8043744285419708792884) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880275) (lf 107758515421244) (lf 16577880275) (lf 16577880275))) (node (node (lf 5838675991) (lf 3506553) (lf 990889780731052082) (lf 5838675991)) (node (lf 1107986675685277862) (lf 8264843990133075312664) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 68725987057749) (lf 138546787287104) (lf 68725987057749) (lf 68725987057749)) (node (lf 17249018101) (lf 1004423677276291154) (lf 17249018101) (lf 17249018101))) (node (node (lf 85837127663781805736280076) (lf 981891931620196380) (lf 1098999263142838332) (lf 85837127663781805736280076)) (node (lf 516155) (lf 774704902110019612) (lf 516155) (lf 516155)) (node (lf 15638241477) (lf 122606687084582) (lf 15638241477) (lf 15638241477)) (node (lf 2105583) (lf 909801896888844296) (lf 2105583) (lf 2105583)))))) (node (node (node (node (node (lf 155653) (lf 2023663) (lf 8117513223126915891208) (lf 155653)) (node (lf 121506572230797) (lf 878300894926897196) (lf 7748524331441874059332) (lf 121506572230797)) (node (lf 1597507) (lf 8264916049926136627228) (lf 1597507) (lf 1597507)) (node (lf 16443547845) (lf 666607518017028104) (lf 16443547845) (lf 16443547845))) (node (node (lf 9731907719) (lf 3260711) (lf 8117513225325939146764) (lf 9731907719)) (node (lf 1324114369164140578) (lf 1008919579315667022) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 7315628113) (lf 8855274919476792344620) (lf 7315628113) (lf 7315628113)) (node (lf 110016824881924623630630956) (lf 990873288258060308) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1140957193) (lf 3490127) (lf 765703200144965670) (lf 1140957193)) (node (lf 167130062749712) (lf 6715425569931664982032) (lf 167130062749712) (lf 167130062749712)) (node (lf 64327135043605) (lf 8855419039062914973748) (lf 64327135043605) (lf 64327135043605)) (node (lf 9224480056519836713138) (lf 6375997500) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14429659287) (lf 3244411) (lf 9003001997752602951730) (lf 14429659287)) (node (lf 35737953558581) (lf 774702703086764056) (lf 35737953558581) (lf 35737953558581)) (node (lf 8389369941) (lf 1135024762163740736) (lf 8389369941) (lf 8389369941)) (node (lf 16712016057) (lf 1098993765584724050) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 1597587) (lf 17249050865) (lf 8707610877302113878028) (lf 1597587)) (node (lf 221199) (lf 1116987273641295907) (lf 8707809066472044118084) (lf 221199)) (node (lf 56630687883271) (lf 8855274910680699322396) (lf 56630687883271) (lf 56630687883271)) (node (lf 16577781927) (lf 1044957718224109576) (lf 16577781927) (lf 16577781927))) (node (node (lf 5033271307) (lf 3227955) (lf 9002776801278559600660) (lf 5033271307)) (node (lf 1515657) (lf 1135024766928781398) (lf 1515657) (lf 1515657)) (node (lf 100949364644900102929465414) (lf 963864884029325356) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584211047) (lf 91265841102886) (lf 7584211047) (lf 7584211047))) (node (node (lf 3422773267) (lf 3391835) (lf 9002956955159259398182) (lf 3422773267)) (node (lf 102816619585683) (lf 9297978747454954586128) (lf 102816619585683) (lf 102816619585683)) (node (lf 1761433) (lf 927841584434233398) (lf 1761433) (lf 1761433)) (node (lf 139104933028083) (lf 990899676537126980) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10330428900450345598996) (lf 878285499884830736) (lf 8707746009480191049784) (lf 10330428900450345598996)) (node (lf 12416622745) (lf 7600878297068635340824) (lf 12416622745) (lf 12416622745)) (node (lf 778327) (lf 8043744299713359953998) (lf 778327) (lf 778327)) (node (lf 16846315707) (lf 6789032397843495747592) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1220741) (lf 3350935) (lf 8117396131735627300876) (lf 1220741)) (node (lf 999887088542466190) (lf 1135014320561684532) (lf 8707809069770579001418) (lf 999887088542466190)) (node (lf 1908933) (lf 1134992876326518812) (lf 1908933) (lf 1908933)) (node (lf 1908967) (lf 891789698409218060) (lf 1908967) (lf 1908967))) (node (node (lf 24740957921293) (lf 3277117) (lf 882786895388966932) (lf 24740957921293)) (node (lf 15771984011) (lf 684626312492679184) (lf 15771984011) (lf 15771984011)) (node (lf 7584096337) (lf 9298239971626505338924) (lf 7584096337) (lf 7584096337)) (node (lf 7584211049) (lf 1004403883919212594) (lf 7584211049) (lf 7584211049))) (node (node (lf 29139004497941) (lf 3260771) (lf 8117450191423830261802) (lf 29139004497941)) (node (lf 33538930286613) (lf 8265069165716397735952) (lf 33538930286613) (lf 33538930286613)) (node (lf 104576584825608357357895706) (lf 1008908577555349562) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 7986667575) (lf 1062958370959122502) (lf 7986667575) (lf 7986667575))) (node (node (lf 1946378259) (lf 1080971122617221136) (lf 8707908139066776682552) (lf 1946378259)) (node (lf 137451504287914) (lf 7896134288639582126104) (lf 137451504287914) (lf 137451504287914)) (node (lf 843877) (lf 1008926169741606996) (lf 843877) (lf 843877)) (node (lf 114852675792889672121417788) (lf 7231889363602151653384) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 13355786375) (lf 3424537) (lf 8117450174931155845132) (lf 13355786375)) (node (lf 15100813465) (lf 1008913531397734458) (lf 9003074072938827055186) (lf 15100813465)) (node (lf 1053955576127045770) (lf 9150395803058917769260) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040960235) (lf 1099000914021089292) (lf 16040960235) (lf 16040960235))) (node (node (lf 774704907278172292) (lf 3260743) (lf 7748542319452104507412) (lf 774704907278172292)) (node (lf 130303739125901) (lf 8264843985735028801552) (lf 130303739125901) (lf 130303739125901)) (node (lf 133605092909203) (lf 1080962874132135988) (lf 133605092909203) (lf 133605092909203)) (node (lf 1990771) (lf 1004410481391730744) (lf 1990771) (lf 1990771))) (node (node (lf 99516339658901) (lf 3482023) (lf 1062947375842558002) (lf 99516339658901)) (node (lf 1098979476296319124) (lf 9298140877041540218896) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53332555817045) (lf 113255335444544) (lf 53332555817045) (lf 53332555817045)) (node (lf 13872528070710259515496) (lf 115455096930384) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 8043618171440365453450) (lf 1135014318682636312) (lf 990902974870536252) (lf 8043618171440365453450)) (node (lf 68723839311925) (lf 8265123213309972791320) (lf 68723839311925) (lf 68723839311925)) (node (lf 1990851) (lf 9150666042126304673878) (lf 1990851) (lf 1990851)) (node (lf 1056887) (lf 882780298319200264) (lf 1056887) (lf 1056887))))) (node (node (node (node (lf 155659) (lf 2105473) (lf 9003074032256896827400) (lf 155659)) (node (lf 121506572181645) (lf 878304193461829676) (lf 7748542345840383574084) (lf 121506572181645)) (node (lf 680003) (lf 6862999529118679597084) (lf 680003) (lf 680003)) (node (lf 7449944167) (lf 1004403881100640264) (lf 7449944167) (lf 7449944167))) (node (node (lf 9731907717) (lf 3244331) (lf 8707908114877520871436) (lf 9731907717)) (node (lf 1368199) (lf 117660831105108) (lf 1368199) (lf 1368199)) (node (lf 6241689613) (lf 94563637657644) (lf 6241689613) (lf 6241689613)) (node (lf 139104396091621) (lf 1062930883168428052) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 82209907356971112272592904) (lf 3342673) (lf 828753596270444582) (lf 82209907356971112272592904)) (node (lf 167133284139024) (lf 810727103401459728) (lf 167133284139024) (lf 167133284139024)) (node (lf 12618104422856248573974) (lf 9150593965840568942644) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68727329415221) (lf 129749620351036) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 14429642887) (lf 3441021) (lf 882806686598266936) (lf 14429642887)) (node (lf 66524816023607) (lf 8264916047727113371672) (lf 66524816023607) (lf 66524816023607)) (node (lf 139103322218715) (lf 1135026961187029056) (lf 139103322218715) (lf 139103322218715)) (node (lf 8389615723) (lf 1062970465587028060) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 1409359877) (lf 17248952545) (lf 765688907835981836) (lf 1409359877)) (node (lf 778263) (lf 878301994975412276) (lf 9003002007648207601732) (lf 778263)) (node (lf 12027736550504384708614) (lf 85767544635420) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 66528037642343) (lf 1098953083654496264) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5033517067) (lf 3424565) (lf 7453286327881157722132) (lf 5033517067)) (node (lf 1400875) (lf 1135026965952036954) (lf 1400875) (lf 1400875)) (node (lf 113813078204559) (lf 1116987273641623596) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194347) (lf 1004423674323501094) (lf 16175194347) (lf 16175194347))) (node (node (lf 12013707411) (lf 3539291) (lf 828755793951522858) (lf 12013707411)) (node (lf 837769598330101906) (lf 8855274904083629555728) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 16711950489) (lf 1008906378532257846) (lf 16711950489) (lf 16711950489)) (node (lf 139104933028021) (lf 1062957271447273535) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10268893333) (lf 878296495001272336) (lf 909828285167910968) (lf 10268893333)) (node (lf 1531963) (lf 837753097870065688) (lf 1531963) (lf 1531963)) (node (lf 1827031) (lf 8265123242996786741326) (lf 1827031) (lf 1827031)) (node (lf 2072701) (lf 7453115184498247565320) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1006706695) (lf 3260681) (lf 882782497342455820) (lf 1006706695)) (node (lf 4362346525) (lf 107214598209590) (lf 9003074068540780544074) (lf 4362346525)) (node (lf 1663051) (lf 9150548916650155622428) (lf 1663051) (lf 1663051)) (node (lf 1908965) (lf 76971183169548) (lf 1908965) (lf 1908965))) (node (node (lf 80999653353768227677749252) (lf 3440961) (lf 1044916484390223892) (lf 80999653353768227677749252)) (node (lf 3020251149) (lf 8043465042451602014224) (lf 3020251149) (lf 3020251149)) (node (lf 12396716473473078771728) (lf 8855256909476329340980) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7584194665) (lf 1004411580500721714) (lf 7584194665) (lf 7584194665))) (node (node (lf 46732801155093) (lf 3211625) (lf 8117477213021594533930) (lf 46732801155093)) (node (lf 11363716797751741530132) (lf 963849490866536464) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 138003542139083) (lf 8043708259921224646714) (lf 138003542139083) (lf 138003542139083)) (node (lf 16712130743) (lf 111057050402890) (lf 16712130743) (lf 16712130743))) (node (node (lf 3959644179) (lf 878296495538143256) (lf 909834881834975292) (lf 3959644179)) (node (lf 35738222026805) (lf 9150512885654113337368) (lf 35738222026805) (lf 35738222026805)) (node (lf 843843) (lf 1117015860944044116) (lf 843843) (lf 843843)) (node (lf 139105067180253) (lf 7231925392399170682888) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 13355901063) (lf 3391773) (lf 891789697402585100) (lf 13355901063)) (node (lf 352291) (lf 113262784528448) (lf 352291) (lf 352291)) (node (lf 6241787979) (lf 7600878308063751618604) (lf 6241787979) (lf 6241787979)) (node (lf 16040943819) (lf 828743701672427540) (lf 16040943819) (lf 16040943819))) (node (node (lf 5301723147) (lf 3195211) (lf 990873288056635412) (lf 5301723147)) (node (lf 16040419495) (lf 6641602564839673528336) (lf 16040419495) (lf 16040419495)) (node (lf 1089988771729391762) (lf 8265069185507607035956) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8255332435) (lf 122607895183416) (lf 8255332435) (lf 8255332435))) (node (node (lf 702645114753925252) (lf 3228021) (lf 8560172053591711318066) (lf 702645114753925252)) (node (lf 93694038668630720082395158) (lf 9150666003643397701648) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6241869909) (lf 1117005965339246656) (lf 6241869909) (lf 6241869909)) (node (lf 13872528070710125199416) (lf 127550328922192) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 33537319477261) (lf 878304192388087836) (lf 120952453726268) (lf 33537319477261)) (node (lf 33538661785629) (lf 9150593950447406153752) (lf 33538661785629) (lf 33538661785629)) (node (lf 7852597349) (lf 9150593986731289870426) (lf 7852597349) (lf 7852597349)) (node (lf 1007727) (lf 1098953083654209544) (lf 1007727) (lf 1007727))))) (node (node (node (node (lf 1138821) (lf 8658067521) (lf 7231790286609372577804) (lf 1138821)) (node (lf 990879889489084556) (lf 927848737165393964) (lf 9002920942854914785348) (lf 990879889489084556)) (node (lf 1728707) (lf 8855247889082935050268) (lf 1728707) (lf 1728707)) (node (lf 7449927751) (lf 1004410478170505224) (lf 7449927751) (lf 7449927751))) (node (node (lf 1122437) (lf 3391789) (lf 7748380189865518874644) (lf 1122437)) (node (lf 12282290311) (lf 123158389325908) (lf 12282290311) (lf 12282290311)) (node (lf 12249052440094292082700) (lf 1080958476085624876) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 1135039063399416036) (lf 1004396186532397094) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 720655664502898824) (lf 3293523) (lf 1098969576328626214) (lf 720655664502898824)) (node (lf 92487031301390908245950482) (lf 8855247882485865283600) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16577650887) (lf 9298276004821570879540) (lf 16577650887) (lf 16577650887)) (node (lf 66528306045013) (lf 891820484734795844) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 13745439023113) (lf 3383707) (lf 990893079265771576) (lf 13745439023113)) (node (lf 66524279119897) (lf 6715425574329711493144) (lf 66524279119897) (lf 66524279119897)) (node (lf 138553499295962) (lf 1117024657037197376) (lf 138553499295962) (lf 138553499295962)) (node (lf 8255266875) (lf 1062977062656868447) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 4630683653) (lf 3195139) (lf 801717703512834060) (lf 4630683653)) (node (lf 1319055) (lf 107214463991860) (lf 7748542346939895201862) (lf 1319055)) (node (lf 14430036103) (lf 1116978477548437532) (lf 14430036103) (lf 14430036103)) (node (lf 1621357445551800420) (lf 801717705861644300) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 13624254603) (lf 3506487) (lf 828743699323617300) (lf 13624254603)) (node (lf 90068884532266470469812234) (lf 1117024662070427760) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1071978770998018190) (lf 9150548925446248644652) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040943823) (lf 1099000915765919782) (lf 16040943823) (lf 16040943823))) (node (node (lf 12013756563) (lf 3440993) (lf 93463857561642) (lf 12013756563)) (node (lf 1089973376620322962) (lf 79170474868752) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 51133398278219) (lf 8855401025763917086774) (lf 51133398278219) (lf 51133398278219)) (node (lf 9298276040563618513076) (lf 1099000917779185732) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 88520954912905) (lf 79169132453904) (lf 990893079265935416) (lf 88520954912905)) (node (lf 33539064422427) (lf 927825091357048856) (lf 33539064422427) (lf 33539064422427)) (node (lf 12987084341976450695248) (lf 9150666037728258162766) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 70926889558077) (lf 8707493781512778776584) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 2617368583) (lf 3457297) (lf 990868890009960460) (lf 2617368583)) (node (lf 6509830169) (lf 1080971125167358006) (lf 1062970465587003472) (lf 6509830169)) (node (lf 50033081278475) (lf 9150666010240467468316) (lf 50033081278475) (lf 50033081278475)) (node (lf 2040041) (lf 1004418175020449804) (lf 2040041) (lf 2040041))) (node (node (lf 86321394720901) (lf 3178821) (lf 882786896194338836) (lf 86321394720901)) (node (lf 59926403964941) (lf 9297843639466133225488) (lf 59926403964941) (lf 59926403964941)) (node (lf 50033618214931) (lf 8855274923874838855732) (lf 50033618214931) (lf 50033618214931)) (node (lf 132507192107241) (lf 1004418177570586674) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 83418980840616371656237074) (lf 3178861) (lf 9003074050948594499626) (lf 83418980840616371656237074)) (node (lf 134702591025331) (lf 1116971880478834704) (lf 134702591025331) (lf 134702591025331)) (node (lf 120410684874907) (lf 1080966172667183162) (lf 120410684874907) (lf 120410684874907)) (node (lf 16577781943) (lf 990902975072010314) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537361547) (lf 107212584779800) (lf 1044942872669356092) (lf 10537361547)) (node (lf 33539064504365) (lf 1080947480969510936) (lf 33539064504365) (lf 33539064504365)) (node (lf 1925349) (lf 1135043453861691476) (lf 1925349) (lf 1925349)) (node (lf 139104664527069) (lf 9002812823478508863496) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 13745036271623) (lf 3359007) (lf 8117477196528920117260) (lf 13745036271623)) (node (lf 1876141) (lf 123158389325888) (lf 1876141) (lf 1876141)) (node (lf 7315480645) (lf 8264961094718503436332) (lf 7315480645) (lf 7315480645)) (node (lf 9224444023324234301610) (lf 1004410478975811604) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13892722831) (lf 3375437) (lf 8117513229723985657876) (lf 13892722831)) (node (lf 15973302438) (lf 7600833256674315042832) (lf 15973302438) (lf 15973302438)) (node (lf 64327672045651) (lf 1008905279020630068) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846332147) (lf 1062950674377728056) (lf 16846332147) (lf 16846332147))) (node (node (lf 810733705035423876) (lf 3375481) (lf 8117477217419641045042) (lf 810733705035423876)) (node (lf 93696104730988573316399126) (lf 702645109048705048) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6241869853) (lf 123151745450048) (lf 6241869853) (lf 6241869853)) (node (lf 16712130793) (lf 134148203995216) (lf 16712130793) (lf 16712130793))) (node (node (lf 51131384569869) (lf 927848736091652124) (lf 990907372917112892) (lf 51131384569869)) (node (lf 95509714830349899919687724) (lf 6641602571436743295004) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 7852564549) (lf 9298240000213807661152) (lf 7852564549) (lf 7852564549)) (node (lf 115457138689183988937637950) (lf 8117450172732132589576) (lf 115457138689183988937637950) (lf 115457138689183988937637950))))) (node (node (node (node (lf 1204359) (lf 8657969249) (lf 9002677717688710758412) (lf 1204359)) (node (lf 270359) (lf 1008913530458210348) (lf 1062957271447371844) (lf 270359)) (node (lf 1630279) (lf 8855256896282189807644) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 122604673957896) (lf 15638257831) (lf 15638257831))) (node (node (lf 1253513) (lf 3309873) (lf 7231889370199221420052) (lf 1253513)) (node (lf 1908903) (lf 981902379597906006) (lf 1908903) (lf 1908903)) (node (lf 44535523139655) (lf 7896134299634698403884) (lf 44535523139655) (lf 44535523139655)) (node (lf 1135037413930598572) (lf 882796792805621798) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1204243) (lf 3424599) (lf 8707745999584586399782) (lf 1204243)) (node (lf 133602945179827) (lf 819734302656217104) (lf 133602945179827) (lf 133602945179827)) (node (lf 1843415) (lf 1008906378532094006) (lf 1843415) (lf 1843415)) (node (lf 112434676557187077582389332) (lf 107758515519556) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 31338296188949) (lf 3506559) (lf 7453367412465659838520) (lf 31338296188949)) (node (lf 136901614297269) (lf 8855247886883911794712) (lf 136901614297269) (lf 136901614297269)) (node (lf 138553499295900) (lf 981897974504915022) (lf 138553499295900) (lf 138553499295900)) (node (lf 16980599019) (lf 1099008059235991647) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 13221568645) (lf 3260675) (lf 7231952416195958210572) (lf 13221568645)) (node (lf 1826971) (lf 1080971125033140276) (lf 1044946171204337738) (lf 1826971)) (node (lf 13356277897) (lf 963856087936303132) (lf 13356277897) (lf 13356277897)) (node (lf 16175145191) (lf 122604942229516) (lf 16175145191) (lf 16175145191))) (node (node (lf 13624369291) (lf 3440955) (lf 7748461254658811691028) (lf 13624369291)) (node (lf 102815948431499) (lf 6346364587667236257808) (lf 102815948431499) (lf 102815948431499)) (node (lf 5436465169) (lf 8855446056262632734764) (lf 5436465169) (lf 5436465169)) (node (lf 1958095) (lf 909820589593149482) (lf 1958095) (lf 1958095))) (node (node (lf 1220629) (lf 3539297) (lf 7305793452179133595690) (lf 1220629)) (node (lf 64325255864371) (lf 1080943082922835984) (lf 64325255864371) (lf 64325255864371)) (node (lf 67626072694811) (lf 9298239977124063477814) (lf 67626072694811) (lf 67626072694811)) (node (lf 1135043461982748852) (lf 122608834707526) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 12416458905) (lf 107212048072720) (lf 8117513249515194957880) (lf 12416458905)) (node (lf 94905178124558541550665754) (lf 1080947480969347096) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12987084341976450596896) (lf 1008923970718318676) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 68726792364093) (lf 7748299118475156291592) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 4765048839) (lf 3293461) (lf 7305793435686459179020) (lf 4765048839)) (node (lf 10805813401) (lf 927848738104918074) (lf 1099008059235991632) (lf 10805813401)) (node (lf 129207314800843) (lf 810742496564248620) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315742763) (lf 1044957718492545036) (lf 7315742763) (lf 7315742763))) (node (node (lf 6346382602072256233604) (lf 3342661) (lf 8707745989688981749780) (lf 6346382602072256233604)) (node (lf 59927477723149) (lf 6862891436130552741904) (lf 59927477723149) (lf 59927477723149)) (node (lf 102158438020455122562727954) (lf 98961684168756) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 132507124990184) (lf 1098976173398417458) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 86321931657363) (lf 3211631) (lf 9002839868166017318962) (lf 86321931657363)) (node (lf 12416622741) (lf 8855401004873196158992) (lf 12416622741) (lf 12416622741)) (node (lf 9224371956933029675162) (lf 9298140900131284402234) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 66528440393833) (lf 1062960569982378058) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14698111123) (lf 981891931351760920) (lf 1062958370958917692) (lf 14698111123)) (node (lf 68723570860077) (lf 8265105198911463276568) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990887) (lf 9298140915524447191126) (lf 1990887) (lf 1990887)) (node (lf 1153060609606910172) (lf 828737103596027912) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 1188963496369373188) (lf 3522847) (lf 990868890010124300) (lf 1188963496369373188)) (node (lf 12148121733) (lf 113255335444515) (lf 12148121733) (lf 12148121733)) (node (lf 7315480589) (lf 837764092986343468) (lf 7315480589) (lf 7315480589)) (node (lf 8389533805) (lf 81370236452884) (lf 8389533805) (lf 8389533805))) (node (node (lf 13892706439) (lf 3359055) (lf 9003001981259928535060) (lf 13892706439)) (node (lf 4362444817) (lf 8264916043329066860560) (lf 4362444817) (lf 4362444817)) (node (lf 64327135158293) (lf 8265105214304626065460) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880243) (lf 122608700391484) (lf 16577880243) (lf 16577880243))) (node (node (lf 5838921751) (lf 3539321) (lf 1062947375842721842) (lf 5838921751)) (node (lf 1107986675685277846) (lf 8855139800492854706200) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 53332555767837) (lf 981902372551442496) (lf 53332555767837) (lf 53332555767837)) (node (lf 16712114409) (lf 1044950569250971730) (lf 16712114409) (lf 16712114409))) (node (node (lf 85837127663780156267462668) (lf 1008913529384468508) (lf 1062977062656868412) (lf 85837127663780156267462668)) (node (lf 516151) (lf 7600833263271384809500) (lf 516151) (lf 516151)) (node (lf 1908965) (lf 122608834625599) (lf 1908965) (lf 1908965)) (node (lf 2105567) (lf 8707773004689676255240) (lf 2105567) (lf 2105567)))))) (node (node (node (node (node (lf 286725) (lf 2023647) (lf 9002956938666584981512) (lf 286725)) (node (lf 88521223348365) (lf 819749693805658147) (lf 8707755023276515573828) (lf 88521223348365)) (node (lf 565315) (lf 8855211860285916020764) (lf 565315) (lf 565315)) (node (lf 2007269) (lf 747672311309844488) (lf 2007269) (lf 2007269))) (node (node (lf 10268778631) (lf 3309863) (lf 9002956940865608237068) (lf 10268778631)) (node (lf 1324114368157466630) (lf 1080977173353726030) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 6241787917) (lf 9150422824656682041388) (lf 6241787917) (lf 6241787917)) (node (lf 139104396091627) (lf 1004423673115541524) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 44531361882121) (lf 3539279) (lf 8707628905994274553894) (lf 44531361882121)) (node (lf 167133284139052) (lf 6862999522521609830416) (lf 167133284139052) (lf 167133284139052)) (node (lf 1761367) (lf 9150566944242804670516) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 120952655151164) (lf 2007157) (lf 2007157))) (node (node (lf 12282159251) (lf 3375485) (lf 8707908135768241799218) (lf 12282159251)) (node (lf 31339772813337) (lf 7600833261072361553944) (lf 31339772813337) (lf 31339772813337)) (node (lf 6241820701) (lf 1008926169741606976) (lf 6241820701) (lf 6241820701)) (node (lf 9445854497302812360888) (lf 1099000918718709842) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 873778601320824964) (lf 17249050849) (lf 6789167508031340363788) (lf 873778601320824964)) (node (lf 516123) (lf 1116987273641484332) (lf 9002956971651933814852) (lf 516123)) (node (lf 12027736550504854511682) (lf 9150422815860589019164) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15503777959) (lf 1062924286098661384) (lf 15503777959) (lf 15503777959))) (node (node (lf 2885804043) (lf 3277107) (lf 6789203541226405904404) (lf 2885804043)) (node (lf 1908921) (lf 1008926176385433690) (lf 1908921) (lf 1908921)) (node (lf 100949364644900102929465358) (lf 981879282807242796) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584211023) (lf 122606687223846) (lf 7584211023) (lf 7584211023))) (node (node (lf 5570453523) (lf 3440987) (lf 801734196187250730) (lf 5570453523)) (node (lf 133603213631667) (lf 837748699823554576) (lf 133603213631667) (lf 133603213631667)) (node (lf 16711868569) (lf 8265069186607118663734) (lf 16711868569) (lf 16711868569)) (node (lf 136905641320629) (lf 1004423676336767044) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10330428900450345598984) (lf 878287698908119056) (lf 9002893914660080746552) (lf 10330428900450345598984)) (node (lf 16711622837) (lf 819738700702728216) (lf 16711622837) (lf 16711622837)) (node (lf 778319) (lf 8265105228598277226574) (lf 778319) (lf 778319)) (node (lf 16846250203) (lf 630578718649188360) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 13221666949) (lf 3178761) (lf 8560117989505461846028) (lf 13221666949)) (node (lf 1318945) (lf 878304194132918326) (lf 9002956974950468698186) (lf 1318945)) (node (lf 1613961) (lf 8043744272225569259548) (lf 1613961) (lf 1613961)) (node (lf 16175145189) (lf 1004411577950584844) (lf 16175145189) (lf 16175145189))) (node (node (lf 1946296333) (lf 3350935) (lf 909808493555843092) (lf 1946296333)) (node (lf 1053944578930204810) (lf 7600743184681767469072) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 6510223377) (lf 9298276000423524368428) (lf 6510223377) (lf 6510223377)) (node (lf 7584211025) (lf 122607492366386) (lf 7584211025) (lf 7584211025))) (node (node (lf 46731190542357) (lf 3309923) (lf 8560172049193664806954) (lf 46731190542357)) (node (lf 64325524332597) (lf 8855364976076177129488) (lf 64325524332597) (lf 64325524332597)) (node (lf 121510733439179) (lf 1080966172667019322) (lf 121510733439179) (lf 121510733439179)) (node (lf 16712130803) (lf 1062972120894373958) (lf 16712130803) (lf 16712130803))) (node (node (lf 1946378251) (lf 1116999919636250640) (lf 9003056044246666379320) (lf 1946378251)) (node (lf 137451504287898) (lf 8043708241229526974488) (lf 137451504287898) (lf 137451504287898)) (node (lf 942181) (lf 1080983764853276756) (lf 942181) (lf 942181)) (node (lf 114852675792886373586534460) (lf 8707628889501600137224) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 11208351879) (lf 3490073) (lf 8560172032700990390284) (lf 11208351879)) (node (lf 15100813457) (lf 1080971125435793466) (lf 9003056064037875679324) (lf 15100813457)) (node (lf 1053962173196812426) (lf 9297969755648862617644) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846266603) (lf 1004393986301149204) (lf 16846266603) (lf 16846266603))) (node (node (lf 774704907479523460) (lf 3293511) (lf 8117477200926966628372) (lf 774704907479523460)) (node (lf 15906218125) (lf 8855139796094808195088) (lf 15906218125) (lf 15906218125)) (node (lf 133605361344659) (lf 1116991671687970868) (lf 133605361344659) (lf 133605361344659)) (node (lf 8255348851) (lf 1004411580903374904) (lf 8255348851) (lf 8255348851))) (node (node (lf 99516071190661) (lf 3506545) (lf 1098976173398392882) (lf 99516071190661)) (node (lf 1499191) (lf 8855446040869469945872) (lf 1499191) (lf 1499191)) (node (lf 6510321755) (lf 963883575726948416) (lf 6510321755) (lf 6510321755)) (node (lf 13872528070710259515448) (lf 122609640030288) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1286173) (lf 878296495806578716) (lf 1062960569982206012) (lf 1286173)) (node (lf 35738221912093) (lf 8855419023669752184856) (lf 35738221912093) (lf 35738221912093)) (node (lf 1089999768121016514) (lf 9298239994716249522262) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 1056879) (lf 74772159889416) (lf 1056879) (lf 1056879))))) (node (node (node (node (lf 548875) (lf 8658067577) (lf 6272559594774731063308) (lf 548875)) (node (lf 720662262378037388) (lf 94562295316515) (lf 8117477227315245695044) (lf 720662262378037388)) (node (lf 1614019) (lf 810733699129049116) (lf 1614019) (lf 1614019)) (node (lf 7986815079) (lf 74773166522376) (lf 7986815079) (lf 7986815079))) (node (node (lf 9731907717) (lf 3260715) (lf 9003074034455920082956) (lf 9731907717)) (node (lf 1892519) (lf 119852807913507) (lf 1892519) (lf 1892519)) (node (lf 7315431437) (lf 963864884029161516) (lf 7315431437) (lf 7315431437)) (node (lf 132507057823917) (lf 1062972117538930708) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 79724190736521) (lf 3162451) (lf 882796790993616934) (lf 79724190736521)) (node (lf 1466419) (lf 7896017190651223769104) (lf 1466419) (lf 1466419)) (node (lf 14430134471) (lf 9298167918430513791028) (lf 14430134471) (lf 14430134471)) (node (lf 68727597867109) (lf 129749620613180) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14429905047) (lf 3506557) (lf 909828284765143096) (lf 14429905047)) (node (lf 66524279136281) (lf 8855211858086892765208) (lf 66524279136281) (lf 66524279136281)) (node (lf 123709890977949) (lf 1080987063388209216) (lf 123709890977949) (lf 123709890977949)) (node (lf 8389615707) (lf 1062972122370768988) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 4630585349) (lf 1157563659344281824) (lf 8560054939110678544396) (lf 4630585349)) (node (lf 86441664369572614215221262) (lf 878304193998700596) (lf 8707908145663846449220) (lf 86441664369572614215221262)) (node (lf 14430101703) (lf 981870486714056732) (lf 14430101703) (lf 14430101703)) (node (lf 66528037642341) (lf 666609717040283660) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9597722763) (lf 3506485) (lf 801722102901522452) (lf 9597722763)) (node (lf 10994520700901422022666) (lf 1080987068958376032) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 131405532717199) (lf 1135001672419541036) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194343) (lf 1044926379995160614) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161191059) (lf 3318163) (lf 828755795293700138) (lf 14161191059)) (node (lf 1089973376620331187) (lf 9150422809263519252496) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 2039961) (lf 1116992771199762486) (lf 2039961) (lf 2039961)) (node (lf 136905641205941) (lf 1062957271447494724) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 101715094462601) (lf 878300893047848976) (lf 8117477220718175928376) (lf 101715094462601)) (node (lf 33539064487979) (lf 837753099212242968) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827023) (lf 8855446074954330406990) (lf 1827023) (lf 1827023)) (node (lf 68727732084845) (lf 630578719991365640) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 1543577607) (lf 3293449) (lf 909804095509331980) (lf 1543577607)) (node (lf 6509830173) (lf 963877534855512118) (lf 990907372917112912) (lf 6509830173)) (node (lf 6107553867) (lf 9298122869240100470812) (lf 6107553867) (lf 6107553867)) (node (lf 16712081641) (lf 76972189941772) (lf 16712081641) (lf 16712081641))) (node (node (lf 86321394720907) (lf 3506497) (lf 1062930883168141332) (lf 86321394720907)) (node (lf 7315234859) (lf 8264825971336519286800) (lf 7315234859) (lf 7315234859)) (node (lf 1728595) (lf 9150404814656219037748) (lf 1728595) (lf 1728595)) (node (lf 7584194641) (lf 909824987639660594) (lf 7584194641) (lf 7584194641))) (node (node (lf 46732801187861) (lf 3228009) (lf 990885382684540970) (lf 46732801187861)) (node (lf 11363716799950966136852) (lf 981863889644453904) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 121510733373595) (lf 8265069188806141919290) (lf 121510733373595) (lf 121510733373595)) (node (lf 16577880279) (lf 122609103142986) (lf 16577880279) (lf 16577880279))) (node (node (lf 6107389979) (lf 878300893584719896) (lf 107757508788284) (lf 6107389979)) (node (lf 35738222026797) (lf 963853888913047576) (lf 35738222026797) (lf 35738222026797)) (node (lf 843811) (lf 1135030259721961556) (lf 843811) (lf 843811)) (node (lf 141304224719085) (lf 801715505831755784) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 13356032135) (lf 3440925) (lf 9002902897670079692812) (lf 13356032135)) (node (lf 417827) (lf 13086916672) (lf 417827) (lf 417827)) (node (lf 7315529803) (lf 819749695819005996) (lf 7315529803) (lf 7315529803)) (node (lf 16846250187) (lf 1004403881905946644) (lf 16846250187) (lf 16846250187))) (node (node (lf 5301723143) (lf 3244363) (lf 1044916484390387732) (lf 5301723143)) (node (lf 16040419471) (lf 6715389541134645952528) (lf 16040419471) (lf 16040419471)) (node (lf 1089990970752647314) (lf 8855364995867386429492) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8255332403) (lf 1004418177973239864) (lf 8255332403) (lf 8255332403))) (node (node (lf 810733705035423890) (lf 3277173) (lf 8707746006181656166450) (lf 810733705035423890)) (node (lf 93696104730989123407855654) (lf 9298239956233342550032) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725718605909) (lf 1135020364117164096) (lf 68725718605909) (lf 68725718605909)) (node (lf 136905775554793) (lf 127558314950736) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 33537050976269) (lf 85766202220572) (lf 127550328799292) (lf 33537050976269)) (node (lf 68723570810925) (lf 9150666008041444212760) (lf 68723570810925) (lf 68723570810925)) (node (lf 7047258181) (lf 9298239996915272777818) (lf 7047258181) (lf 7047258181)) (node (lf 1007711) (lf 7453367386077380771848) (lf 1007711) (lf 1007711))))) (node (node (node (node (lf 1204357) (lf 8658034801) (lf 666609716033650700) (lf 1204357)) (node (lf 990878240020267148) (lf 107213927120940) (lf 945863679390908484) (lf 990878240020267148)) (node (lf 1613893) (lf 9150395794262824747036) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 1004411577682149384) (lf 6912794663) (lf 6912794663))) (node (node (lf 10268844169) (lf 3178801) (lf 8707610881700160389140) (lf 10268844169)) (node (lf 15503646887) (lf 131954482479188) (lf 15503646887) (lf 15503646887)) (node (lf 12249124504285802479628) (lf 1116987273641459756) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 9298240007368016167084) (lf 1004400584578973734) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 79724123619464) (lf 3342675) (lf 7453367402570055188518) (lf 79724123619464)) (node (lf 92487031319405306755432466) (lf 9150395787665754980368) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14430036119) (lf 837769590544482358) (lf 14430036119) (lf 14430036119)) (node (lf 66528306044981) (lf 1004411581708681284) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 31337759301653) (lf 3408255) (lf 1044936275599523896) (lf 31337759301653)) (node (lf 66524816023577) (lf 810731500105793560) (lf 66524816023577) (lf 66524816023577)) (node (lf 123160135155868) (lf 1135039055815114816) (lf 123160135155868) (lf 123160135155868)) (node (lf 8255135803) (lf 1062977070374420584) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 9463472261) (lf 3219847) (lf 801717704855011340) (lf 9463472261)) (node (lf 1826977) (lf 963877534721294388) (lf 1062958370958999622) (lf 1826977)) (node (lf 127008023109831) (lf 1134992876326354972) (lf 127008023109831) (lf 127008023109831)) (node (lf 1621361843598311524) (lf 1004400582834143244) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 11476787339) (lf 3522871) (lf 7231952420594004721684) (lf 11476787339)) (node (lf 12550774955) (lf 1135039060579942512) (lf 12550774955) (lf 12550774955)) (node (lf 8781650092016033906830) (lf 9298122878036193493036) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1958123) (lf 122606955495466) (lf 1958123) (lf 1958123))) (node (node (lf 14161240211) (lf 3473761) (lf 1044928579018129450) (lf 14161240211)) (node (lf 1482805) (lf 963849490866372624) (lf 1482805) (lf 1482805)) (node (lf 67626206978123) (lf 8265123229802647207990) (lf 67626206978123) (lf 67626206978123)) (node (lf 1135043461982863540) (lf 909835982755938374) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 10805780629) (lf 79169334018064) (lf 1044936275599687736) (lf 10805780629)) (node (lf 67623924949019) (lf 83568521379864) (lf 67623924949019) (lf 67623924949019)) (node (lf 12986944728738600452128) (lf 9298239990318203011150) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 68727329366109) (lf 9002641686692668473352) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 4764852231) (lf 3178773) (lf 1044912086343712780) (lf 4764852231)) (node (lf 4362346513) (lf 1116999922186387510) (lf 1098999263142838352) (lf 4362346513)) (node (lf 58829174300683) (lf 6715425585324827770924) (lf 58829174300683) (lf 58829174300683)) (node (lf 1925227) (lf 990868890211549196) (lf 1925227) (lf 1925227))) (node (node (lf 95117487743109) (lf 3195205) (lf 7748515297854340235284) (lf 95117487743109)) (node (lf 4094009357) (lf 6346382602065745772560) (lf 4094009357) (lf 4094009357)) (node (lf 102158438020456222141603906) (lf 9150422829054728552500) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 141303419347177) (lf 1004423675128807474) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 83418980840614172431630340) (lf 3195245) (lf 828760191998033970) (lf 83418980840614172431630340)) (node (lf 12148170901) (lf 1134986279256752144) (lf 12148170901) (lf 12148170901)) (node (lf 138003407790235) (lf 1135009369000935482) (lf 138003407790235) (lf 138003407790235)) (node (lf 16577650871) (lf 1004423676739420234) (lf 16577650871) (lf 16577650871))) (node (node (lf 12550643867) (lf 927848735823216664) (lf 1062957271447273532) (lf 12550643867)) (node (lf 33539064504349) (lf 1116976278525345816) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990885) (lf 8265123247394833252438) (lf 1990885) (lf 1990885)) (node (lf 9445872513900345131228) (lf 828737102253850632) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 13745036271621) (lf 3408159) (lf 8707773006888699510796) (lf 13745036271621)) (node (lf 1482885) (lf 131954482479168) (lf 1482885) (lf 1482885)) (node (lf 5033730061) (lf 8855256905078282829868) (lf 5033730061) (lf 5033730061)) (node (lf 1941613) (lf 1004411578487455764) (lf 1941613) (lf 1941613))) (node (node (lf 1171595) (lf 3391821) (lf 8560235087493820203028) (lf 1171595)) (node (lf 15973302414) (lf 774698306382430224) (lf 15973302414) (lf 15973302414)) (node (lf 51132995624981) (lf 1080962874132299828) (lf 51132995624981) (lf 51132995624981)) (node (lf 16443662547) (lf 1062972119954849848) (lf 16443662547) (lf 16443662547))) (node (node (lf 1237015) (lf 3424633) (lf 9002920932959310135346) (lf 1237015)) (node (lf 101717107957911) (lf 702645110390882328) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718605853) (lf 131948912214080) (lf 68725718605853) (lf 68725718605853)) (node (lf 16712130745) (lf 134155384815696) (lf 16712130745) (lf 16712130745))) (node (node (lf 85837127537679366701088780) (lf 107212853379100) (lf 1098993765584617532) (lf 85837127537679366701088780)) (node (lf 95509714816837451367415836) (lf 6715389547731715719196) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15906709733) (lf 9298276029010826690656) (lf 15906709733) (lf 15906709733)) (node (lf 2105595) (lf 8707745983091911983112) (lf 2105595) (lf 2105595))))) (node (node (node (node (lf 1597575) (lf 8657969217) (lf 747674507984289804) (lf 1597575)) (node (lf 270351) (lf 1080958476085461027) (lf 1098986069003206724) (lf 270351)) (node (lf 56630687948871) (lf 837755296893321244) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040911047) (lf 945830694914506760) (lf 16040911047) (lf 16040911047))) (node (node (lf 1138699) (lf 3326257) (lf 7453250299084138692628) (lf 1138699)) (node (lf 12416508041) (lf 1008923977362178134) (lf 12416508041) (lf 12416508041)) (node (lf 61028331806791) (lf 8265069181109560524844) (lf 61028331806791) (lf 61028331806791)) (node (lf 1135039063399366828) (lf 1004410480183771174) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 1812111379) (lf 3490135) (lf 9002893904764476096550) (lf 1812111379)) (node (lf 102816485367955) (lf 8264961079325340647440) (lf 102816485367955) (lf 102816485367955)) (node (lf 16711950551) (lf 1080963973643763766) (lf 16711950551) (lf 16711950551)) (node (lf 112434676557187077582389300) (lf 122608700489796) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 31337759285257) (lf 3539327) (lf 882806687403638840) (lf 31337759285257)) (node (lf 12416639129) (lf 9150395792063801491480) (lf 12416639129) (lf 12416639129)) (node (lf 1826911) (lf 1008919572671791182) (lf 1826911) (lf 1826911)) (node (lf 16980599003) (lf 1099008066416705644) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 10000375941) (lf 3285391) (lf 7453313345080875483148) (lf 10000375941)) (node (lf 1237135) (lf 1116991671687872547) (lf 1062960569982255178) (lf 1237135)) (node (lf 1908935) (lf 1008892084881096732) (lf 1908935) (lf 1908935)) (node (lf 16175145191) (lf 882782497342480396) (lf 16175145191) (lf 16175145191))) (node (node (lf 13624500363) (lf 3506491) (lf 8560117993903508357140) (lf 13624500363)) (node (lf 129205167038635) (lf 6641512492847125954576) (lf 129205167038635) (lf 129205167038635)) (node (lf 62128917192783) (lf 9150593961442522431532) (lf 62128917192783) (lf 62128917192783)) (node (lf 1974385) (lf 93464864358442) (lf 1974385) (lf 1974385))) (node (node (lf 15944596496403) (lf 3162467) (lf 7453367404769078444074) (lf 15944596496403)) (node (lf 33538661834773) (lf 1116971880478670864) (lf 33538661834773) (lf 33538661834773)) (node (lf 67626072629275) (lf 927843783054721082) (lf 67626072629275) (lf 67626072629275)) (node (lf 2023543) (lf 1004418178912763974) (lf 2023543) (lf 2023543))) (node (node (lf 12416393353) (lf 963877532305375248) (lf 9002956965054864048184) (lf 12416393353)) (node (lf 94905178124558541550600218) (lf 1116976278525181976) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 17248821469) (lf 1080981565829988436) (lf 17248821469) (lf 17248821469)) (node (lf 114852675792889672658419804) (lf 8707529810309797806088) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 9597689991) (lf 3326229) (lf 7453367388276404027404) (lf 9597689991)) (node (lf 10805813393) (lf 107214866645050) (lf 8707854110164899299410) (lf 10805813393)) (node (lf 120410416439435) (lf 7896017206044386557996) (lf 120410416439435) (lf 120410416439435)) (node (lf 7449960491) (lf 1062926485121916940) (lf 7449960491) (lf 7449960491))) (node (node (lf 702640716170477700) (lf 3162439) (lf 9002893894868871446548) (lf 702640716170477700)) (node (lf 11068532865973856059404) (lf 702640711002193936) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 102158438020456222074355730) (lf 963869282075672628) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 140753663541484) (lf 1098976173398679602) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 99516071190675) (lf 3285391) (lf 882803388063383602) (lf 99516071190675)) (node (lf 16443187381) (lf 9298122862643030704144) (lf 16443187381) (lf 16443187381)) (node (lf 9224371956933029609626) (lf 9298167921729048674362) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 70926621122665) (lf 1062972121162809418) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12550627467) (lf 1008913529116033048) (lf 1098987168514752572) (lf 12550627467)) (node (lf 68723570860061) (lf 8855401009271242670104) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892547) (lf 8855446079352376918102) (lf 1892547) (lf 1892547)) (node (lf 1139548161054703836) (lf 8117396129536604045320) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1188963496839159814) (lf 3162407) (lf 1044912086343876620) (lf 1188963496839159814)) (node (lf 15369412781) (lf 113262784577614) (lf 15369412781) (lf 15369412781)) (node (lf 6241787973) (lf 837764094328520748) (lf 6241787973) (lf 6241787973)) (node (lf 68727060930605) (lf 122605479264276) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1695887) (lf 3408207) (lf 8707908119275567382548) (lf 1695887)) (node (lf 7583834157) (lf 8855211853688846254096) (lf 7583834157) (lf 7583834157)) (node (lf 64327672045637) (lf 8855401024664405458996) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315731) (lf 122608834625596) (lf 16846315731) (lf 16846315731))) (node (node (lf 10268893331) (lf 3162491) (lf 1098976173398556722) (lf 10268893331)) (node (lf 1107986675685179542) (lf 9150287705672744402968) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 8389402717) (lf 1008923970718318656) (lf 8389402717) (lf 8389402717)) (node (lf 16712114361) (lf 1044957723190165586) (lf 16712114361) (lf 16712114361))) (node (node (lf 85837127663781805736230924) (lf 1080971123422527516) (lf 1099005860212703292) (lf 85837127663781805736230924)) (node (lf 4362575929) (lf 774704903452196892) (lf 4362575929) (lf 4362575929)) (node (lf 16443613413) (lf 127558314950719) (lf 16443613413) (lf 16443613413)) (node (lf 2056439) (lf 1044909887320621064) (lf 2056439) (lf 2056439)))))))
set_option maxRecDepth 524288 in
private def p41214 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24c448d85b9043a142a9d0c8190afa4e349cfc24f127a07e4439c8d310e54e760e7879709a2150a9cdc09904c607029ccc7a107894e5e16183c48b7b16842de46ad8d5e1ab42f3539583060de29c9c24f0afa4e462d088190b721d949c7c93512ef25e44bb538d8b42093c2be85b8a71735dc6c084d11b114e2623a848f20f14e1e87e922d09f649829c2c407006a055c998841889db1c0c2765363a6f22802613d363186a309c1e78c08a7070754069820ea24b209434887d8a23f426489284fb223d47de86891f709f64762276c13909d94e062c3857918a14dfe0638ad2a6fb2efc1e88bb0a6f7414c80984fb20994de653c83d114d14dde20986730bcd4d8e9b18c9707a2321a9bac23104720702449c8c711254dce11b824103814dc6024841aa6df4d9412e823904254db609784eea6d716b42d48530a6d3009c16081df079118962d585ad09d11886312862110154d9e15b83c4862b09bc18a536584ba07029b1c3db07ce35229b0c415025e13b29afc7a1078d4bb641292eca6bb1054276535b8c22014c31b935980fa4d5e4a8884f925e213a837d06f20f212748415355a412485424e921ea6a71e841e4535183ae08529a7c673017e0b1a9a6c80f0e261f0a9a5c25f01b20462818c60706b20a02814d03120520b3c82c503185b20b2c818513985ae44e29a4c5ef0c6d4d1e17a93458d761adc2f3534184da028c15a533fa67e4d04832847521114d0699f934108e641a29a1c5ef08314d0623c933fa0ee41d4245905ea67b121c2418471241d333e084810b1f492e569488b95267a33241cb8ccea67b0e2c1c78ce6972b4a445cf8b95071a2e5a99dc04502d54ce640887c2a66f11ec23b922aa66b09b405682b491b724bc46d485d925e2172999c04105014cc646e885f918e217a802d005201213e47fa5175829e07e28a6d175075e4532259c5a901ea12ca997c0f302314cb640a8402a657168440e84cb0b754ca6985882310154c9e20885af0b5a10e2073c26701cd4c9605682b291432604450532384c64c8607a8114a63f04e4278437187fa0dc298ec84911ad4c6e017802b20c14c66208806901fe10e2894c26d04de44a297ec4110b5e4bf47535317804e4a84194837ca62b02d423153138b5a1a7c01381d304894c462d085bb03ee4c3e499930d931621b2985c79d0f36179a073c0f30235038e071801501cd4c2605a8464a6034c2490e930124154c26984847708ea4202984d23f091e41c2983c66f08c21e8c2f34ffb9fe2400423a8ffaa60b1e7c2c887dca607072c2a2530188fa11d483052bd8b5e03fc95e52ff816a119a97ec06f08714bee2c887dea5f33fc4800848f1f5d4bde97b921d091a420297bc48b0922418297ad07d24aa123c90c411781e6045a979c8cf127324ec49c52f1807e4ae401352ef8f2e073c1de52ed8d5a202a975c5ab0f56202a974c70302720cc210cc6f30bce1d2439c4217842e08c410c52e7868614140908158a5cb185c02e842c9093260c42452e38d661b7a970c1e70a661eb42cd52df8f42202a96ec8250fad4b6e48c899510c14b6641988d4a5af03741008207048925664b98958a5ab1ee4391483f907e25bc39141b58eae063c1be41ab836a06ac12252d38bca175c20d46d78dae1b5440552d18e021eac19952cf89fa048c0ac52cd849e08bc2dc8875132a24c242dc95f10b521de2a2822f124a262c43b52cb8ede1de440552c982f61d04963c1a70ed64b16433893b12f54b0e35886dea58308d411982f9100a0dfa95fc66b0bce008c16349578d660be244cc3fd02f21d0c1b9876b116226544ba41758f3e15720b7c175002e05ba3c0c0b301b91dd63ba878110151b8e20988988dbb1b743fd86e2913319cc05f84649077466414c9112906f1ea41e245c98d9a17ac16c87b90612226444d88371076255c4a786850b9218d295cc12b02520912003c613000e18dc43fd2b910fd4af635e84b28fc316bc35e84b68fbf1f7c3fb87e0a5170d6c94552bb83060e6c0e048eb8b5e12ca444d29f04892116422888891cf24bc47348df930223aa419c83311bd001e00380010c260a1a958c007000a0d0495852b99302252a47cc96511f14ab620792ac9117260444552b7830a091295ac65d0cb644fa489c83f12254ace31b894d906e2532958c3af0dd60c5a453c83f114d238641b88e0910322044c188a2a55f260c44052ad8c0a106a955c8170ecd4aa64c0887ea54f2294446c97311194a963098636a54724dc42ac96510a91a7e0c4818d004d1a6e34f85d50d354a860c58187004d4a7e0c0817f004d4a763cf81d90ab94a6e36f85f70dc14a6645c8995130d4a5e1a99295825a0cc2041c083011a009a949c7fb0e7b0ae417b47378e7a175c39b5291a51e4a441ca838917454a469478d21070e2efa947c393070a0e445d5513985b60b3489c43d587aa3502946c6d10d9e4712945c12d25131be41985287846608e410a5285a50a468c23b91aea50b11ec246919ca5074a0c8d8848f23394a0e23e847723494a06209840f2502479c24791cca50311f423b91d6a4ff49fc9409159068246ea940c347067245fa93fd16123220cf48f9527d846a08ec10a527b8fee49e60eb83c6a4ef104c20791d923d211cc8fd52758d9e1b448fe52738ffa019c0358244a4e3010c20d526f807e05ca936c25b0805) (ReplayFast.packedGroup 6 0x2074983932aa8b70dfc5ca545985e60be435b82c6a8af01cc08d54558392514e0fd9451a61a24cc2db544f847e0702a26c797089e1512a25c2bb0ce9511e0798273288d512620193e3034d511e1c18b9505160bcc17c82b9100a5116950837ea8871eac2b054418d6650fe32986e0a87b1a3c2f3543b81ae034401354398e8a50de0be850ca86b07242c1824f12664c3406381faa867025c1318112a7d71a9c9f55431807e037a195c7a5065550be078811a8657076c19583caa85b03cca15c2b705ed50a604d80e6a84f19f4408858b03961e3c22787c527f61512a12c6770f89508e3e2942190e62642a0fc09b022d507632986dca837132425d8b1719e2506604d941784ce03d408d5415839e1512a09c32506f15046079934aa81f060c1bf442381324f02112c813049e160c2dd893312de23dc986893111fa032c341940b093207ec0ff84970f8e1fb43c6878f0f1608940e281c70a0a1c844b488df10fa20c422d84230951503621885e6888703d425a86e10886046aa05c8130afe1a0ca04d3070b75501e13085930b8550160ec855ea807089435384a6a80308ec08a53ff8f1e15129fec44102354fee463898ea647026499153f9828e07e29fbc3bf055a0bda9fac8cf127216f29f9c0f305ed4fc698781faa7df03cc9a153eda5e616ea9f5c0eb094d4fa605a80e4a7cf07ec98785baa7cb099c2e153e390ce233a9f0c1ad04894f7e0e5878f274713442a1539d81e60adc9a1c6b305ed4cde35e82f6a65b244c46c53258f1e150a988c935123a142a983c7c5260725bc49952fd912621ea97bc94512610186421893080bf017c0308244a5eb210443c52ed845e2522973c6b109694b5e2fa93bca59b1ac436c493b8f1e24ea936c78101ba03dc179499f8d660bd24cec8c11279266e09c87030665266601f92d6932f168496649958e824e8a4c9c24f262116e640c85b891330e3c44c498ba5ee4bd24c4c5a32739261623e9336930700bc9a149818f3a4bb220dc413083525e61fc932c92e716b497e49658cc64c9249dc5a3260524be2099306925700d497342b184da0ac215ac26d05690ace13682b288b7102c22d45bb8b4216ea213c409084d10b6204842c86e70ff41b9428984d60a22142c26b05090a1e135828686eb0ff41ba436f87fa0dba1b6c3fd06d90eee1fd83ba855f09b4157431784de0c5a189c26f0625234e1fc926c88070fe420144db881a136a214c409085110ae204842a89af103426b44df881a137a26cc40d09b115062d185408a8b168c2a244a78b4e129a43ac8d310e9234646988d09183234c46048b791a622da117c93b045d21c649d887091f724ec47d490592762412463c93b1255219e49d88668023231c008489f918e227a428c8c710a122ae46388aa908324bc4204853925e214a48ac92f1229258e4b289629207259448148ad92f222b248ec979123925be4c58988924b262c49248f7931623da45dc98b117522564c58894928b26544a24843932a210a491c995124524664ca891891fb265447e48b9932a22e2458c9951161257e4af896e918b257c462494392e6250a0e8c97303a1242e4b9890a91df25cc477489b92e6226a355c9830d5524264c189088f3326043cc487d930221f2418c9811061243e4c0890e8feb266c3fa497f933e1fd24aec9970fe925264ce87f4928f26643fa494593261fd23ccc97f0f31250e4c287988d57257435545d1928a17424a0c9430ba124fe4a085d090fb24fc2e8487b9292174243cc9470ba108be43d822e90eb21f4117486990f208ba421c875045d074643481d08023210c00848419082004241ec83d002120e641c8010906b20d4008483190620042436c24f0b4216ec499898b10da07240fc89890f221f0c498899511720d0c1de53dd808e4f5a1dcc3fb07710ef61fd83bc877f0fec1df45438b46150a285c5a50a1514362d2850c894b169c25244a98b4e12a226ec40d09b94f6e2d085b88b6b16842da45b78b4216da9dbc40f276d4ece2d593b2a237096c88d41758b5605d2938c40f24e14dc62079370a6db10549b6532b84b24caa99ac66326694c562099314a63f1c0c98f52ff88264bfa977c3fb25dd4c262099308a5cb102497252d380864b4a94ec591253912de2d784b6a7b3104c93845598b5615629ebc40f083511a6209846888c7104c231446188261182258c5af096112d62d784b489d3105427444f1882a13c2275c41509d5146e2d6851aa52703dc9494439882210e2232c41308c9119e209846689df105427745618b5615822aec5ab0ab9156e2d5855a8abf16ac2af45c38b52170a9d7c411275d4eae1d193aa8c4b105431253d5808e4ab29e9c6b30dc14f460d293cf926a21964bc8864a79b00d420c53cb82b24f269988418a78f22d448fc93b123d22ce4bc88b2a78b1acc36d53c3856e0f0a9e0c26302354efe0eb820ea77b1c8420c93bb91b625c288fc1212709424e849911ea77321744b853b78c02106a9dac6870d1a179a9d9c1e102e94ec640582f104894ebe037862708714eb607d80f7004d10662038418a7571d349d4c18306f9446e2d088210b714256410857d028e4e3498793a689db10542765093a1264254282911aa12713f427c9092a74f09341e881c903f14e9627e9220a447141427e9222a74720642d2939d09a2248c49289951316)) (q (ReplayFast.packedGroup 6 0x54be12a81a6aa5b1d043b3552b82f205ec638552982f2547aa93c1d3041d04de99f8985241e123c9244133826e04cc12255258d0219f46635523842a4d440ea82c6aa4315fc2c085791889547e40c945d84aa5172a8ec01300360392a8dc25307ca20541c8840296d3546c5b484b91691546e26384bd1b6154660eb8244aa2f163c2e1551583ae0f22a89c7f70f4a1ea494d85e691831e3c41081cf0a8a24b449188d11182261c46992ef067a1f0aa83d5071be5544635e80ff0969543e9dd871ca9ab05f4a6a550d86ae5262a85c8bb119554263cb9414aa0f12e46da550583ae4d7aa81c3851645540637c8738a9ff164c1309350a9fb072c2b89174a9f7075ca5454f9856e0f22a7bc0fb052a0be2a7ac91309b9037601b80dc80c316840bd80610b7953ce0288288a9b31af4a6c54f18f1e1f12628c57f0b163142968c7ff25a20df2a77c18706f153b625394eb920624daa74c57b04aa5382a73d05b29cb04147f654e3825a0cb2a70d3db26061f0aa6fc8b712fd50264099408a9bb4eb417c54db882a104c2ad54d981fe0be2a6bc1d7042553563a28370a9a74af49a78ce6a66f4cdc0d354d18e36053c87e54cf90ea241aa66c7f70ff6157ca65c23b11d553263fc87fb1a19530ea1081faa84b21c445f542383921e44a1181faa66f219443452f580a2184c97a5307a8421f0a436c58310d9150e0e585429a2b08ec2af4d11929a24fa680c28b05ea0bcc4028d008d871b0c9834d0d85160be4680c23f06fd33c615b8ce781fe4cda448c8411121319631b894d11ad305e0398b17850618ac155408d9a1a344404694c894870b94971408d94862c5c673808d2986097c60b83eb1a2a3434688808d19ce0f9ca5c8c6484c72094151408d94862c5c0468c1704be530a046cd0d1a2202341318d15104a12e46788b9f8d6250fa131ca43162e34346888ce7104202342c194c3046a098c5cf84b919e2446c35884b5126a24cc20e842f123a25bc680817b0a1a194c3f594250db9530e5218b17011a12e4678947d81ea506e04d811a9a1b0234a61941b1a19290ea3e8d111486532668694c58d6652eaa38c26128e1530e262808ca983112437054bf80864edaa4bc7a9057e0f22a4ac03900be009aa2fd30327b550ee11d811a99af051c8094a43898e023666b808d04be339ca6280d918ca0bfc68880f312ae0a6c08d4a3f83b2163c10a408d99ae305c0468ce7147e31941f382ff1a2203cc359882512ae1b84151828b0542098ca4a4a3f811a28fca5c8d109483078c1e34a3f99ae28fca148d0c947f335c673881f147e305ca5f85810b764c3ca1d4a3f99ae02346738c17297e045ca5c8d11103e4cbc1338d0d0b0216ec673945f07a203cca4b94ac844b17542f08738811b305c66b8a41147e34545218c6501960fcc341905123e21a6c07986b305ee02cc33580e50d3a00a404685e901ce08946864a43982e3454a608c171a2a335c5218d1129863434133882d0546335aa63c67725c55316a0f8cd6a987305c68a858b23da16c42ce5447857a0c92521cce7102a52fc2c58cd7148619f48f880f328be51ec686826701ce4cbc04b82e5288e0bcc14f9190a8bf339ca5f8933127a4c34468943b28be100aa60c3eb19cd52fe1268ce6a97b00eca4ec6030501517e521945ea92b2e548c852d3a1e2497428284fd243a494496994878a3a13a20fbc14703ed518e49289329a0f181c39c4cd7962e339c66b82fd18c9335e6738b17292a290ca4383031a221acca5c8d15293a518c66b83d31a0e52f2a31c6b303ae51e415b83c90dc24a6c3d287a90c7e179a683cce72972345440a8d070b7624f446891ed12f20814a31867705ca52fc3c487910792335aa31c20b041a290ca31549d86063444a5c8d15102a1acca4a8a43293a335c1e9879120a204147f394b70cee52f4a5fcd07281152de15486dca90f0b246738b17292a305c1818d110d6652e468a94b70186521ca5ecd0d297720b4a1f5487a8f6160ca4354b7a97252dc68a54b9904a1a4497154b787d6031c82854b580e6112aa59c801285552c648c89310b790c961928026a95f020c0e992b9041d52b614d82f2a957074c0ea8082a9530adc9a9543b81e6290c061948b19ae50b415b880105e60f2414681db28754c4e06a9312a94f0ab4a39c1c928e552960e981d5004d517e079945ea8e70f7ca3954a382f2069aa50c1d726a506a62de93cf0351527e3fc87ff0fb95276a3b823503ae4f0ca3b820f025a01149d64d078afe159c68a8d07104a1a44982549b8e9e202aa4cc045050151de0eb9476a92f0adc66b549584ae339aa49c7a9079152463cf858d0fb9523e15b942b291b08ec9a9548b83920f440fd5435849651ec1ef9434a913215449b85b6a90f3194499930d04960faca1a81fb19ae070c0e582b71a0e1eac1e454858c8e1b6aa41c843290324c42db547f85ca038aa3ec30319cd51ee2c188130b7551e615b87f70ff60f2411d942aa8ef0adca15947590020f22a39c791077d51c641685c285471acc07986e10546046aa37c25b104216f295bc5ad256d51b63e2946b92de232aa34c6772839519e0b1815d004d0a8e1518956a8c70e0c35986530db61fe49499463172a5196145837f047e255aa31c09d038209cc94f5407904e501aa30c9390b69517ea199446a8bb16f49e781a6a60f) (q (ReplayFast.packedGroup 6 0x2f1c2688bc2ad3b59a47bf4be7897e2f9ab4dc5ab0b5e118c23080150baa4f5ab4cd66308ea3d6ab4bc4c517955a563f385baad2703b40778830ad23181c999568f827a084ab46d3151eb55a2e2d685ab2cc95a260238170ad0f564410a5685825a05c2b41c1572d034ee4391567f8df21ceab3ec3391e1559ee19b834506723a2c99d8ed8acf308dc11e8212aceb0114aee56738b5216b42d78bc517ba12fc5ef566d90121ff43705667a7aa3caab31c5ab0b5e4c54b2f8e5d091e3e5ab2dc4611eb5516e28284fb1f3659bc7bf4e37a8d61f0a719c5e10d39001e72e85ef1c7a599c0038e31006a59c420c88d7129a596c3ad80352ce2106446e885110be4dac0c98e331cca0d2c9c2809d001601f47014e338bfe1cdc39c87d50dee1be472c8e551c6e07cc091833f02b1001eb338e5d0bde16a42d6945b2cc600bc70181b9053614c4719875b000d598eb348e550bde59b4b31885111ba254c20c965b09e61d6cac38e58acdb16a411b823d0b5605bc10a87d50b29516eb348e551cba17bc2d485ad1cca516c27c841911ba235c428894d2cc6596c3ad8530acd316b42d59668a67704b499d545bacce09043fe8807005e380c0dc82a5053638e43c3945aaccf397471e85ef0ffa201cb36802f006a380c7189667037259d2b36c3371cba17bcb368e392ce6106446b894d2cb61d6c3b08e6506c60d647188e3702424e14b3bc19326d559ce3fe88072ce238c4b399675a6d60d8c3c35673ace238c42d685ab06c6057c73284eb09f23952b38c50509f6399472a966f8dee1892b36ce3d0bde599ab35c20f0b2d59a609784eaaccf0cdc1ae835f06a238c47328e37006a1414b14c6eb0242106446a88dd11b2228442f9628accb105498f56638b5a16bc0c981b91c06572403e8e4700a24ebc71956618c065262b2fc5ab0b5e59763348460acb717bc2d685af2b02391c9d792a51c65596640987c6acaf1eac0f183c8acab1bbc3c88316aca716842bd87110b7259469c78766a5bf209496f564f873e0dfaa00c2312801593602e8286ac971e7c2ac56498cd61a62b23c7530bcd59163348464ac8719cc2335641832614c20dec79f101506ce0de81b3048958fe2ca81d90b3958f62ca859d2c7707642b05639a9be0dcab1bc61300a20a1ab1ac61100a610aaa79c34b25aa07bc4b8885d259d21ee30994f2908b211443d56338e621f62a99c7572a6558c615e81df078554061ad9500ac5f0a1c184889b110558b601080e4ac57151c9b6562992be589e18b892b2c4b0f7c391562390365886201961f9abe1d9ab0ec94512ea1daab0dc02101c158663ea96178bfe1cea006c00d062d5856334869cac270f4c62d56118efe1ce2b07c77f0e6d357e468897c9abb35746af856b1851256e4af895aac1b0c5c455887aac172284461560987d63222b03c5d52c0b17843995603a63a01f2b00c84511b957fe9548286abfb1e1c3b08c26abf7067c9c255f980360382afbc0170042037a96ac4fd0dd24b52afac3ff060957ce30880530c6a01ec261842aabe31844af655ef80f64d5c31a55ed8da218d2001c3af000557ae3088634abd31bdc9ae55e787162bbaaf2c10101bd578e98e8418abc300bc20c931d00f521e64738878a5fb198c97e9334abbf0e3c1cb8c6aabbb181c1b18280abb7176c34e55d98bb61a52aebc94d269157562ff87330bc21a52ae9c17b2a5a574696281a4ab9f19a498455cd8bfe1f5439955cb8a8e13a288fc505223d5726029807cab8f1d84046558d875e563239ac5e10e69571637b9360ab87004c00e8170ab832534ac055bf80a6067c03e55bb806a1064add88d6ab7b16542a3851aab772534adcc6cd0c6956de32e887cab6b005c9eb55b397d2159c5f655b191c220d2ad7cac1071a2b12ad6c66925fd56ae00d80de8bf717ec9ee44278c22109aad4c54725fd569e2a38594ab4b181493855a3916a568643381a4ab3f1bdc399559d8cd21a52acdc5fb24e156664ac86848007000c00282b5254e0c5aacbcd95071e347aacacc97071631e2ac9c0971739564630182e7266533661e88cd8ab1f1df4155558d87fe33429a0c3af0cba4d02ac5c77f075556262fc8738a4df083493755878faa1cda9e3d3c72aa555e63009578ab0b303c60683d31831560e3088053085956063089348aaff1bc409384daaafb04bc0b8557b8c0a55e601e93d6aaef1bac39055758e8a05f4aa993c70a1955ce37b936ca623140427d9311223555c61f28978aadf0fec3c88944aadb22c4464556b89ca146aab4c4d1089e15b492155679052194436d55658e860c441c4836eaac71e443e2473d804e4eb439e5561818e092c0fd555f905a4f92aaec2f705f20aec14785e6a81b1174a06555b8ff2201436d54ed84b203aca7685bcaab318ac225555783c61eac2ae54e190265382aaac567089e12e491d52738ff649cc17c55538e8a05f41b955518b0607eaaa7c17b0e82142aaa6c8b31179552e2c59422aa932fcc5d8942387be508aaa3c935126e25dc4b1876b0fe21b4a45bc5bd2a7e22dc49e5545a542009c18d837ca5e302cc9785543816603929f8d3f127b554a61c79528aa8331dca9fc38f02f254f63a18372aa771c449c855398e8254b44bd8939123e16f410e850aaa6f4d3c2b080bb03ba0b1c2f18026aa6b19fc3e35533831e146aa98c78f2811) (ReplayFast.packedGroup 6 0x11dc7a74f41824e0c5a79cc3d72c493cae34885949de73bf438380570ffa201cb30835d0f0e3b941ff8761192d13563c984d510121ff47798f2b0db53bce26a87931c323bcc795cf2b2d523d8a795c4772d6a5aa479a4ef3acd2015c7c18f111de61b447b94ef38186090c2d682370b564e2c1ff8ef7054a38a40898ef29c331e4c02b88090ffa19dc36d847d1c313c2e2688cba9c3359a406182430b5a08dc2d58f530d9a3c0c9c583ff1dd20a940898e191de704145b14ed98c124f5a5b1cb5316c613445ae4ec39e8e4ebc7594e8b8cd60b1a3c9d6b109ab1e4c26a4e678b5a16bc30986111cce4ebc73b47938f2611ec7454eb183764daa745c4871e9d39762d685af0c26184475193af1e713896a6784a6915f56844574dff86ae0d747624dc986ba52626d1c5ad0b5e184c3088c3d9d3e4ebc78b4a938b5a16bc75a93af1e952a3e09683328f273d5c54796b50f252a3e23e8f8e92ff09b41378ec11dae241e30182e32a1921de2d685af0c26184475693af1e811e4e23b8f268b6719ac34b44d59cf611ec74344558df204b41ad833288a70b8cb3a442580760a02050c5ab0b5e4c5202dd5a50b5208dc11e85ab27aa59aa02bc0571e563e6c02d93d51d15016e02b8f2b1f3637240c985a90b5a55ec2988e250efe067c77940579f3659bc7bf80570b5216b46e481930a621dfc77984f31f16516c7458803047a59d4022836302e205bc096820d1db20f1c72e8f0b0672123c7cb82e32b1a3b0a02bc8090486016c02b802f1c4a0a6c17c405b9f3617a42f98f9700b60d7c05086f92c21028602d8241100e028414c838081433b647cd805b06be564472e8803048608dc11e83c7054a38940898105161a2c741888b2880b73e6c6e48241100e3bcc02d8ed906fa59f405083631d163c2c0cf8e2507fe346c1b4829b1d6102867798dc919960e2c66e405b9f3637240c98237047a1be41ac96192b223e2c72e8f0b042a07d4b3d8c1080af3e6cb378f7f1b92064c02b811d0246049c7458ed906b65af202bc41911aa13545498f431f3616b4487966f1efe10342d585af00ae36745478dbb09ba5a4c21086ed1062028402d8f9b2cde3dfc2d585ad1b7614246e4817b0b5e367412a8dff0b3e21d4483842500c21f9c22984a6884b127c2d9897e814337242d585ad1b7605ec12a8dff0b3e016c43a893d223635ca02dc5ab0b5e0284055968d1cb9015e20c88d509aa2a4c7a18f9b2cde3dfc02b805b0a76598c7ad405b9b9213542d485ad032614c402d849d1edd016e6e48255121e20cc7cd966f1efe10346ff859f1eb65a9c761826d2d26109426d85cb0dca1bc42168ed908aa1bb402d887688ab3e6c2d685630ad215ac6e18c3d0e5a5284199812d2cf1109620684d308a9015e20c88d509aa2a4c7a18f9b2cde3dfc20685ab0b5e29f47b780571062027c23584631eb5015e7cd966f1efe16bc2d68d9b0a12134c6e4817b14fa09542068dff0b3e015c212887d0cae56d443a822f127a24b43c985350cb63e2c9ed8f9710261f546d147938f2637fc2cf8f5b0a8a5a9c2d98ec30cbe2522adac5ab0b5e14ecb2d53b980ba185c2154a939f3616a42d68dc9032614c43bf8ef30482201c2d793af08823ac41bf8e251ede067c02895e11d16130494596b31a4913567cd85a90b5a37240c985310efe3bccb378f7f081a090440385ab0b5e37146de8d9f1526135426984551e864ebc220837f1c4a34b41c3819f19ea0d8c74544558b5616bc210841f106221f404f84550cae11a47ad4f9b8b5216b42d58f9b2d423cacb3185f52d323d6c7cb847308ee3e2c72e95b50b2e16540f3820d0f5a3a2c01a96ab2d8a3dfc20a931f0c4a3b6437293b8ad8b1ba4b4092cead433dbcb628e5d08e21224b5056c58b5616bc98a8f5b08da3e2c02193b72d715b0e2758625003a177499356c183265adab5fc12d2d7b01140b856a1ad423d6ab5dc91d10d15ade3ad936aad3f05ec12a88132ccf4f449ed4dc9ad3e3d6cb338dc908ea3caab4ec065264d56d628284f92d3a3a2a6e4d6670cee200c3fe85a90b565adcada8dc8ad73200c3fe85a90b5656d63ec85949b9356d47bf96b71f36599c33b969f1eb6200c3fe85ab1f161f5c27a85350f6e3722a7ac12329e956d62d585ad09d618942eb95b4ad6f5a7c7ad966708fa569472e56ad907e2362aedc5d32bb55aae19b9590accf5aac72e8f970b5a16acb338f7f082a4c7cb3484eb0c4a59bc76c8e8b002e047437285d71f360d0c9dc8f8b0a064f5c79585f527094ee61a185a90b5652fcb5685950b2e3cac3d681e70bea1c8c9dc892aaccf5aac72e8f970b5216acb338f9b0dd25adc7c594bf0b2a165c79587ad03ce083478585f509f23a2c1a580352d02056ab5bd6671f365a7c7ad853509ea5adab33cf972d523e2cb4f8f5b0a6a5adc27b84f32cce3a2ab5bd69f1eb6090c2d482370b5616bc6e28d9d1ede12742608f4327fa2d3ab59c3691db15aa63ea96a8ad573e5cb558f8b2d665ac2b5ac60127b95aceb4f8f5b008a4edc23b8f2aad63030cb57c5a9046e08f42d5966aad5b16b42d5850509fa3cac7bf93b7002e13aab55d69f08f63d6ab4fc5ab0b5e5a7c98a8e5cad5316a42d58594ad4f16ac2d796a5817e19cc23456a38df20ccab4fd69f2d43597c7cb569f891e5a6c7954be797ce2f925e3c5ab0b5e)))) (q (q (ReplayFast.packedGroup 6 0x67c30886131bf62a4c4b98da3005e2ebc2e285cd0b9e16a42d585af2cde4dac675875b09f6048c20c8bd317862f4446a88dd11ae5a4c42f8851129a054c03e863b039615ac027881d132d25ce308861312e637dc6fd8a930c0a4dc26fdc1970c560d24003497397b210ec0cb83370c22184c4b98a930efe181439c86f91d9a0cfc77f4973832e18441a58efe832f25cc6d186110c26065c21d82991d4125ce308861317b225cc28284fb152659bc67549738c22184c0cb85c50c160a647509327088225cc0258e17021657825d7c5ad0b5e37f49d78dfa833b3b349d78e96832f184c3088df70b8a2ebcb4581971c2e06745ec813d033e4dcc6758e311b46391c1ac8b989c8f10ec7234e31824613ecafd4ceb8b5a16bc75593af1e7d2f663158006833b18ac00387fd100e18ac3c381970b5216b409e93730a61065e5d7968b0c2618446fb85c50b96110479f8e311cce2f64734819715261d8422393bd1b45065e5d786111c62399c3098df7088e368cb45861108823cfc7348bd9024637f430785c50b9617342e7859f08324e1446a88dd033a065c487885f09ba136c0ac850d0396248443a969306b216bc6754e698c22184c27d84fd1b4655ec5494bd9806a111c6d14baf8c2618446fb8e311cce39ac750829b0c2618446fb8e311cce385c0cf8e691cd6200c3fe823d100e18ac9b587871c8e2e643968271078e3bfc5ec8b8907ba2eba723c6112cde3cfc3098e171012090c3fe82370c5613ec6d180492b4a4edc79e8e47022a3b0c36c8f529cd7184c2e2860b0b5a16ac2d793af264e110474b8e0908760074090819f1b464e1427d84eb1d5539a604e93729c7b4c9c025807c9c2f16b42d78e17275e3822718c62b1abb04f46ae4dff8f0e14c26fbc5ad0b5e3b9c9d78e989be34aa44234db98bc2175c34e496b9012090c17c48778efe3ac2003cd5d00ae21dc003896b1b723a3cad28e750b5616bc98a84751cf536e6ad28e750bde59bc741840d0c0e399cac882e70faa0d6434d869d1cd61afc32b826f0de23446688863492d73574003896b1b723a3cac883a5074e4daa6dcc6772d7221da4b5c0571aba001c43b87fd100e1e1c7498e6f0ec216ac2d793151cf625ac7478e9310061ff42d585af1ce21f643dc8db9089e37c24b5ce931cde1d842d485ab2b220cdc1b2968b1d061ba42ca85ed1cce1eb438f94bf12d6575c73a4defa75e0aaa6aec877000e08342d485ab0b2d001e26a8e311a9a001a640c1b926d5001e71c80071cc2015c40487fd0db61b34b348e550b5a16ac9c583ff1c79001e00396b51c8525fe13685eb2b6d21de40187fd10ee1f744bf8877190235741b187372cea0d8c2978809048608dc11e816f05ee0b8410a4d5d9aba3e7c7c987bd1e2535766ae87b70f763c426aecf8f0f723c22640c97f10ee135402b880910061ff411e86db1aba37bc6408e591f1e0b843668f091d820f246cb8d6107fe0f341d78dff1a2537be40482430b5637bc3668e6105c20bda640cdf70d9a39840509669190137de2d48df69ccb06949f184029abb20243fe86db008a015c40395dd1a9a1e1c6ae86cd1f3e3bdc3b08cc705fe36626aecd5d0b5216ac6f78df78ace37d26aecf8f1f263bc436687611bf13536404824305320be2640cf5f0a6a3e0a4bfce8710ee3a3c26a8e310b5616bc98a84791cf521de26a8803046e08f42d58d4d10ee38c474380412b5a0b9c73d897f206239ac1e382131ce20394b3780b31d0639a429a83af059632024bfc4d51a9a21dc7498e3105ce56440208e87100608dc11e82131ce203940598e6907923dfc6ae8e6a90ef180c02b88030ffa37dc2058e651cb221dc4bf959105ce0d8c1ab835d0fb63e4c76b8ef10d361a742f686eb0ec21afc32b8d110c6539966fb84731cca114c9ea8eba9ccb3994ac88e509ccb200c3fe87db1bee11cc02b88070b560d743c38ecb1c7a399471c96690f761d8472a85351be13b2e30182e70d3a19aca5f8eba9bef597c02b88030ffa16a440385ab1c963d5c781959106c60d743ed8f630f0e3ba43dd87611bee159c6f84d4d89aa3b2c718959105ce3d2c6a68f6f1eff3a4c02b88030ffa08dc11e880706a2084c73883c92bfa39ba7b7ce931cd23a1c401823d1cd60f2c7388d5d90061ff42d48237047a16ac3dd83af04261f6c6ae4d4d8b56135471895ad1cf63d2c73482e700823a1c3018803046e08f48188e6b0796084c73883af2cda1a642ed85e11a9a039273bc1270de258326a6c5ad0b5616bc00d8021264e13c473b8e83093a14d46a64f4b85ce56440208603100608f433580b3058e0f1c1ac866b10061ff411b823d04261f6c3c082a30d2d3b2e301880910061ff47a5866b05c6114c3ed86e10d2d3aee11e88030792015c3fe88071d763c9c7218efd2b220d8c1ab835d1e6a1e1c3ed8ecb1dca1eec1d787611ac53d4e36581070f2513567a984d49eb70d5c1994f53ad4e3d2e404824305ed3d0e38c8dd29de700840b94ec38b5a16bc30986111d853866096816a96c718249b847938b5a16ac5b144d59c3213547af84711ee5135626a87070f2659a477982c9100608f440386032a1a0f1c3828f4305ae0b3475b4f439012090c95f828f05f13bce3c996b500ae13542f696691e863c6c7918da308161ba477982e31d763d1e1368663128222344b24f438906) (q (ReplayFast.packedGroup 6 0x14bc39c4011acde004412185a9046e16bc3158007027a13c4216957b05324dccb3684d50a76388470e811b0da21e4c6d084c11b9514ee3158007033e3bbc7768243046e046c368810b0f251356121823717aa046c269cbb706062b22216c62b000e13c4216966f002202a479181230536385401682991dca067cadf884d10b6055c1a28efc885b135421684d30bde0044315800709e200d4091853b0832237442f829b1c22380c1a287208a7700bc05485ef09e2578cadf44d589a602a42f780110c561354003829b09e200d4701841911ba235c428894d0a751356008862b09aa13c42e6860b05363832390c1ef02b1182e02785ef0c561354018841911ae253431b875b027a01cc9b9936a8b9b0a64008453b809e18dc3ad96772b9110b626980a90bde59bc3838011009e18ac72a84d5006213c420c88d511ba235c4198851129a14ec31b8635102e0a6c71080532b9210b4aa7952d0a7b24644ba453b8c56135401880a90bde13c420c88dd10a2004401895bf0a79134e05484d317b200d4278966f002214ec29ec29b1c4114ee2f7841911ae253446e885111aa20ccaf98f6689a7134c05485ef002218ac00384f1006a048c20c88dd10be214429e833702ae064c3158007006a17bc278841911ae2534027853a8a7b0a6414d95911c5256fc77b44d38bde013c315800709e256ea008c62b000e13c42e680111d3e17bc3908eb509a61b943ae9385066e14f43ad8d068a7b004474f85ef09e202a4315853d0832570446b44d389e2004474f862b0a7a17bc20c88d5121e17343058eab09ba237442f85a90b561d740a981e70aea134c2cc8eac8ebb13c405480111d3e18ac29e85ef0832235c4a6819326d61d6cac044d389e2004474f862b0a7a17bc20c88d5121e17343058eab09ba1c8475a85751d5a134c3ea8ea308ea3aca390c4f100223a7c315853d0bde106446c895f0c163aac2e686e90eba4e14b6087208ebb0d2c74d44d38152102402796a72cbe3a544bf8eb28023182c75585cd09e204f405485ab0b5e1d74abd8e091d4e00b4b4d8ea3093a00446ce85eb0a6a3acc75694bf2d5d00460298409009e16b42d585af093a29f46cd8d9d2c6a134c47488e10022116449f475d8c163aac27880a90812013c2d78eb50bda1ba4753969b1d46127453e84471c121d74b1a865710f11d7601680a900a6182c75586e90bda17342788409009e16ac2d78a7d2c6a367447488e1002224fc04f845908d23a8a305c4f1027a02a412085ad100e16ac2d7862b082a133c98f83810c163a7c2238ea72cde189427581970bc200841c184691d4612746cd8d250e8a05f49e3850a8c1716b42d58415263e3a5c2e684f10b5218ac2f7853d2cde189475a86e506864ef49c2875b2c8117362d685ab0246048475596651d2d14f601a800689e313c4315853d0b9a182c28282991d69182e14c8e9e8b9b04f430585cd1d3d182e09e85051d6a173614d81968a7b173427880a92cde3c8c75585ef006a0a6414d8eef027a38849b9853c8b9b13c405484fb09ee13f474f8f351e4e0a6c14c85cd0bd65aa479845cf8c0e0d7cb0845cd9c2a00b409e93731dca14f69b5819f0eb64d6a278d3710bae189430284f10c025ae229dd6b70c6d13c62788f9309fa3dea278c50309ee3e1a26dc02d2b7d065e3fe85a90b5a201c9b98dfe815302a42f784db009217a49eb4141804211a2054c62b015205040cb80071d4204f470b87fd0b5216b440385ab1e7a59b414c8df726e6067c29896730f0e59bc67584d117ce2f1a0cbcb6309b6101c0548e171306235c4a6804f0b5216b40cb853b0a61065e05481411d4218ac003813d05324dca0a0c62b000e04f40548e17032e33ac20681411526181c27885cd0026012499384db0bba260c46b894d0a7a4dac39c835f26e51736315800702822a4c30384f1032e33ac20680a91c2e00b409e93d709b6260c46e88d710a2253429e936b03264dcc1af87390bba38f229ec04f0a771d6c9a444f1832e33ac27d84f08283065c675862b000e13f40cb814119d5065e2d685ab2d85050620881410c56001c0cb80a91c2e00b45d7859f081a14ec3ad875d26d6064c21d84db1786260a29dc0a91c2e013c31b895111b6260c278c43b09b716b42d78c3c833b04b40b94197824604840cb8ceb0e060672054c4410151065e2d685ab023a048c2788cea828316b42d586e90dd633ac98f819c809f182c3098611009e385cb4e86130c22013c70b80a985363a82027c62b000e18443098877152625cc6d1802f032e2ebc30785c50b96167c28283430832235446e890f10be21440ce968b19d602a4091804e8153184c30888771526065c1a1819d2d1633ac4b98da3005e1714282841911aa243c2e5814109ba066c308861312e6368c43b8a93032e0d2c282814101522ebc0ca859f0c1e172c01785c5083223544878343033a5a2c67584db0a1a248443a891d11ae2534306853b0a7a39744a3965f0ebe3b0c364863a833b16b42d7819c815300bc2e2841911aa17342e7804d1062029c0548e5d2d4e3ada43bc6110c26265c43b8e670efe25cc6d1802f175e183c2e285cb0b5216b42cf966f0a6233ac0c984fb024610645e1c8d511ba243c42f8851009f136c26e81530396020403e824b009e0134b5d850c932f18ac00386110c2637dc039813d26e6) (ReplayFast.packedGroup 6 0x18242fe8ef105b23c8e8ea848123dd3bc640087fb0fb209e41528f231de244ec3dc8c6719320c0c1f18b031e96302a89dc6cf0bfa496a79fd38f0b793c8e2fe91ff1e7e17f41bbc6cf23dd0c9613d83250c0e0ddc3fd88010fb2176440485fd24d647141a383ff04f2316c7918ce905ae0b2c18083dd07e642348a98b0919a2303c05982ed04be0bbc0eb8e17048a0f1c098808286ef09ec1bb83249ef7205c3a189618da61dac4bb89609daf03cc179437790021fec3ec85fd054a09e4935837705963c8c8a982ff06020bbc76b8ce916820fb47618c369daf0fcc1f78c0f1d862c221bbc5fd054a09e414c85d71002202477888451dae0c0c7bd82ef2276319c58183e306960d0460590ff230e075c12f929706ee091289dc3e507d62bb47618bf49daf326462d834b06821c4c87f9187192e0e8494b483b926e1c364b186d2864b17f48fe427b8c0e20ec3868ed710021fec3ec862b100a1fec3c382cf05b20b6c366827b04f249cc19282fd22764a7670b929d07260e445b6809717dd4a760468b15072e564a89dc2ed22761d843418df8864b17642ea8d9519ca45941ca838920b644ec5de8d1f016624849d4818b064949ce13c862b100a1fec3c382cf05b21b348cd912d05da385c8b282fd0d06026c5b751659b2e36543898ce49daf181c76b4f9387ca331276bc6cd0ff632543158801100a1f643c38cc519863bc43668c89991209e46314c898e260e4c8cd483b8c0e20ec386862b100a1fec3c388010fb2322416582791e460bfc1808ed705da385c7c983ef01362d027c9c09b16113b5e8989155068e571a644c62b100a1fec3c385d90bae200490091990ec209ec13c808d067a0d248b290cf025a2a3c198818b26d120ee38687fb0c562014303878704f220ec77886d1237249741ff834718b521167c9884507ca0f34644484598fa0f6464c483ba40246643b08c97011a0e441c28b9118f20a2ca07470d90761c344008609054a09ec76b88449f3f413c23a904c9daf0b6416d8f9f1dae12048264f9f9f2e02cc07080e51e9703cc761c25f0235211616782d905b6175442284811d852116899892120991c3636686090c0e0a6415282791de2318c36688010ff61f6466285e90cf21b3450f8a210e1a12047a58fe50c260144085962e8e1b3f9c88891f300a2184c3868845050d20ee303883a9f1700dc04d80e090773e2c40087fb0fb20e0c14c82a510763e7a7c3c47720b120ee13c8609100220ec79186d1060248748008f83224520ee13d860923ae20ec7f591f109063e1c82c4f9f8baa3b0c13c82a50c120e0c3688f2323ae20ec7f5810b1f053b0e76189211dad3e6e05980e09dcf1d0c4588ee69e7f331479f8caa9f1720043fd86090c0e0a64152827b04f21f647c58ef10da2448c7cf8f9aa22b1c6c38c8cc6a1f70c0c62d5031a466493423b908e9f3f17a492e9001243a01447c39081022e04145818aed0e3657827c3cf871f2d3e6e40087fb0fb2175c7c9925d06820d2c8be8a8f21e13e5e1e4951503be03927c9cc672c2631627c5c8010ff6181c3ec82a50c120e0c2f491d7107648047f5805123e21b440858cc51e7e57827c3c0b301c204047c1c02f1eff0144b1b8df19be201ea7bdc3c904760bca7b7c25f041d3d4e01a85050dd64b5a7a5d1150e3632aa79fc71b0e22318c1d38cc29e7b228418b4f358dd6048418b4f239e460fbc1f48ce49e47344c1f08d969de320043fd860704f21f647788cc49e232354784d2a92c6d3c0e1a883c69dff097c0894efd824213c2778cc6307ca3252773c9750ecd3b5e76b82d905ae420276bd05105b647c2766c80105da0f12765c1d302753b0e76182d905964542761d1f1059e44d273bc40d1ced3b0627e96c49d77102c97e4eb7a68a55720d4c255035123061f288c09d6b2004a89406184aa0182759c5e5262d1d762b2875c9d630d2c96a4ead901e594a755c5f129e53a9e2f595b89d4715a4a984ea1898253b274fc8112a693a6e12795509d33204ca744dfb8b125342436c3d910d9186630c8dfa987b093c61e47218ad61c8274bc5ef27993a5616993409d1f03ec9394e87839e513272ec57127bd16e62d085b89133206444c4df785aa39720c5c18b1bed3a0e0c1964e9cf71d3cab54e7584c2545a51fc261147d39c6127947a9cdf1ea49cb4983880e260a4b2c26d12c9234e41088d29cd703d49734e698b564a72733c2310476046272ec0a30cba0aca72ac54708cd391e95c81729c7b00e40dc81709c63186430d880a9c531be41aa87389c3b1d0c1b84e178bfa0aaa706c2b72cad38262c794709c0702cc05782f69bff16eca7584a89bfb07642ae4dfb8cca17dc2f3406980d209126fbc29106fd368e27f850521f50a1e30982869b3b16bc07a82449a4b094c0d24ceb8822189c9854c3d8ad64f6a4edc9db0bcd2f9e12d825317d92f465e8848b17b311d48f24bd1a3a611e48e64bc78b4216946f04bc397862f1c66e8145176d2f1e0a78147172d2f0e5ba8c0f029a30b25d7c4d10ae243d2549c673017e16442334a7d8d6a179a4cbc0eb09861a9c25449738df21cca490c0b3058d21de3fd88010fad1e4e2b3932a8ebf070c11d93f68e43072c390475d9312518c2db4721849e07ea305c24d2915173617f830315f914ee40c952c89e31bac18a44d590320954a58954e885b))) (q (ReplayFast.packedGroup 6 0x15fc2da5733926a24cc4bb896f0ece1fac9a64caf8afe15e46575731849e16dc49980cb261a1c82b97c2550af21414b84572d8ac208e428d572b84aa05e4b8454218f8650840fc57298e360232b93c3e9264d5c963c883baae470fa41cb8978a8bf517cab157218b0a1c6c3e353bd872e4ef2b8fc3e525e55c76b8e839707262e02b8ecb85072a316ab8dc3c719055c66b2885b4acfb203c388967cae1f032c1f981472e1d5c5e46684029d33095475687110fd63a629f6c82104a615fc9f6951aae2b051c0fe53c7874e4f1ab89c59128095c46ae88766ae1f1a0c2c581fd28421f1ab00c1452c015c3640c85bcae17261cab15489a9120432b84d3d10b6d09ee359827aae0f0c640da5705831e0e02b00c3f12c015966a2f9658ae071604063907cae0305f428556ffae025bfc60a5701828a051c67b56ff829a310295fd6ff257e2fd2b7fc145028e31727bfcf7f26d14e7e9cf85baa27744ec57f530fa61e4f6ab7ed07f0ec2420ab7dd2e52c995be60bc88172a5254bc368886712f64712a6fc3fd0e8a537caa956f7994232f4659882102f612e4a2e56f5902615ec9ed56f395a20bf45de56f189a2142ab77c397071634eab76c52919855bae2c183eb25e55ba62279238adcf12fcb72c2552d313deea03869a8ddf0e348e241258e8605e41fe88170b4e28445078f7b034e18b443088b111fa210c4a28e1d094e0edc09286610dde5832b71c31926bd5b860bc8e1cadbf04fcb6ec07b109220d2b6dc55f0ab207749ae56d98ac61f6a13dc60304f55b5e40087fb07ce1f6c2c98ae6adab14749d756d396420bf468f56d187c24c9ab67c82127da234a694cd291a7212e460e56cd9b2a2ef46c796cb90325b2260ecc1d1a3d4f8e9f18d24983b2ea469c8c1d07ce4ef2b64c255116d5b1e40e85bcad8b05e40d256c3903a16d24b0c81712c15b06295935aad7b16342af56b998ae0f3463456b798ae0f8c5fb56b199262e1412a96b0ad670f8c99356b1970a324c6358c8b192e207425f88b6ad5f164c3ed56a987da30cab50d2492bd55a7695c8190ad371d0c1c7876aad33207441d85bcad1b554c2918cb2acfb16143e356638b7a24d449888b311fa12a4b318ca2a58f1d0c0bc92c6a58b4b140d3567b87220e2c62b5679897e54a2941d283209240f423a903e8f7b1ef43dc91c2acef078c0ed84eeace7213c03d566d834e4b143b3566b92964aa4b265665831e0dfab31d53f18d9596e645830315e9594e40087fb0fb94a8e951810cac9b185cb26564f861e0f1ab19cc6b06062bbaa61c24d07d625e2a30c1cb298653c24b3c69f2a31086e369946112cd07fe4918e8683fb07f410d81feac4b158c3ee561990124a84a8c824528b2074c14a8026ac2720043fd9632a743053c9d05611844607e274fc5831ce24c0c74f56018b0639c498781fe90db204c4365319a75e4c6417955fd99de2c542608d0aabf72c6c1c48b08abe70bfc1808b34abc75684aeec2ff06022cfaaebd2a9050d570640d9448ab7f56fcae08abf07122b02ae0c38f072a2c12adfcb23011a0e1c56955bbab760234666838f173956eeadd839507122ea2addcd3b070e2fbaadccbbd072a36528dbd28d23721b348db544984a65122adbc05d050d56d605a80e0ab432db417e8d94ab27134426a558d9b1e12e46b5556d81c24e5e07b939690ff184cb1b887f0c694fd640d825327e955ae457955d968e12e45b348af85fa35ac2608d8e869f0d3c0a688ae9a23184c68855518e2659442de4f438e263d0aaa0c7431d5954d616d901caa630bf46c78d6b1b2a096407584c1103212a4a7585bc82931c4c40780eb0b4e09443b3897b12ea219c482822f2ade25140d281a7094e047c055878f028a052403a81d183a220e2a8bcce505fa2c52a89c2550e8605e440c85bd126a53ce43288b312ee53ca7bfc02d1efd53ce70e81a506861d9aa76c6cd243953465e1816f21df534487754e9a1b6368c88054d18da21b3c87f50efa1e21b34877434f829a1c641a754cf901e1c4c3b354b18e8605e4976548b903251ee12a85bca76f4edc63c8385192d516eb008e96a89b55bc4ba52e5910e239c97253f78a5614a41d553f5aa7e55b420153df871a2e0a9e3c7fb100a1cbc32587869ef7325c7bd8c6aa77b094c94e53b787120e4c635539781660bca9b9c25f04ce30129b8c14526d34f442de535b970a0c0c55e535785060a2caa053418c2618d2993c25b25394c7e2948cbca62f023462d8397071a2e047418c56a1f743ec57652fd95ee0c0c64652f7847e044a979d11b25e6234a94ec82127ea234a924d35700f5465e64b916586062c02778c79725ed250e4a1894099133174657871319592c0e64c837786062c0a192c44f249109ee13d83251de2322416782d90ff6200440286070bfa1f643c391ff232e44dc176837722ca0bf413c929ca2cb09e48b2437785b20dda644c27b064a3bc464452d5831e456e145837e9d070a2c7414c898ff6200440286070bfa1f643c3915b192a33146618c8907fe1ee48e34c898c0e32228adc607100a1fec2fe87870bb2200496a867d193209e41ff830318ce21148e38b0307c60d2c1a08c0b217e456ca8a812d05da0b040418e16a5ab17f48cb867d1932331c13c839318cd3bc63038ef0a57f05345ff527381e6044a8e2c7430ed544ee2608ca09de3) (q (ReplayFast.packedGroup 6 0x9ec402881d0a4a2e145c8825b2d8e24d44988977094a0e0c1c692d5170512961fc86b70a4a2e442d086b310021fec3509327094a2e0c3a189450ece1c1c3d89747172512964028525051659941b6c3992eb62e041f18b7285df14949ad40ed81da0bbc422952b103a1af413d8af101e6129425f809b191631b408d838b04be0db2252c255103a5b1c49a88b310ca195404d8b17268a31a4252967b18d60e1c62d44a5aa5609544009369094a4c9c5fe883f0eda317c0a68ca498d31fec40283a70e4e1e1a5fecc57029a31ba252c4a518d52c5ea958a131432282c1c593271a4a554ca6a8283067e0aac1d38a0495e30bbca9586b70d7609ec3fd88052c6619545138af107060e1c3c3872721f52bc613d86bb0d6e289c12a86bd2cb612fcb638935116620749b484a506064c9c57c876d29aa1c9c19f90fa894b323c3b687270949289eba183031426179a422c52301d920fe37c8725108a49e495f44a598b6053464642ef84f6201414583a106f60dfc11f97570caa109415540ed84aa207435e82ef01de03b4a9584a50da212fc64e8c8b2cb6328c636807301e6471408d897b12fa097c49c886711a22ff488d81a503e6234a252c0ed05de54ac0778255103a168435b86bb0d7a09ec35096c726d224d449888b3094a325c65a8c792ea60fe418193270e8a53543729663144e251409083b31e7a211a252c0ed04aa5b1c49a897705de54ac40e80ef28ba1adc35d86bd04f61a8425281012cc63c2442383f9264e4aa441f96c92c6e471241fc255141631b4638883f0bcd129612a96c7126a25dc459891d1262207407793690b4258cc25283fd2d921d0ca8991c51c3a1354a9692c90a1a251431795b702421ba4442895f114e595439140ed8d421af41778507094a03cc077881d013603b425f811b18da097c0bc836d97fa4f4464d40efabbe5652076c2552d8e24d445986a10d7a0bbc28384a5013603cc076881d0d6e1aec13d8801100a03bc64b8a2918f25d4c993817926d204f4513808d06da3b5c639827706420b041b283c70d3e1bdc11893fd0a350db614186e706da321c18783d31d9a0d92513c14d195903be12a96c7126a25dc45989310d421af41778507094a026c079810101da207435b86bb04f63c249de8b17141631b451385e715e203bc76b4b17ad922c5c3774a2781e620044048a0b2d6e5ae412f95192a2a0b0408980d50d3d12968cb9633071e1292512d36900a224d4016897700f61dac504d5d7108d03b626286a10d7a0bbc2838383094a040412a881d2d8e24d44bb80ed1946282463640ed8d421af417785070706129413d809b05323b5c12a96c7126203cc0808193075620742d086b70d7620046348c97144e289463c975307f24a740bc936928ba00b46398321078e070c0eb884301da3022639cc2712423bfa634c6a10d7a0bbc2838383094a09ec04d82991dae0954b63893512ee22cc49880f30202064c1d5881d0d6e1aecb2785e71e1203bc504c1792df25b24503cf7f238903be12a929d07f223f408085a11002281c5048c7326d2547c0168c6906420f1c0e181d710862fdc076c0ef01da5b7a634cc6912420f44089825f17ed31ce3508805045605dc25484a7083a146c270844f18e53c260c9881d060a31acb5888972df23c248e2564f9002201420a84110046282c28d945902f208e4b278e1c9d9b1ca46634af184aa4a7414181930d661adc40087fb2e9e54fc3738c6907a631ec4d5c7292e8d1b9e1908ecc894b095440e85a1232e596cb1987432cf212fc1fe81792d8e5b249b48935126209acb7d8051005a25dc47e8945132e129403d91c50ece1b9c33089ab108e18bc316887c85df0a2c13d880515e23404b32837b25820bbcbab97492ebb026cbacd33302255d5e18e8319268a008ca2c5749a32e064cb8e975695e30a2c35b86bb0d7a09ec400838315e25d5c079809b1dae5d6425f811b022e5d44118974912415d661cc8383103a5d64badc09b1e955d6612a975902f64afc9b45759991e3004b598c5eaeaf095440e86b70d761af413d86a1232e596c25f96c7126a25dcbab83f906064c9cba18af9107f1b94964883eaeaf0954b63893512ee207464792c925f92bc61cc838305161adc35d86bd04f620140c7838115e2026cbaad333022d2bc612a965b21f612fcb63893111fa5d545799743264e0c9c1e68af0aeab0c0c4cb8a13083a179c3819532acc70954a95945d26d200b403d804d00a60144b314c17ad9254a460b91c4939b27342f357539452179aba8ca150bcd287650e85e6ae9f4d144e696c914155d362b1857f10ee32623b6c74502fa2004402891d11661db2ba5c0f30845213618e93a8907f5c3449a8977126216840bd87412e8a54b49b4876b128a21342f687b1069620fa9e8c255028e4f449c656f7873a1e1aa2bd4572ded5d2619383c6ae8f1a643ec52c982f61354a9684fd26d1327612a881d0da212fc65192c919395d1612a970d126a2474432874102f61434a8f81a5084200b403d47e5a57e2e045c4814f16e51db628594d5099e0c3c38247698eda1f943b45743935a179aba0c7070fb15cfe35986b704f61a62b9ac8132e695cf6065860aae770f4c3c887110f855ce61278adeae33206438c85792e315cde40c87430ece25ec4ba8939120a22c42de821f043a12a4b268372ae6b) (ReplayFast.packedGroup 6 0x3254631881b18bd02ae0bd825104f61acc0768a23268a203c38880ab2a5a042c9624149872e3252055c711101e1d040bd82510d7a1acc65080eb0b4e288450f86a1029231dc1fe838f18da574c4808869128e047c0a3814b0952129c055878f0f2210840e8414983261af43598ca11442287c3508805063a3254631971d07f205225c3c27b01da2e1c3598c7118e714bc5c74c7184f603b45c386b315fe32f412c86bd227632ac51193450ff620146388cb302f619546348c63029a31cc66287250f0e32541c1882126d131ce0a686b301da32cc2bd969f07223252638c27b01da148c5c34b8b8afa051c2db93cf03452e1e35e86b3194232f489d8aff01d61a846558cc304b220642de893111fa12a449a89771166288c9a286b710021fec4028b87171e3a0c64a8c77071a1d0c7568767198a1c1cba34b87883a330c0c993570a62141cb7d953f18ee2e060c78b872a652c0e8f38f8723ad289e00c802301c926a61c58c7a92c34ae40b6476d8eda5c5a092c3f117f503b60768529024923ee0c988050706577cb8e828b2eae0dea092c0ed285204921dbc719029e031c80e412581da5b040928303232e2e2c57c83b725f920fe1298b80876f1d040bd83970d7a596c2d38303135209ec35d86b7144e094c40f83f901da1acc350880518be43ec18e96330d320edc25d8ad711f61d0441f817b0e2219f43b3896112f625d4316891f11622514ab7954f1c3a1e3473b43b78e8605e41cb8253103e20043fd81471a4a219443388cd12f6100c3b383eb0e0e1f645814125a5fa2e2c402827b0d761adc5139197191e31c418e963301de0cdc5798a0f0d7a596c07686b30d420edc0a38bfb0d32049447dcb030e52164c43b412589861d04077883f141e0edc0758251102e1c4433e85850ece04944bd8105123e23ec24c84fb2a9d0ede1fe874102f603ac12884c3102e169c0d295d310c21c5445888fd123225144218e1d132e129caa78661076e107c73b431d87320c72638c74102f62bcc128881703265c7487d8c5f25f931b64bb876d0e0e54b262fc14d0e325c425c5c51d01d92e1e381838094570a3403845cd8742173418ec28b06391736079828b07424b04bac44a582f209541c3937081db1adc35d827b01da324c50e85cd0136129432a852f18d221145c6967b145631d25c0c14507c63992515c17904a6318435d86b7143a148c6588a2b034a05346544a2b8e8a05e4400880510c221944588919119a0dc4285951b061e133c66087250e0912960768c930b9a026c07984a527822e3241fc62f0cf62582252c4a52c811f1e14583811dae0c9c49047b181e60a2c155839926660a040898015046651641938380894b03b435e8c9f09761292272c03f02d912960768cbf100a09ec35d86b7143a324c2e682ef18ea1d0c0bc83970326026c079881f100232a4252811b022e097c9b981471a4a42ec433803f02da05bc4bd84e506461d9c3838704894b03b46548cbf100a09ec35d86b7143a324c2e682ef18ea1d0c0bc839704a6064c04d80f3103e0fe435e8c9f0b4e200435083ab0236045c1189373028e3494430886511622514466837118be100c1d9971a86db220418b42ef81360a2c0c78ed707020c9c490811681db09ec07682ef094a1f1c3d8883f0a5e1adc35d89cd1716195404d8c69170221145c1838504b65b1c49a893d11a20db43b6484585160e84155483f8a5e2e123e3c52f26b5129629182ee86db1c94ab88b9285df03b417784a506da1ec607986bd097e026c9e08b8686db201435087fb100209ec35e86bb0d6e1acc252883f108a0db412d96c7126625bc49a88b3123a24c41fc80f3103a168435986b704f6200435088050f622e4465a94330e8a05f44a2850b099e28ac1ff8385011a317c38287070e5232bc66395250f8d317e187832106ea24841418ed694571d1448e817d0a1a142c45986e510024c9c3b6955329aa1be4b2681270766221464388a7078e0c5c0eb83e318111ec64bb83f90b4220043fd86a10e860e344a293270ece1c1c3d8876d2e8e32da1b6c845100a1a843fd880104f61af435d86b70d6620fc12d96c7126a25dc49883f9094a20742d086b30d6e09ec350880506da31e46388741128a1a64515839307fe4c5c5788c7b17fb1ca458bc8010ff61f62578d6c7126625bc40e867d0afe5a643b087c6945720043fd93270ece1c1c3d887d918f50db64028e8305162e445c5874106da0e0cb8e831d863a0dea1b6c8051d062e44145809b264e1dac315836d0555211640286a10ff6200413d86bd0d761adc35984a5107e040440e85a1170a322c64b8305191e3a0c44b874118d64aa44508699108a0e2498b8af12d865cd4515974c95e305f41fe88010d42201449a8931123a22cc4a2850b0a1a133cb268375061e049c382965514571ca464c48458d425cdc383876d2e9a24d42da483f903a1684ba89753139a179c25f8e831426286450583f904b60e343a296c7264e1a6449a893112ee25143b387070f621f6451544a58d6e1aec35e827b100a465cb2d935b144e3a0cb198743097e2074252830304b60e3457c96c7126a25dc3b687070ecd12961fe84bf103a168440086a115e6323c12c80eb1d4205f4b63844d126a24c448e89451086142c0e1853f099e158464842ef81da1af417784bf0a4a2e1a177c0ed05de))))) (q (q (q (ReplayFast.packedGroup 6 0x9ec350809b027e0e0c5ca838f0f1a0b64b72862b05561b9c68b83dd115e348a3c6c0ab05fe1e343948a208f1b0e3c12a86a115e2348a09fc34d01560bfc3e380f30b9a1acc13d88ad115e0cdc04d881d01560bfc07986e50d661adc13d88010d422e1c09f82d9059622043c6825f0226033c47d892128b20a6489848fb864249e2440c3f311f504fe19b82552e1a24cc44a881d05fe03cc08086e50d4204fc3c6825f0226030c4408d23116e1a041418ed7055a0b7a440c2552e1a24d44598931103a0bfc2d0867f1d325b9468d83fd0e8605e4b7c88b71c3a25149b4963702422204b2a478d84aa5c3449a8977116624c440e85a1183627c44f78c3707fa1d0c0bc91c51c3a2514ab793690c5a18bc090878d2c1904fe40e82ff027e23ee691817927a235ea09fc2ff0d423a6468d813f2df122b612a970d12664c341d58c1719925d7412f8c1b07da332460d858111f51f1e1a685cd0d6e201422cc09b083f03cc08d811704661f1a1a6c6b301560d34ad0834d0d6602acb79841f069a11642d886b30d7a02acb69838f2ad6305a20fc34d0b9a1acc05596f30d6602ac402831d0516545c1ca841e869b02acaee80ab06020bfc562834d01560c0417f84590d7a2ccc58d84bf09530e3c60b434d81560c0417f8ac501560c0417f85cd0d7a1a84402828b063a0d341ca8b0888b31acc05584a92b4212a422c83830b9a16c435986bd015609ec1d596d3115a2cf4ab586b32e4e2dbc457c729061122b640c85b10d661af435082fd04b222bcb66970d126a31eca98471782f21d0ca7944a98156577440e80ab06020bfc22c83830b9a1af43508ac5163626d459989b704aa05e4b3c84bf2e1a22dc9b48051126a24c401688b318da23f403d8e1d2df612a442381212d2505264bd89390b7a087c10e814888b31acc05595e3100a173418e828b07061acc35e80ab0d420d34b79841f8d6602aca8b85b10d7a107c59e8421aad65b4220fc255103216c435986bd01561a8440282fd2a6222bc20e970d126a25dc5c08d81259235da1a6c8190dca0bfc1808ac5136a2ccc58489b704aa12fcb86893512622474456897711fa0d3459b874102f61354ba292c9083d0d360c78b3507021c640a6830f0699107e286952d2a3e4da40918847083e108438b802d121e5a4c43e883109ba116425345cd8d6602ac13d934525aa28942e6919705fe0e3452a519793aa0e3c52445cda57e1734512c27b268a1acc96280aa8b9b4b5413d934502021acc35e80ab10021a844028a2513c22a1c2e68a5502f21d0c53b83f91032104420984150a3608e454b8561232e2aa4533856510d1289640c82ff14da275452484bf04aa5c343a181792cf22894b6452d584f64afc9a2801901e6201414592d506f65d5c14052d5803209ec1cc8280a58b29e417f8ab4a57f09ec9a280ab0d664a7694e8a7705fa271294ec2ff060226e28cbc74310320954aa0919726be0c3c70e88b5116224e443389750b7206942818766a32f29ec17f8ab6a2eb0f8ca7e513b870e31aa638c81318e13e1e12683e308053dfe3ea869c9e7b057c0e0484d87362132784c259098216f277fc57b2e3d3b3612683eb12f2357c0e84c8784a6206cab8858507ca321c46587eb12de4d32653c14507c626aa434c5a71d0e1e5c43449ab849226ac2014c9b9936113c6534e778806051c0bc93e29ccb5d046634d25828e094c1f5858912f226ae46688cf10ca21c44d54cc782f21d0cb884cbf8722023265bd60b07ed32d640087fb0fb529061908a4098b332d45fa83d118b132d61f183cd17f1329611f811a99471a74a0e4c9da89a54b2645c23f0231321e1cb951b0e26587a60bc2552e1a4e3c60b4c7b98da5bea60bc819182d31e62c4942098e707241eb917498e309540a6857b2ccd241612a8eac8f17051cb88413f84aa16843a1817907fa205c482858327b624d44988865116655bc4a281a51c3a54fc3c5813f005a0c5c028807b109e22a20b5c03f02d52e1e332869694fb075c18c83c68ed34e3c3b44a2184f60c2640087fb061124161f88904943f09249ed89351266219498689abac220692482c5830e265ccc9ed48fb84aa05140fc82232e1121a6492895c8b9b16c4298453f83861582184c7d90297199434c40ed8d7229f2055c0ed015609ec0a594290d6631cc3598c95197a20846558523196603cc51193450d7a20140bd830918ee0e2c9e88c0704be515a184c09b0b99052e35980ed015604041848897114203cc13d853f0296108c5c7414b8d66330c6558cb301e624140bd87410d7a1acc65085a714464d1440087fb0d42095440c814b18ee0e3c4348c6d18be331449a8c630e525b649ed414b8d66288c9a2880511f6052a29fc6b301da14fc2928b8e8a7f1acc0768cab015609ec51193450d6e20043fd88050a7e2416a148cbc90d305e43a18c5f07fa07444bd897510ce22c44a281a51c3a050cb2a453f9986206412a82ef18ee05e41c7874318be3ab463189ab198902ae35980ed15fe32ac0558b8686e70c841e341d1901e1c443b3414992f625d448288b109525bec1b940ab8d6603b42958b8f0a521acc0768cc30d7a3284075827b14464d1440282510a3a32cc0bd8741029202ac662814b18ee325440d84bd07fa1d042d388010d4231b44808869128e129c0e1853f089a5af465d414b863a) (q (ReplayFast.packedGroup 6 0x142c42184cf0a7e4e2a0a4c0ab0d66046c4db88051d061af40a482fd05fe2db45908b15071a0bfc21086d2829309ec05586b3023626dc94e9345100a3a0c35e89f1060257745998b1b16762c241c4874307fa12fc2d3881906022004350814918da240449a89472d8e5b0c10f824f0ac6129c56f844d0a6e501459c414987121d0c25f88190d4205243b387192be527c605586b3023626dc4028e831b2a363cb699517167a0e243a188190d7a35ac784893512ee1d9c38c8d7693df4a7c79e8026936f5d2c08d49b584ba05941d2936f0426024404394a492cf2dec0a78b9a92c708c4a1d48b78cda4c22457ca75097229b2456c02102d922066078719185921de2c9955e8edb08cc6454459872e349220fd2992ac50d3e2d08ef118790c962c093e685df160c9878e9a823702ac359811b05de0c945de8beb05fa50a4568432585de046c05582ff06022eeca148ac485df0c94a14832508b2107c08d86b304f637cc6c7881b04a61acc55793450d6e20146e5814b069e34e4177831d1bbe1c34685434f872e206c129874302f2317c5fe8d0a864b116420f811b0d6602acad083250da50d3600d80fb28b10c9640280ab0d6609ec94e9345069a0c9417e825310362d4c28e8b5d0e1a545c18e87292da65b5c3b64325900a02ac359827b253a4d141a686b70d7a2cf46bb82510296032428e8d8102f60c9416c834f17fa545a192cb3d1ad612f419280e321010c966b5859310ee1bdc7348d8908c20c92369cd8f05fa2d9a22cc6d328521b4c13d86b3083e02ac40295a1253a4d141a6845905fa2dbc1299723119a25dc5a9881b0e2254b428e8b5c869b0e541a6831d2a2d116635e86b3083e35ac2d38d9704f602ac94e93452b421b4c40086a1100a35dc22c88810a3a3602440c711167a094440787410e1a545c18e88fb069a32746a3470d82f61d042e6c39518bd1166359841f1aee365c13d80ab253a4d14ad0880518661734a8b831d069a116468f46d3883e046c35986b7015609ec4028df3155e37d46c7880f268a0fa417e839704a62d9c20188cd12ee203c6e5871103a254b43a18ddf05de34e220fc70d28525cfc13d870d01560bfc08d8a75268a364440b86bd1ad203cc36986b710021a846ba86810136107c12f8113019e4c2406a97132c32361c68e856d089e0ff43a1838f236221a41d588fb1a89107e04d8d7514ea4d1435b88051862051c440841f1a39220612488010ff60e3c732470d81560bfc18095dd0d6609ec94e934502362cec35e8b330da61adc59a870d15be164cb9f88770dee39a459c84610d020c962b683248f8f1acc0a5470d81560bfc1808b3504f61acc94e9345102e20043fd88050492051cb9f87d90e1a1c1c37c8cc72ba62c6c59b828b2e091e36ae8876a8e1b0e541c78b09063a2c6a369c6d30e1a02ac08d82ff28521e323d8c4bb089e48fa3c6cd930d7a35a42d38d91102e29d412f80f310021a846ba809b0226035406796191a3a1d0c1c7817903a225d4458956f1c3a351418792788e1b200405582ff06021b4c5a0827b0d664a749a2870d07de0f7458488fb164d1c3613d86b3170e02ac17f8301168219fc35e8b330dcf12ec8f846d38156046c17f86e7285236446188d930da635d2373c0ab06020bfcaee8b4115be57cc369c8170e225c3a22cc80f08b1173613d8b87066e02acb7f816f1e861cdc88193332a691166124814707971c44663434d871e0e5c68f413f80821e0208dc6b30d6e02ac40285cd069a03cc09f83cb17de2ef404d841f02362ea412f838d16fa0f9c979857d17a90f2e09f834d01e6173435986b7100a0f2c6ca88210136116469d96ef02f2046c12f8c5527a237421e5c34d01360f2c09f85cd0d66201418e86d3071e5bbc68f46d3900a0f2c2e6831d027e0d3407981010b621acc35e80ab04f6046c08b825f0da656340a58d290e1a0a0c17682990dce4fd2386d39704ee0392373c2d9059644c2369c5b1183a0954b86893512ee20640bc88b7140e54a2252d13920510f2e1a6809b069a09ecbaa413f81560bfc09f8bbf079609ec2e686b3115e02ac17f813f100a1a8413d85cd069a1af46b686e71a4212fc04d80f3094a3b0c61a44a5811a207425243cb81560bfc09f88050d4209ec2e6834d0d661af46b686e71a4212fc04d8255103a20046cc8b870cfe1c343d88c3507e639c42c1878d1d4624dca0483831b16258c3c886d31a9218ac19081e305560bb41e547b191f635241ee879128151e360bc881d27a235e2386cd9901560eac5ca808d07de4662373c09b0f6218ac34096e6861316044c9413f81560bfc2e686bd04f6200435087c7027e2e8c5da8743097e1b9c5ca870d17821ca435983088e1b20742d0867f0e1a2dd42bf88fb175a0f74ab7970a8e1b19fc40e83f31ce23a7c49b87610e191b9e1a680ab027e0bfc04d86bd176a12fc3e380f30b9a1acc13d86e7115e02ac1a680f305fe1f1c09f86bd176a12fc04d8ba30f1a3b0c5ba478d81560bfc40e824f172e1d0c2de893512ee1d9c38c8bb68dcf2e8c40e8bc10dce2dd412f8113019e03542bf87430bca168440486a10b6a24d44988c6d2ade2ee44b38bac8dcf093caa08bb6827f1f1c40e80ab05fe0d3407986bd027e1b4425f8d1901360e3c8e2811b12f6097c49c8c2b271a359209fc7c701560bfc1a685cd0d66) (ReplayFast.packedGroup 6 0x206358882504be110a03fc081000201fab2dc5f512561bacb4056558c46202ab27c16302ba4eb412281d528cd28ae0438a2aac670f641f28d40ac5b060c0e050fba1f6318ab02c5ff2c0a1a5aaf9c6f709d131fe63f95f306060bf46554c7fac5a2cd262ecb6d05fa330a1eac3d52c6631741e68c7eac670f841e78cd287ab32341ea8cdcac5b2d4c17f8af6abe73234af98d76a4c7498c91853c1992e57746ca4371919a232445988b927820dc2b12c8010fee18fc36d561fa80e13145b0561990021fdc36f463f8c7e191c98556138022015a0adc65110521b820aac15b000a0552b08ccf719ba0c0c5864d3f80a61b342f596a0985730ac69f83df1add30be2be8565185d3ac62f88eb09d5700c475549958aca2652a81c20d2a0549e61289278a6770d5c99d560d8f3e5af218ec7510639582e1c796e094831eac520484d8ea2213247dc7a511f557ee3cf97129cf71d5cb324189831239ea712c5a71c49578e137960cabbf00dca0380e4a6034c04acbd59709021224237905eab7356e4ae8d5d10902122481e55d1a082123c8cf55b9a37246942419048ab6f11bc8ce55af891a11fc82055ab95422aa42688a96ab4319b42305597ab2e11c42419212ab2f41a42359076ab2b51349a2558d8bee1a62ab5c47320e1554627e9062aa8b099c9975263a4c613ec88053b3adb65914010935d276554d61339320aa631344872483b903a20ec2dd5525aa6614c24d5c1471355308e25d8db096f7308c5bd551f984a3252a8cd3b32c8937c601580511be1545e300814aa70b1e1422551bfa16e430c27c90bca34f048c27d9384a3433fec23584811ff93fce34996129fa33f4428284fb237d3f468d384fd23413ef637486eb1fa13eee7f98fbb1f7a13e47e04ff39fe6141427d90069fe73fe427e8ff2aa0700fc65254e1802e58b2784c6e90e452e961c68ba49a8b00d428292d68e071c0c7844b7b9a8a30c208dd74b04e2538408d49f196f627c2a79c8010ff61f64b0994f2a9fb03bc5c254f38e5203b26a2cd4507b6324a9efc277004d34661c78d18a2a303bc9ef8b9096eb051c124838f198d27c65ba89f085a342048f882d122a1517e09984ea984b517c60383cf1849295e6b58a56a1eb43d427c90d8a32f09c413c86989ad735ac1cb9196a9c319543fd8805074e533a641c24903ed308e6418c23079e3012a67c72d0f0d517e1f383d11909320e1f383d119052dee5ba8253049a2deaa2bc57326e5513615b8321273150ee129824d16fd4e0635d93810e52402aa10c12f0e094e0640087fb0fb2584c3949344933b39c44ce94729ac70f346b14dd5856e5452628cc5127023752a02c4c52a0d295e52b89e2a7f711dc8d653f990021fecb124d5f9abe55c279fc74307122064aa8453b90323cfc29d53e7813a0aaa9f1c1092095387670e93c184460ef29c5c30f07710c9612c8324a67f1c442bd94e0930b4cfc09b8985092212349095373902a0f4c74393fb2ac50c9606383249abf357ca675371818e508a667cccf208204147ee5357889e41c29a6cb4107e22c2298bc05d051140a61f29028a61f16249fc52fd8cfa558a20fc41f28e54bde1eb83d9186d2b761f183cd15b94b562c794049a930f941ec8d48a58b15b443452bf897a36ba951c6d10d9e49aa94ec713101e095c1c995711abe54b293cc25304922b7a8abc975299d44e63328694a26320043fd82e70fb140a61ec8d46a017199434985e69fff25bc3df4f43a54616ea7a0d3531a8d3cf6afb816a9e1304e427747d78b1a1f5a778cef11e122cfc1ca8ac49e130e441c98ad29de302345848397157d3a8e75195fb167d3a8e7518393071a2c12751d50301193a7e0b2936496472c8cad78397071e2c6a591cb3f15a60e2c5914e9b8e261c645ab4e999d320f941f58ad89d332bac1f18b189ccb08c42e14df59036205c59e41fd90e207f244cc6d1113137ce00995aa9b1f1bac7a04d8b90022014b964d89a37642ec1a591909b0f0faca304d818c8e1a3c36e4d6ba32e0e344e84a5794f20e2c52b4d6587ae352269cc58328bd34d62ff86949a53207c2014d219036100a68ec9770ddd3296097816c993b19f49344c8b8c3e10e263dd1f10d9a47ba636c67d2811287e2c08a1e98bf317c36886cd2001317e7ff86cf2015315607a87e081e31b4c6728d4707ae30ca038c0f100e130765d4838d1779305eb77959697fb1d043a18d3496eb096c127825516e92e8e0c595448227097c06c8112943f207450f4b81ab7233925aec23325ed2ce619f915c964f466c85a834322ad2bc65cb8b7507e22f02512d0e321e211d486a4a21879a0f8c1f28c28940f08cc65249f197760924618483f82f620fa4dbc6cf23312406ac684c5097635a2369c6d3182a0f4466a46d387c60f34612453f8cda1192210c0b1015e091210dc44b0a4a10e20a4c11b0a5609ec05586b3023626dc94e9345100a3a0c400814904360bf417f8b6d16421b4c1c6825b0842234c467893916a615e42dc442187ce0f3c57388fb1659086e08d8149015626dc35e86a108420c04aee8b331676206425f95f30a4a14fc31586810af2086a29fc09d074a1af415593af0a6f2d8c2254421900a046c35980ab136e3a0c35e88010d4236546c796d3167a35ac40c85a107fa1d0c12c80eb1e123a8449a8931089a24742928d8102fa))) (q (ReplayFast.packedGroup 6 0x10ec01484811e4a121401440658052120403288e5090a3c92472c02900ca012c318c48509124f5c0218e5680cb00a4240806516c63c52032c0290d9611bc73184810bda169c2d084090c22109c47288e3106623844af89131216252c2668631091204040328b631e423c6472080b51f3101962f68b631e3239042a395a90e06019432b8ec90e1609bc49f46638b4616946dd44b38cd2179a221c4871cbd00a65b184b3090612cc0148e630bda110c27c8f911ec200bc4888e2711c2109c2208f448887110c2358f5c888711fc2268f811f1a3e142a385e126da4cb474640299cc600a4241847f05ce11ac22186690bda395c4868e5309f23e447b0802f0cc62442486c5471caa005401080b9017a167c03284eb0a0a144c7178245036e3a42331c90d11c2109a221c2e709063922014ce630bda012c2cf848308fe11ac37d80291eaa198c2f086670cca19ac75e8f01088624544a78f510a0a1f4c73c880b0a224d824a7cebd0bc217b42218f51122a141473c820d2a064d84290859c922b17b475e84431ea224544a7841911aa20cc27684270a1e3cda4a7c0352a1a39e248acebd1d9e20dc1d785a50b42354c28e8d50888713e47c88f61006a245c73c88ab2a1a4ac476740818c561b82014c5ed0b3e104c33495ad26121a6434e86b1104a0204014803f1f22110caf289152dae179c3119510922b16942d08f791d0216342828dbc8df7167c7248e570cd21a6434e88250f5a1f3471d8d4f129e1bec37ec6b310151bee37286fb0dfa394c71a84f906823d84391891512e1353e412859f0b4a1684357880b0c461d4c6a784b50172119c72a858d1ca613e46de4d4f8b4e16942d084610b1a369a4a7c4130bcd02069f480b526120204070490d9c8a110470044b39e5e12cc720890d1e2a109c471890b0b4e16843688109099924362598e411cc617b42d385a10882384c08386d1129e13343b0890d1dc6214414c971700a23a72476c3572d0912ce173804b096623b4331c6990d3a209431593d288b7169c2d180ad0cc6116a476c5a70b46168432b86670cd219ac78c8eb9015a116c47688e11212109c78a8d4f2e3e038a6a7d2d52bf6353a96ac5a70b4616942d08dd7085e36b26a7c5a70b423beca8a92d5085e327c6d983dd1a9d4b562d285a11ab632c41ee8de28967012c73185a70b461694b2386570bb6199c33286690cd63c6475c80ad08b623b447084271e2a12cca0392d500ca14742948ddd0e22376a259c0e32a3a12ccb9bc51d0871591e2d385a30b4a1a6434e940701c6557c28e858d1b4a56b435884b2abcb1a6434e86b1104a1e7c405874f2c8d3cce2ed8698809718240254d9d8b4e16942d08da7178e1ac441486d8929f169c2d0810b099a253c31d45e9803a05b2025c04b2e6e398c02585e90c063cbc2448e410baa11bc78c95a91e4202d498492ff0a9e367448789691e66244448485a70b421b2c26680412bc93e667998f6101be13f47cc573f8b7e1b62b9bc5fd1e515c9e16480e29f3300fc73945e980963c9424286031e5d012e02585e89e9312047c645e98c06120423f8f8c8097120c7cc8e630bb217542f4859f2e4e5cdc27c8f911ec200a4017803512222384213848108d6180c7468f451c4e3d74106804b016a4c2401381291e915cde30185630baa12042358f84ae4f180c2408e5eae3f040436884cca7c300fc2cf80df2bee02bc05893e102d94cb628280649f3b151c2358f589f3312047cc40658b4616942d08dbb0a3a3712025c5a70b4a012c03284291e893e4627c8f909f3317f43018f949f2310649968f609f0b3e3472f8f5d2b523e027b0c5a30b4a1ba426b4f49806e4bfc25680b50a9e091408880de9e6708347398eb11df5367637485d90b46169426f811d024639cc01f820d004e037c0b68181036e3672761c0b5004d3a461048ca49cc75c7c74885a30b4a3d247998035090611fc240846b1cc63e447ce8f610cd24c2405a95a91f0a048c27d84d91226236420c85ef1f320b9c02082a901c23b0c0724f49888a111c7168f9908765c9c7a488e90c12014c42893d70086398cb99c1072e2d5cb605780b511d5109e2d385a5084d5ca699685a30b4a048c26c57278b4a111c21d8e2d2b063d22b91c05308515c7eb8f8b631e65253e485894eae3f0114240848308fe11ac7ce8e631f223d84173820d27d15c6e3788314ae2f00ac03d571380921824140570f903a16eab86c7b90be21a12b85c4cb098633b2b67c25b2d9d5c26392872b01d95bee3a6880aa87b1a24a1e55df8d66056a94dc82d27de551452192e32536039c70195df0cd61a72b21c0bf2c855be63a58786addf1fec25a56e7905a1ac42e1823509695b9613d929aac37005cb0d56e18d66255cb68d6d105e950960e49473284a5582522d6e115362ae438c8a44adc35b7c54c871314695b7e3889728adb31b8cb698464adaf1bfc37d880aada703dc17b56d181ee0b1ab66c6f50de6202ab64c6070e755b063c7856f0f7d5af60b0816927595ae61c2831111a6542c1dd56b790524b8ab58cde307a6356a521d3ef105a290caa252db828e069496d850aad431d243a385e6ad3320a49da87470e4a1e1ab3cc2e31a0119263a68e828c8319043245663903a598a324c649261559962179510acc7096426585bc9d8703d47614443904a2604405879f25fd) (q (ReplayFast.packedGroup 6 0x38d623f84851e5d3806014859f2d9a181c39946b98bf21cca21bc6b9086e12d2259c4130bfe12ca6f5c4810d963ca26a7c0290bfe18146a78f5d08d63cba6a7c46f09023c6269bc1dd004d23a611d84ad0ac122b612f932080cb51b420140298b4e168c2d0806511d200a495e8dac8f1b12c43f08805009708fc28d402980ca00a4731878d009622b425887e1100208ec2b0404b8f1a019469b84b100ca1e3469b841511d2012c3588d4f0b4a16846f58dde9a6f34dc0148e63087e10ec79484ff1f3a3e226f5c5a50b4231546d4c4c916b5362e3cf85609a2b12c43f088011a29354e2ac855b1002532a3c6cd3711d2398c2d385a50b42369c3c68db30e22148c6d84d5183c6510a3c6c8e90052019469b85a10b4e57ec61d85a51b4e14942d285a10b4e369c5e481470a4636c428b878c9a6f23a4032804b1a6e169c2d185a11b3e371454a842f121a362c6a7c4e101d934de474894f8b4a16846de48e98a5214740148e630b46169429588e91bb6198c5ed87111bba501c62381470f1a0e5c6be4915904e253a474c06511d224544c08b699e3211fc7aa498188d611b4792491580ca00a40258d3691d314ac28e80650052012c73188e90b1a260448a8b691a6f49c42228e5b08e23d625b4c0650052012c7948f19087e11bc2588f2f0d6244e24c0ce6311d201942d28b69087626025b4c4b118aa1ac45a684c91b7d26060148e63087e22b47ce8f28929f1634732960c922b11fc27c848308d614147aa8e491cf2540c7a8490d896223ac287843704761e8c2b047a79b1612c23d1c7a30f4e179a485c6b111d51d3e33e8f8c80cb0194014874f1f1224343a780290096242c9ec8e5a92170194014874f090e3e223a7c90b0096245423f8485090e253c2228f2f016a5914ad6866908261d3a4a7c4451c81245622280651216104c0258f250902120c7c68e570cd256b4984874f8b3e1d3a485c0650052242ca88843f08763e24486c47f1e51242e0328e630b4e168c2d285a11b4a369c4728da91b361c446d5882712131e7c3ed48e58b4a16842d385291b4d1e363f98221045a1fa43c6411d81ea12d2032c0651cc6047447288e98b4e16942d08da70a5216346cd8da90e2236aa472ce63005204742a39511115b10ec220843f1c463ca47be802f0df717d47c8411d80ca00a473185a70b46167c2d285a11b4a375c33185c10a5214ac6ed8bdb0e221c646ee8cfb280e311c0a3811d1bb213245ac80f5023612d4220843f2a6a3a2495c84e4823b01942d285a31cc6198c2d08dd70a52376c3888ddd0e2a169c6d28563089a104c014804b0d7e1ac408e843b086210fc98589091e524494ad684830df504762d285a30b4e369435885a11bae16fc97380b908ce19a436f40659cc6019408e846108ce02e42d185a10a3a148c21792e71b8a165c2ca8ded096a37ac38c84c92c3e046c681486f900a12ac28d46d7871e06d469b411d8a3a21bc22f8e63023a151c36b850509f23a0445684831ca522b6106803f0b3a037c07a8525085e05bc08d84b48daf21bc025802900ca0474209859f0902120c36b8e5b0e9e3e5236bc04b0826019408e8483090221bc2a3859f0dae3e04729874f85ce579236bc41300ca04747318483090221bc2a68f61122e217c36b8e5f0e9e16740f3820d1e1e3a3401a834b259d1d3e7b0890f12d217d42a387ad1cd23c2419b85f51f221494224802f006a05bc70246d780961d3c2cf86d70d2a1f4c35e880a90df398c025802900ca04742a685470826169c2cf85a1261212042418e5f1cb6394c3a784f90dae1a542c68d9e823b147408e4429802a22b208ec54710de2394731804b0052151c08e88e900ca104c22f842891d34f742228f7d09fa3a22214c42f0052012c73185a70b4a3ca47908f15089213f47098e7300a610a447488510e9e146c34f803f2e663902472c065082600a402585a70b4211949848daf002a132420d8b451e52112421f874f16ba146a437c54d00ca5994014804b08ca005420d8f290826167c9848e410e9e21ba08ec51d023921be24486d71e5d1d3e30d874f0bcd04762d385a12cca367a032c66900ca151c22e811d0a3a169c2d08d9e823b047424485630a3a148c73185a70452088411685a11b621c446d98e69187614945e4814703ee21bc43281a50a2f0e5c6b4411d8052398c7ca8f81088a3cbc2fa8f91005e112471340658cd201940148f95088a3cbc731851d0b4616846e285970906141472f820d1d190196014804b00ca047493884450912396a08ec51d0b4616842ca85970902122434084c92c3e390406c8cb880cb19a433785a30b4214746f58595104a1f62014ce630b3e18ac01486cb09020194472890b08de122478c8e41016a1334790811d121a145428b866f0cda202c2df842f0b4e167c2d08daf0a4626046cf8b690e2236ca28bc517016a167c98492ff095a153c122820b0082037a486cf19016a13347908677121a4c2497f84ab0b4a168448a8dbd1bbe367436c8711104a378a48ac5a50b8216fc2c793e10db239cc27e8dbe921b169c2d285a10bb619b4484845d0872369c2c78df29213168c2d285a11bae5cfc6ec44cd8a1e151c72a85e109d1047624086cb0202169c2d0811d12222424266411d8dd2168c2d28f6109be13f408e81271ce649bc1ab8ec8921710ec03248e580ca) (ReplayFast.packedGroup 6 0x23aa01ec0290b461694b3281dd007a501c1de8c470b1a4f9457184c918961ac47328458877b59941de81dd00521c1c4b0880116f2170c11882650f16536c2ae86f70a9e03b23c5c7f30b46088411687e90b4a29043c58bda96f325840ee803d280e599401485a30b4a16343ea8a9d29e633ec0a7852b02de36725acc52b1483168c2d28d7d072e2f6a4b0c4590a9f181c0144459805207742cf84590b8608d447584b508625b349bb8ce688b300f40ee96650052168c2d2858d0faa4b0c6ec84c928322d6201ec5a5007a59940ee85a31bba39d462783bd00521c1c3f98221045a1fa42958be3028e5c441cb8d84807b00a41de875b0a9e1ccc37986f70dea1b944b98737066e0774b3287070fe61fbc2d187e90b4a00f473a84590b0a25843589139189619f43df8f811db62634093852b12ee137c5bc8767122e0e3c455971a92c3167c40548adae7622261c6898d12ee074222cc029077a1d6c2a787330de61bd42cf845910151b661c68ecc88b3077401e86b10a9e44e401483bd0eb61ccc37b87372cca1c1c3f7822904421fa42d2852b0db2116471d83df1482350a36cc0290e0e2d8c456403d80520ef43ad854f0e6617840ee96650b46169436c93d7002a010c01e843b08ce54d42588b590d6213246ec46d9acca00a41de875b0a9e1ccc37986f50bc2167c36c86b110151b662d185a500523764aea867d1e5e120c2358e5f25fe3d722a7c1dd2cca00a42d185a50baa18142ff85f9259a153c73a8ddd1bb219f46a78f2f25fe396a2a7c0290bfe17e496696650b4a153c6278c4b0cfa1b447ca454f83ba14ac0ee88890db200a42ff85f9259a18141de96650b3e16942a78de717c6353c6f5814708be151c7318e451b3a170407a89608a9f00a42ff86050eb61cdc38387ef045208843f485a51a9e151c2a7854d115a11640a38e3b1b3a0f7c1ad83c71a8522b63f7822904421fa42d28bb917be0fac33e877318f122261de81dd2cca168c2d28ddd1afa11642958bda8db3222401445558c0a38d20eec3bd0eb6599401485a30b4a16846eb81dd0aaa1b64624874f0e66222630285ff1c691d3e37a86f71bf91b662d285a11bc6167c2c486d90d625b3473287328db316942d08de31bbe57543a7455583ba0ef43ad80290aaa57342cf88892ba91556b3285a50b4207746f18a9f0b46375c1de875b0052167c36c86050bf24b346ef859d2c7e353c264867d08be151c5ad8e4501ea155236cc02903ba0ef43ad87330dee1bd42d185a10b4a59946eb859f0b3a58fcb1d86d927b24f5c01e88ad16b613246ef88898d625b3236cc5a30b421694b328dd700521bdc37a963b08be07746f18a9f077a1d6c2cf8e010d6212bc6ef84c90cfa2d6c722855584be222429841dd8b4616842d296651bae00a42cf879f0aaa16443ea86d91a9e077447584b101ea23a4b66935d002e57dc9eb930083bb16942d085a31bae353c2c88c4900521f543cf8a9f01da53cc37b8cfd0ac2053c0ee8d9d24de4f5498046d98052181c2d185a10b4a59946eb8029077a1d6c2aa854f0b2231243ea879f0db236749ea9501078e356c6c18cfd07ae3bec2408f0e9b07168c2d085a51bae11743cf8a9f00521ca4a798da90bcd1b662d185a10b4a59946eb845d005215542c88c490faa1e7c54f8147029e2f7467e872929e6179c6d493d91b06377c31e86d89b53168c2d085a51bae167c7298e310c461b6425a8ddf01ea36a26cec0291d1a12242408e2f2b4a39ca2aac5a30b4216946eb879f153e167c6ce845d1c6e31242c38f070aaa555c74045559e0e168c2d085a51bae1e7c2768555078e3a066ad83d11afd38de3cf87dd0bfe076473486f72b8a179c0768213046a595425a444388863e326ced6db0dee354a5f0c59d2aad2f1e0f187ab078d0ef65f085a12cca16941de8bdd0a5e2f1a6c1c5a50b4213249918b5a8ee73e0427d8f2e877b59945f08bc70b4616842d28dd70052360c62483bd19fa05346ce8de31cd257143b94d9d8b4a2f842d0966500522f1c1de8cfd1b3a0f946bf4d9d8f5a16945f085a12cca00a45e383bd1b3a1cec62686b12272377c33e8f0e9b3b00a42d285a10bfe17e46ce8ddf0d9e3c3a626c59f2d990ef62d285a1153e168c6eb87070fde167c11482210fd21cbc39687271bc603b46bf8c4d1c6e4bac6ad8e6d130e264445c88d1077a25e41878383071634ccb7d837b05261e8a736c5850f8538de3a68d330716161471b8402989b16942d08de3153e168c6eb96b107d232c462696569b0716942d08d831afd1dce2d285a1153e168c6eb859f0f3e5c24b7d880b1a661dcc1c38e6c9b07051c0f381930b4a168454f85a31bae1fbc2cf822904421fa46c18de30f3e5c243968cfd02de0e44736877310152f86b328be1005137a698395609b071c1c71d83f107d60f7c1f98a7119be350c647872f0e4e595c0768c4d857e5a849754be18a56168c2d285291bb62f8473a8c4d0b0e051c6c1858d0b863a1411895c502e9360e2d28c4d17c21c1c3f7822904421fa46f48e3b07d6360a73cc3eb1c7539962ff85f90db1398e7228f2f01be396e2418e5e8aa708fc2cf880b085e146c2a984b09c9308cc1074e359c6a392272bc45f08261a7c01384e310dd394e2cf8e3510161534724cf491e4939167c08f2f09f6120c746803f1cbd38ee2c49307261d)))) (q (q (ReplayFast.packedGroup 6 0x17849844b5b90224bf25acc5d30bba1cea22cc3d908b12d367e891be92c32584847906b0902420a571c7032a65290620787ef26012646243848520d12606093971a92c32584241848f24b925869198489243d253e4a78483091e49624a7d22f0912486a486d08d0ec2423a47dc66908cd192e321864b0bcd23a6b4e824491cb239481e904108d640fa472c8e5233e11c48ce48e589064fea18ac481062921be8a894fc909b17cc2f785f524d51fbe2f185d90d291bf641686fc8f4f1d341be478b86360de23a7c801078d1b5ea52820e8cc70ce4672463787162e3a18ac4171316120c23f908883574ae401c8e4702e2080c0d5428984a6095c567400b8c260da431b894b25522284144800b062915563318f271ed6120c2aa8e588cc73dac33180a12cbe39642448f8e8cc73d5c3318f8f08de3daa331d4bf1ed611c472c463184da028c4184605820a34fa2cfc4c5193d15562d585af08d64c547ab454f8faa41522a1c4c52e1d145e409965889672b045618311157d12be09184fd09571ba426e445987120c443a1879122ae22c445c8e1c88870764130858f042510de2b78988877b54140eb9351042600fcb4243558ae2150a114c9251235078635d880a83bb097c06c8214811f1ab4370403d849e4fc2014c5a7005200f42d1808f0b4a14746d2402983c20d54047803d00520774a038e7503b21d3c3fb855f0e6617549848a3e83bb0784047803d00520774413879f0b8608c42ae86f7045238d428e93b284531bdc30293d7002e14749ae41dd811e00f401487070fde169c11482210fd216940ee4355811e00f428f88e483c3023c01e80290e0e1fbc2d3822904421fa42d2858f0b1a077628e852b1b5630e46cd8bc51cf2359a08ac58d02e9023e2d085a7007a023c61d8115005106f60f08d36830b00dc76141158b4a16842d38da70e0e1fcc110822d0fd2148c2928d9f1b622f240a385172e21023e08a85a70b4200f42d18dad011e16446d985630a9e16946d380290e0e1fcc3f787e90a4614943998db112e62f242f086f50dee58ec98481850f7e26344bb876707060e3c0da8d26830b12242408e40822b00f42d385a30b4236b404785910a9e16946d3802927ae005429187330bc21bd437b84652c75023e047854f24e200a404793d5042d023e014803d0b4e168c2d08dad0e9e07642a78a850b4a369c2cf81151c6a023c3a9821504be2d142648daf0a461ab402581bd0e650456014803d0b4e168c2d08dad0e9e07642a785a70b4200f454285a31b5a00a471a8981011e176c9848b68811f1e8c259855e809720a44128732807b00a401e877b011e012c41287330bfe17e436e404b805200f43bd811500961f44417404b809600f401494cd030a38d42ff87cf2b39061601e804b299a023c014860527b218c439987cf08850456025808f007a00a4415882d104e16fca66845d1a6a38d430287328097012c0c281150a3a2d62025c03d022a06142d185a10b4a375c1c187fb0ff210bc292804b17ca1c0c36b4185822a00f43fd80290e0e1fcc2d18221045a1fa42d285a1030a375c2178525096a2f9407a966d02162d820c2c1150b4a00f441685a30a3a376436788270eb6023c014870703ba1cdc39983550bfe3bd208ac03d022a168c2d285a11bae20ac6ed41158a3a00f401485a30b421dec6f6408f807a1fec3fc80290e0e1be437b8115030a20ac413808f03bb1fe43f985a304421fa42d28ddd1afa376c0ee96210b4a168c6be838314820e349d48d3083bb168c2d283eb07a6311c93d8d58831b1f0ca358d20830b168408a85a3007a1fe43fd80290dee16940478dd6822b061401e87f70ff600a437b81152aae37f42ae8231047612d411087e90b4a168421d8e350cee1f3c21793fd1b7a378c6248d5b16b6161c9b84185807a1fdc3fd80290dee061408a855d047612d42eb882d104e567421d8e34822b00f401487d10fde08843f485a50b4204540c6859d03ba1dec41741dd9bc636f438388291bc21cdc6bf88fb2d6239b44c888d11a420e5c1c68bdd109a34ca0c6c5bf0079061625888e911d5045601e80290dee1fec3fc808f885e012e02584b4807b00a41de84370dee00f4217878c807b077401e85a30b42371422f8029086e1bdc2f28459077a077401e870704421fa42d08c4d0d6212ac257886f1b9654cc119818d030a1a7c2648d2d17a62d44291808f1b9a04541c79313198e167461f811b0aa7051467a4437877a1554331878b01da243422e85e70ea6154c21b478b8b42077401e80290aaa0ef430285ff0bf24b346e58d4f09922d4407a842f089612d4042808f1cad198e20a841308221e9a2aac1dd007a168c2d08dc488b3168c0ee85a108b200f46e24459877a11646a9850f1a2911661de8459047612bc2a987ff0a22157222cc3bd08b2200421784b488b3167c01483bd08b210dc22e84130cc615542f346638b3e00a41de8459086e12ca22cc6f70aba08e443796cc877b077401e894e83bb14740ee8563007a00a438387f30fde168c3f485a51b7616346e183bd1b7e19f43df898d0a5614a44bb8bcf1b821d9c1cb8d70877b00a435885a5007a14742d18dbb03ba16342cf96cd0d623994294873283bb147401e866327ca00f40ee85a5169907762e1823129b600f411a80290b3e16942648dbf0d625b9c73296cd281a) (q (ReplayFast.packedGroup 6 0x13ec9294d9b87a6558a6c2c583049e50226c1c6650cce202a6c0c179071e54ba6bfc5d32bb135f60a48c38989b1acc6264aeb87ce2baa6b8d3450bce19ac17b404b8bfe1bdc0254b7dadfe2df40a78b9c9ad3199433593f29a9f536429f8d4e8e6b175439a4d6788ea46b26a7c6e305e92ea65d48d4f07160e1c67244ef8dee13ba6adc7250e56179a6accd0b098e2c526a9cd530da253b26a9d21b0d9e48ba5d6cbc107b22eb26a7cb9d070a2ef262ed3c118ba57748b24d43a9b21b8a69fc3f11a9531ee93a8c7a9a6f200417a4ba9999a2ea41c88d1e9a67181c1b1873a850f0b3c32e828700120aca698c9652281253e4a7908d129e34c483f4d29890234a2698c94f0902419a694c46f2421349e414808e99fb12f46b44bdd8bc22f7267dce0301c131ce3758316989f1b740a4869d189b209437041e981a610a208fc1e9023e0562624c7f9100a1b82006c3af001a0ad2623ce8b016e0be261dc6b1191530e607982f897cf067c5cb4be58cd60b94490400b8dd60cf40054155a79205525f1c7572e092f7e2a38702823b10bc08e4bdd85764d1a302cb63091e12248b4402b805618122a6c66f0a9a119a5edd64319ce118a26ec90f09b92f3e14582f8977f47ec28291d2976307241ef81fa975717542f0873a96ff0e2ca514895ab0a288497b8c1e8777151cab942df8776225416f8bef177e0bfc5c8942d17564df45bf4bab85be2fbc44a8bbf05fe2e441dd80f305f20a2ca148bed179e1314b67858116ff50445bf489585be311c5f747218b5a526a16fc3bb05be1876412943e85bf2fcc5ed8bed177e0b7c56982fd172218745bf858307d6225407f8bcd098239c4499930d26fe1c8244ac58307760bdca1582ad284a2ec230ecbbf05be2b4c17e8b9117b6225416f8ad317b62fb407f8bcd09822efc17e8b9117ce18745f9489587760be417b942b055a2ec45d5827101190b7e16f975b16fd0b7e44a82df17dd22565f98bbf07d62f6c5f68583077603cc17b82ad10260bfc5c8942d18922ec4367841e85bf2f745f98bdb17da0eec07982f70136045c16f941d05ca2e445ef84b917990b7e5df83eb0136045c06183bb01e60bdc1568c491ce22e4449988950d060b7a5eec0f328352f6e5ed8bf317ca2f6c33b83bb105a1b7a5edcc3915a62fcc5df82fd102a095c5c88be316fe2f741f5937f28c22f6caa44be395a630ec5f78bbf05fa2e4441683bb13c631345d883d317c531366ea82b70f521e9417a828f18992f8e5698bbf05fa2e441388be2989b179ca1e948497c72efc17e8b9104ae2f8c14594d9179a12f430e4be3811a20545f188cb12de5c845eb4c398b522fcc1dd89e301e6099c17b82ad25362fbc5df82ff172250b415c8bb107a630e406c94af022530e65f98b7f17ba51cc94c8b5a97d7161c6394be98bae1a521ddc3bb17da1acc5f786bd179a2efc40f8beb17e6052461c8b7f28760fac626830315a603cc133858b284e2fa47068bb12a92558c061898724e622e4a5394ac989b1acc5f78beb0cfa2fca61cc6bd179a1acc5f783bb17da2efc5f58bf3029220046ea8bb10cfa0c0c56980d9147e515c5f44beb87762fb4a0383bb17da1af45e686b710021fec4f18b7f02922fac2c68be908c22f5c2278c390fb231349c0808d02de053c8634c4d977e278c1f1937d011a312e7f9959498731af45e686b317de0eec5f68beb097616345f4844f0d6e11845df8b7f02921aec4f1900b23c20f8c9be944d01192fae5bf81490d7620043fd89e30fba1f6c80586f90e522f5c2c39367011a05bc9be814f219515162ff8698843f113c3cb81cf1d0e1514494821f1206129a1ddc5b107762fcc61c8beb177d0eee3598bef188e1acc5f786bd179a12fc0a483bb16fe312476b8e71127a2344127828b177e09c45f14c49855a0adc4ce8bb0877705243598bef0d7a2f3425f881d0b6220046ea8bbf17622f9c5f583d30f2216ecb678931126624f41c188b912de23441389339011a2f8c19e8d01055a0eea61cc1490d662fbc5f68c3916fe2efc181941115a530e635e8bcd0d662fbc25f881d049e16ec498893d1172234461c8c4795a630ee1818bbe987305243598bef100a046c5df808d07c634a49488383051634041bd82ad056e0c3c5d883b983920ee25f5c6b317de0c0c569814917da1af45e684bf17d63b5c145857f17e6046c0468b9528225acc5bf4beb97da052415c8beb0afe2fca5f5c6bd17da4fe4b2285812b6657ec5bf4bab97da0a0c1458bab06220f345f38821251e5ae420187eb119a22cc1b74be58cfa2fba5f1c08d172a55c230ec61d17da2efc18194c517dd18762bf88130b7624cc4b78bbf102615fc1818bef1b02278c30e8bb107a651a4ab1461d8d663754a3c82b71d6a1e94370861d268d2f7e12f8b7f04ce2fb42c18bdf1ce224cc47b92bd089a032c341849697bf099c5f6825f16fe160c5df83e71042091c07a88eb089a2f7c5f481cb0f1e4ffc496892310e6261c0fd82db0f892f7e3d6826717da0b2422e84c517de5074301869c831f063c3ab828b07012f765f9858b16fd1c86305872117622f6e7068be8979f2efc5ca82ff04e22e425e4c25f04252f1660b8bee90eb0ff40bc887497732ee45f584bb17912ee625c969696f308e41e34b698ace113c2a2c5bb28c615121b9c7a506e50c96263832496c3) (ReplayFast.packedGroup 6 0x29cc29689f301be5c0a63cc14f0e3631e26edca7713720c045098dc314da1a9c26180eb081e10442098ddb14ea096440e8e351c6e29ec3f7867d0afe4c0441d80c30c5652d47a14e379b8629b420a8e6929f629cc52d8567043d38d640e89b904b21a9c26180eb0046103c00c8411082627cc06f8581018e4c047a1867700e6556441d4ddb937229b453b84c31c5e26e45368a77098629ec3f7867d0046103c00c8413260248fc90e80df089e11cc6ed8a729c5f26e401180190826501c48a89f301be29cc06393569c0309446fec52b13a937862c7852c9bbb14a453c4ddb8b1e49526ecc3df2ac5370e35e8411082612c26e0c40f082a468c8de84f9238536f611c82330425331e327844a8d631ac42584877848e51c4aaf89a7105a14ac4e585c313e608c4294851d29b628044fc89fb1036134429e82fd0e224b8c4f38691140514b60ec94da86e316142b68aac848f27dc1238da90a5a2a5443b955f137a29bc17e83710d22285a43bc52d152a091ca0387ef1b5114b653781dd0a5a26f41238da903b22a440eb8a5f10ee37746638a9a9b53103c2098984998f1a446ec452d848e07740ec8a9103ae297c3cb823b0386103c20884130a5a285c4c28a6f04b6208443b8dc1153521de1e98dc28a5b091c0ee81d70046178c16482c705924fbc2ec85e3081e104c6d4424783ba076454881d714be08ec0e185d90046178c2078413048e2a54537852d137a036450b82c70ace0f3c5e891f926861a62296c82104b61e5c2968a7f09822da2296c41108261f82200d55514fd091e123955f01b22a5c50b82ff14dd091e0ee89bd14de091c70e852b13b1091e0e1825703ae297c1fd823b048e076454885a3045e25ec45f879706062a5c9a189570d6620b45f2828b0ebe4f14ab38a4d07fe100431591c51531091e208841301d614b20eeca6f29b62a446de8a95048e2a6c2b981dd137a51c46ec4371a8e21fba123c371146a377c4ec8dbd152a0984109813d048e376c66388770fbd331e1298411082a331a43bc5d90bc621dc54b869901b20c0c4de48778046006443b869101c1376e6de8a95048e0dc451a80230032207c40d8a97153221dc39680e10d221f7a6ebd35f0f420d6c3ed4dbd86e228d46ef89d9048e376c6fe8a5f2dc64d7c5268a6f1bae36f44108de09b7b52843d085d90bc636f43ef4de18e0e1cb454c8ee71bc137f653794db1522159c41094db15221e5c0e783ad07f60dc451a8ddf13b2376c12a8e1d048e168c70093db1262248c42194151bfa1fec08d87dd137a2f940758ce714fd3876208841502f205ec6e24e018f2e073c1fd82550b46104420a87ff10024f6c4988923282a37f4421817702f6146c5464dfd8822104c07484b71bd7113c53f4ddb86e228d46ef89d929b62a4454d85691bb6297c6f58a9914de07741e989bd06062a5c9798383071629346f6c74d28c937ae6ed8a5f29b62a4454d856906e228d46ef89d904aa16e449e88d114de0f4c1cb88d29bc703fc3f04ddb9bb629ba6f0c30f0632582c5264ddba9b62a4454d856906e228d46ef89d903ba376a6efc25d02ca084a6edc9bd29b62a441238dd71bb604f4109823528ee008c00c80e083bb2a6c2ec85e303ba285c34e83e90d0647e26edc5692d3e2a342088413082a377c2608dda9bbf104420a85692d3e2a34a998a4d02f2096c40993689baf0dc451a8383072e0e2c54c8a4d0f4f1d3418c828b06f5091e1b88a3529b62a449438217042a04f40b2825f04c2276453789bd152a091c52f8dd71bbe2a6c2b483e9142e37841c1839707162a6452683190f4d378620884152d3e2a3428d87ff1ba9377e9af87a106b61f6c4128dd986062a5a6ebca3529b62a442f2840f0826370c54d96e326be293494b838b231a463c23b903a9b87103c2098dc2848f08541308a9529b62a4420784131bae091c54d8dc38ad241548e9847723c9091e6eb821504c22a54537882104be26f41b88a35042e05944ec824724fa536c5488dd91b86377617e8a169bb71e3453f4dd988261054396836115320e5c97991930a6a463a6ebc21504c22a54537882106e228d410b816513b2091c09e927d29b62a442088415079e0f4c50b8a9b1b86331e383872d15320e5c66395d31b8b2934a998a8c9b871e5c0e7841108261f7c6e0c691152e13145b4852d8fc229fa1b8c02500320cdc1b882171b8608521b8c371153614b41f28a6e8a5b179419b85d906e21cec01280191b822a54130821302e214b452292769b830dc454d94db1522103c20985692d562f448fc4dbd8fb60b94412869886e30cdc2ec85e506e21ce43ef8dbd04ba5a1a6dec3370bb217941b887390fbe009400c81712b22085a1b8c33729b62a442f28025003236f452683312a0a297c3cb831106e227640b88387042609845378a95079a234ca8592ee86e30c442938a6f0a5a2a341c283cd152a1d141b888d29b7b0cdc2f280250e9a370419987a11d060cdc012801902e236f26e1c25d02e137060128019275605c4109823307421e9a6dec74d10460cdc01287db074236f4109823322b536f611c81d72d461e9a29ec741072e553c29e87669b7724c445c97249b670fac44a4cd9912a288466c4db187a64cfa6d6c7d30f9a202a20fc3df083d36aeb758c409b531a644c24da7839216041ed80cb0079369690f8d9da1e6))) (q (ReplayFast.packedGroup 6 0x3152373c413082a362a358c41108261ac20bbcdc30f62275453689f314f6169c0bb8a770d4e2044373886d14b61e442c5867d16b612ec4c38d852ade29d47298ddc90db1b9c4ea87b114f605dc53b8dc314da27cc20984151aa2509c53946e78f6227543738a3114f627cc1f98271142505de4ea81770f6229ec4f9886d07be0fcc52d939d142521b63d8817713aa27cc5218a75049e4fbc1568a7b08261054436899d14b635449ce8a7314261e3ca05486d82ee290c6e188ae8dcf1ec44ea89f3082a104c3738d5114e6072c53d878f10da29d440983f1049e31e4537486d82ee21b4521c6b3253521b63d889d5082a104c3738d5114e627cc53d83f11b8629b4a138a768dcf1ec44ea89f314f60fc419b85d9003221b414089d502ee29ec6e18a6d14861fbc53b867d0dcd21b63d889d514b629ec4f98dc314ea22bc43649d582ee008c2f18413082a29c471a8a731aa2275453b93ef0d220b1a4eace3514e61d7c3cf8413082a15841188a6f14e2158c6a88a5b0f6227cc4ea8a75049e05dc2ec85e30d7e150c34c8933261a2fac518811b27e60b949974e3594e238d43e98e45288229da722cdc314da27544578a711c6a1f343d889f314ea15ac0bb80f30bca00942ec85e30d7e1a9c40e8699043e296c71bd42d056e4d9c08d8ca305e538d64ea8a751b8629b4717c4132aa937f604d844a93ab370c5368e0114e6113c3d889f3004a0064209841513a929c63d889f31b8629b40128019082610546fe8e0114e6113c4eaca6f0a5614744ea816d14e2051ca984e018b1a1d7a6fec7b10046103c00c84131bfa03949804dfd94ea370c53684b90f6227cc2c081771bb6296c0e4824f081e104c20a94b9260229dc06186a7103a150c10f893314e64c343cf856114de258c0fb809913a9376e07985e5004a50b415b811b05e64e64651c28b06611ec60bb94110f6129e63598bce8f6317642f187b1194605dc3d8825f04c51ec65098dc314da17642f18a7714f21a6434084132bf61ec253cca770bb2178c53d86971b8629b4509867f0826105453c83dd14b635443d8c7b114e529e60bb8dc314da008c2f18413082a479c6ed82c727e62004b1d8a789bb7370c5368413082a354453cc44f14e5292640282f4937327746a889d29253294ca998a9e91f3103c209930091eb23d4558881d156923d640b8819155d210e2098a8b155a555455947f188ea48ea3f3c4c109962a1a3e2c9eb2a6627e23afc413082a592a253c4c7097a2a12251d08b020a40220bbc1770d66376a0bbcdc314da26e42f28025082610546ed84bd094629d40bb8a5b1aa229cc227875f094e031c06489f3142609846ea81d7056e4efc3ff83c305ea0d5c14c946506611d7e6e18a6d02ee296c20a84131aa229cc22789b9097a008c00c841101c2037ca158dd5047e29bc3ff851b14e2134491c44a7882641c2249d47101bd05de2518a751372370c53684bd02ee38bc53d417782ee128c53a89b91b8629b46ed80230032104c3c8947113e6037c12580c70b160f7c3f8907510d6113c45c875f29b629ca0bbc4a314ea26e46e18a6d1bb6124c53d8e0102ed124e4dc84bd1c5d05de2b183fb1b8629b407585a70822104c20a8791092627cc0e483df0fe221ac45c892310863a1c0bb8a730ebe15843ff851b14e205ec6fe44938f22158c4168dc314da12f40758de114e629bc2278e871252248c47c8903130e129c3f394c70925128e4dc8dc314da12f42f285d9081e1044209841504b238d42b18e3714e6354452d88f51c8a29ec40987910b7624cc4b78e5909461f1453c8a6f0e661c443df847524111fc60638bb08f8b376c3278ddb11ea370c5368e5909461fc471a8563137212f412c8e4514f6204c2dd893312de24d448e8415082638dc5398d5114b61f1452494370a4629c23e2c74d0f89396671a85631372370c53684bd04b2391453d88130b7624cc4b78931082a104c71b8a731aa2296c6ed85a72ade1cfc7298a791cb229c43a28a490c9e1f1641487c50cee4f123e2c7910f8a1efc1ec87072dee28c272cce530a4629e2729c411082a1d0c3a08a492a6629c2722c415082638dc5398d5114b60fec2d58e350ac626e412c8dc314da12f46ed80eb0b4e2094734879f13e6202c0e48e4514f220646d394b914253916b7d874b149229c40be948291eb38d42b189b904b2370c53684bd01d623d43f384a711fa520247ac9b91b8629b425e8e350ac603ac12c88f51c8a125c33b8e3714e6376c2dd8931126623f498684a70fe2394c53d8e57904a4b8a729c4150826354452d8563176227ccb1d8a6f0fee4f14315864f2a7629e2722cdc314da26e407584bd04b238d42b188f51c6e29cc2078413082a030c06389f32bf658ec53d8a6f0f12204c2dd893312de124c33b93008927104c20a84930f7e38ee27c92389c6f38d42b189b904b216c46e18a6d097a376c0758533089e38dc33b88f5092e03247958a1291eb23d447c88fd126e5a542534e379b8629b42278e350ac626e412c84bd1bb6104c71b8e450b7624c471d8a13019241dc16c904e9c8b203440c93c50c9e29e271dcdc314da248c7438a5b056e0ba271bc9b904b2370c53684bd1bb6008c00c80e101be38dc9714e359b8638d45364e378ace370c536880d0fee16ec6ea893103fe296a71ac9b9097a008c00c84132aaa) (q (ReplayFast.packedGroup 6 0x2a0c20784110826501c4fd83db144e161c06593010a9e41bc2078415209a13e4829426384c6267451894b9143528c65188edb138128c61d680230bc60b2416393ee933b098c51881770ace446c49889231d0e1ac43cb85a3104a0fec08c8a7f132a39643a1899d071a1a4497983cf142928c61318177075a17942ec80230bc6177ca5c8a1d058e0bf49f789c2933b206488d8935126225dc4a286ef0d4226724e3c4d12e0124ee3a087431b891fb620784111bf9098e4e387ed1b86098a3f6c17711ea1fb449d8aa914530c0c4e049c791ea1ec413189c702ee03cc3f6893b15222a9c4fd85790972096c0e483d1212a514c4ee80c32865280620884150e821d0c71b49c782ee1ec413188f50fda24ec554817705fe504450d493b9276087e2b384b9043d24ee1fd811912524b1454a47ed8fda1a9c5578aa904b612e40e78b6884c723d41fd811914fe2a145438a830b42265426285650f2e39642da8743126a24e44a4897702ee1b14377411988262a645188ab10af2271c08c8263156a1314b6189311266248c4b78a2914d228045ad893a9453098c5188413082a354451485951d1928a61318ab5023252840bb82b705fe28a2500ca311562098c55a84c5153215e4b618931124604644e384131b0a24ee55c95fb15563a1c3d88a8884c704644e38a3115622a642bc8411082610547358a890972098c5558d511cd229a455c88132e6a24cc4b7893b13c7366c0bb493b938e046420a8263155639a455c85e50bb2178c20785df082619dc341930101b25d4a131ca31138e046412f85331276098c2ca493b8822271c7358a89146238bc5584119938e28c455884110826278c2cb8aab023239acaaa8a88823328044f18aab039624ec08c8a311562271c54c85790bca17642f185df156a23d4262803d1326053c046811b02ee4d8c17f942d2ea5278e49d8119140228c45588a990af2104c20a8d510dce070c4f188f526f200f24f1ca69127628c45588a01049e271c54c8579082239ac54484b926f2515249dc11914622ac450089c7153215e4209841502ee446c499930d1276165c6a886e714d24d8c11c9095274e4bcc4f1813d07064e6a49dca3115622a642bc8119138e178c2ec85e50bbe2804065975302ee446c499930d1262248c127875f155645d4046811b01ea2a24743948f14d104665188ab11402093c4e38a990af21044209841515721674b7a8e8d126224cc7358923261a2a2449d8aab1aa2536c534823104762ec40618118938f271c76d8ecf14622ac42638a990af209642db893312de23dc9868413082a370c0bb8a8910423b8c24b844f15563544534860b1b362804afd8ab89dc705dc4e38303156a178c2ec85e50bbe3b6cba98ee30d2209c4b0c873922493b8e4e380c71402030c0bb8303156a1acc5188ab110423b6c76785e30bb217942ef9753098e2a642bc82590b6e24cc4b78413082a2ae46cd8a691aa250ac2ca927c9db70bf40bb4ecf8bc617642f285df2ea6271c53d8ab50cee5864a5c8dc3151228c455889c7098e2a642bc82590b6e24c44918023081e00642098ecd0b2a2aac09b8e8701be37545344ecd882610542b0963f0ab13b262078415242e14149294eb9a1e613e486a4eb58822104c20a90e521d612748704aa38a0a41cc10690e494632a8c5184e9d8a4205b2551ca431d3928c674e86b11512271c25e80230032104c20a8eb5154648e42278477155628c483d4eb59d3a1ac454489c7097a008c20780190826482c2278aab1bc2280406f80c720c12a8e74e8a990bca00942ec801909f213ec295851d154613445558e011c121ccc0b690f29d3b2a642f28023081e00642098415156a3a7475a8ab9280e280475c89c71d87037c26480c7260241ec83095cd1d7b13e48414eb99d6a2ae47008aab156a2a642088413082a315454484bb089e48e4268851d15453ad655a8a990bca17642078411082610543d6867d0e661fbc75a8c55151212ec92e921d09f2494275ac5e50bb21eb43998a990fde2ad433e8a411d3a008c00c89c701be13246f0820d25a53a7655a8a990046006474688271c02501c9f28aab1402037c4e3856d018e132483e4e8d8bca17643998e8c9d23104c20a95689d1b2ad454c840f082a2ae43f785850cfa3a2692f922b09f249a2742c11b18713a0617f81769cf309549b44e7387ce5cc207ac411082603d2738c3e702ed30f640c8c3c9cdb4f3c2dc4e539ca62692732c25f01b249ca731c30314a921b620884150e8221b272fc3e50726234a5e7c0f3179d396e7338f6e9253104420a87410e8624a2520c413148126e62098415137139662088415149654cc5404e538f62275a639c7432c1631cc3b3486d8e8621b23e2c411082a1d043a187c49c8b446c0bb4e37953a54cc5284e359ffe24ca6eec39702ed36ce1f581769b0f093440f8d8698f31bc463c40f581ea12da6c5c6b10d2936161e981769277113c49d4cd9847a202a651c74d06f531e60938b79875e0c5c953933494f70c0c0bb44df8b4a168c26f4a77898e0964a444a759b663362539c0f31c6d29c608d8ca294df046c9f94a6d87fe05da52dc31906f60de43ff8b789463378406f4a138c2e4c5a4f9c78713ab1ffc3ec499d8c561b6a457c5e5004a060c1cf828b1a024e5496081c1056e3d6a436ca592a662a923d8c4110826) (ReplayFast.packedGroup 6 0x9940bb42ef871e2412132c79104b636c2040c097082210540409533154a03d45018119153607f41328aad132a26242688ab3124e2474aa786fc84cb025c54d80f5140607f42088415010254cc552811908263784b1d8dc315661ffc5458819097216d449a897702ee07fc74189e483ff096c40c8397259107f62b1852d06e1020607a809714062a6c0408ab31bc20dc404b80f5140602045598de1155a046454d8a591b862a2c4368e87124e24741774081812e03d450181fd023221b454d83fb0822104c2d0881901022ab42b28995154a099449889450d4207fc2588a8a83ff15944ca8aa504ca07fc4984081823220642d0809714b203d450181fd10da0fec20984152c7614b46e187f71002158c54584b90b6a24d44988977128a1a9c55b817701021bba177c9c706a909962dc82550a4a27920fec413082a1e243cb963b155903d607a83df0f22025c0f382650b3615442f285d90e660464011801903fa2a44177834f076e037c305955f10e22a5c4c78b5a876f104c52090750d6237aa1a7c0c3018e2904aaf89bc85df03d41ef8119101e072454a824f1a720bbc33b80c3076d07f6407840f08261054388924b24c248b43e1847709f607f44c740f5812e079c132859b0aa20fec08c886d155a1e5c2118ab3103230f41a789310d42248c7438a8b01ea21a2211ca9b155a079c0128019082a14ac0b689e5028e2ebc1aac51d1549099625b879102ee108c13280971536154408c83550dfb14ac4f245518b16161c54d44b7884604642088413082a26742a887ff100a15842ac823b0ac61bf413284b7134e399a4cec413082a1fdc2df85588aa3108c20984150aa2536c2b088010dfa158c13280f5012e04644ce89a78186290c4d3880f0c1621c44c787c316b61c4454b49a7812e0fec08c886d15162adc2d388170d4e2574986860b8c1605da4ceca412982045a37ec1e70bca176404b87330232008c20780190822104c06f8a410d621bf44de89c913761c44837935508ee120c92046fd812e290435880c70ac607242f285d9012e1ccc08c840f08264c0433b82652ac221c44c786fd1536203c6ec46fd8826103c980867708221054b3e8a8b097a41bc83d84f920c1154621182310b86008c00c81e7133a037c21185ab012e154437e8a40933b50a4211c1e7012e167476694db0ffe1e242118868925b103c209887397a2479c8eb847323f1108e2088239082a146c211853090d30994011801903ce037c1db86770392025c08c8869152a2acc4e18587101e1c446f448698392206412783251a7227221dbc09703ce16746d44097876e025c373809b12c5108e11d8422876f0edc20a80971cd2269c70089fd023227dc26387c510d227a4b8c839302ed21a60bb82fd04e2279a1dbc0970dce08ec700841108260edc3f0849f894e270c25c89ba876f04644ce809700321054734875f0ac61b9c0e18e010bca00942ec85e30bbe05dc12683d1076e04f40b9939f13860bf41388a1c876f0f44126849f0046025c00c84151cd2037c3af85630dce070c3cf8e010bca178c1db88691386369ca2989ad25025734892919690d3103c20a80c726f50ede08c85e50bb21ce41db8a3b064a26ba1dbc3932d660edc4e1449f812e1b9c0e18e0102322a544de8819064a09961e8817684c7147454041f9881e104c20a920f2442113c2688a8081cf103c2098415241e490c27d90e6812f025c1318827004600642088413280e039c2e193e5046a099406f87e103f227dc4fa89a70ada113c25e923a83f315d40fc89bd14fe031c25e907c83f305dc1e88575023217942ec85e30bbe07e41aa89db1d22275a1aac81b072e26aa073c86906aa158c1319407012e1e5c2d183fb0232104420984151b8605dc40d80e713fe2a1c0fc844f1d0e2a84ad588c70e8248d491c849f1291039e0bb88690ac6098ca0380970b521794011840f0032104c52186b32972037c98095cd1b5a039c4d382fd13cd039e1d680230bc60b1c08c81771b8617942ef824d07a207e40738759119e34841c18d0083f305dc1e8824d0232206c0e78411082a54cc2908a570806233c43888c703f23a1c0a389d690d30d542b18263280e025c54b89f70d6229fc743892d10e621a24cec81b02ed21a60bb94b92e7a285a1aac563012e04642088413102e0d5449d88690d421a9c2588a7e927704642088415127521a61fd88691b8629fa1aac119102e158c1319407012e1e5c2d183fb0822104c20a83550f8a21ac4a48869118e27d44c4878d13f121ae20884130d421a9c25889f486ab0d540bb454fa0c23af483d43558232158c1319407012e073c3cb85e50046103c00c8413049a0f441aa80df2602573407388bf119e0efc69082ad06060e0c1c68d011361039e1e88797081e105407343558822104c62a83d1049a158c04b811906aa030c305886b261a248c4658e87131234841c68e5886ab551413140e790e2231c9d38355027a13f48fb409784c6209c08c840f08262a442a78aa9280e27ec2c3899d145228c4980817701860f44126860b261a232c69080e7072e025c4ee4a318a9e2aa413184110826501c41389fb152226745148c55150612ec2f2840f082a57340bb83d123d6473c27c91f2945327ec54885e50046103c00c8413082a3b0c4e0499da7ca28a40bb454f9522098ca5c8a1b0d62)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6fc1b8c59729f60dc20dfc119102e091c1a780811d0216e4262803d0c2a16d40bb83b70b421eb434183ff037d1a0e207841523a613e48fa41bf823200f438587150e0e05dc18183f91262205c0408405081e104420a95471b821b1431689450d06064c0dd81bf01ce40147a3866100fe211c17188330f32452c22796348d07104420a85312a6609c41d546798ffe1f6a2dcc5e50bb2178c2ef8a650b723a0450e46158af215b455343b78d9e1b34340834f048e046440b80810bca17642f185df076e1c1c3b2897b127216d45328a1d0b7305dc1818ddb13850ede36786cd0d0219dc1a782470232205c01e80810bca17642f185df076e1c643b2897b127216d45328a1d0f4251e43ec43b78232205c2f285d90bc6177c3ef859702ee0c0c1b887a129f6287450285b514fa24d468e8a0a86e30204506941113650d3e1238119102e00f42f285d90826105439987ef069e35441b88595076e2acc26285b5126a25dc21186cd0ed629b44964423881e105474443b78e2232721a7c5e50bb21ccc08c8817007a0204207841314ca29ac2bf87110cfa493491992690a4216543c48ecc848f025c3f78177060617942ec8733007a04642078413048e1c4433e924d246611ac92e4247a852272204bc09702ee020418194291365025e41387a1012e091ca50859329fe0b943ee42478f4205dc04b83031c0200f42f285d9081e104c20a82472a8a27046e189bb089e12ec138920b24721ce427c9240848f1e8404b824705ca4e64011801901be1794012948f14e23b5a123c7a1012e008c207801908264c046ed80de812f209c2ec80230bc6103c00c84130d321f74980859301c900f60408a5f012e2a6c01e8a970f421794012817706060bfc4de8a73142d00f60408a5f012e2a6c3d085e50bb220940bb803d0d2244943ee87070e7207742b181191036020452f87a11276164c53e8a95149a446c1c6965083bb2094011840f0032104c98080df02361b7a01ec11902ee206c20a84130102297c6a88a91142e07744fb81cb0aea0f9c06582fd007a05244de929b1529077650b8177012e2a6c0408a5f127604640eb950503ba0c3c2b185930d662a5488d893511660bf44de8c3905060a2c52680f5871a0dba04bc177082a104c0408a5f1aa22a4407a8119101e17942ec87ad0e66025c123834f0d6229fc2278a43137a12f417e8a17247e0b9c08c8413082a020452f8d51152203d440785e50bb21eb43998097048e0d3c3588a7f089e27dc52189bd097a49045228261277e05944ec8ddd06ba46b21a7c9f70f5a103c20987ef14822a5c0bb8303137a036450b83e923ae47c423591e6848f03d40408a5f0232203c2f285d90f5a1ccc04b8415082635445488573004600640f3859b069e0edc06f955f152e361c0bb40f58102297c08c880f0bca17643d68733012e10542098d51152215cc54a8595048e30f4499896f1b6653c204bc4150826354454885730f5a103c33b8097152a16544c282470186072c6d9803c812f19f454b86770f5a10542098d510046103c00c9301012e079c2cd955f01bd025e20a84131aa22a4433e8a970d6229fc2278677081e1a0c9808a1713ee03644de84bd24821ee48f040818102108c2dc80970cee19f454b882d25c5025e040842301ea16e408c880f012e27dc6f08a910ae617642f186150cf21a54358817726e629fa33cc40f1b0a475a30ac9f71bc22a442b987910c2a5054491898713c518564fb8de1152211ac2278a7f0d621fbc6c291f08b73108c49d80f50232020440785e50bb2025c3998a950afe16e438787090f861a842bf85a113ee26843c883fb080a104420984150cf21ee42408475091e5cd4498824723c6476c8278923128a0834a0a8615218e53d42e847c3812e17942ec87330102046440784230b722a542bf840f08261f0c3dc91cd08de473a3e1ca950d4305dc305cd9b2606446a2dcca950b72103c6c291d88b731e4420985211b0a47a2290c57f08d611d421bce352e69108e08c80810b0a108c21b817704ca24a440782652e76222452944b7a0624e2490a847d20d510de08c809701ea020421184b71bc217942ec87330a4210dc0bb45218b0a1c444078791081e104420984150e821d0c5008a4f039e1f0c9aa878d1cb110de2c28711101e5cec4c6897703a20e346b58a510a4210dc52744b78b0a203c3e289eb115a05da211c0810b0a046438885e50bb2025c3998025081e006420a860b084614b49c3816d0a5612da211c4230c16104420a95330102161408c880f0f2203d41fd88691bc227e42d285b9128a1a842df886b287e27fa434c60b08221054a9980810b0a0464388880f012e00942ce8ecd0a62060c0bb82652e762a7c4c689772a5a0e0c968809d1d3d108e3058081023203d43e28de1084624a23e1c4130dfa4ffc4918987248212043df46fd8bb2178c227847508d639646c5925c8c1702042c281190e2217942ec80970e66103c209860b249648b423592568c17104420a95330102046438885e50bb2025c399840f0b3616543058a41041a36148fb460b8d62182c54e81771486270494e8a3905fa09c450d45b9901e16e2305c5850e22203c21b8a811d0e248c2dcc9870b7110de2c28791081e104c20a84d1086e489c923892308ea261c3df45b9ae7605da25bc0f5023202044fe89f70847) (q (ReplayFast.packedGroup 6 0x1a44ae68a1503ef032c1a741bf94c6113c52e41378132008c00c80972abe00f4a3880df037e1ac443b8137089e13441314137812e104c20781370d22270450d80c71ce2415204cc097007a158c2c38876803f00f400f85630c2a1d7c0fe401f807a020408c8413082a02646a88a65103216d4499930d043a39a437389ed0386093c00f847703ee07ec4c989d309f614142928a6114da54e200fc415082635440408e6913da093c37381c30f3e046440c85b5126623dc98685ab003e025c01e808113da44943838691104a046435993c5101618ac39f9392803f10542098d5113da007c2078019141a54dc51380cb2056126416981fa843b04640408415082602646a88a65103200f42f285d9081e1ccc7668a6b0f121c44290921e8133025c3588098821b1e848924099876e025c01e8081023217942ec8405103216d449a891d12ee026452e8a83021a165c2ca81770f420874383873914fa292c115c743071a1d9a10ec7a104ba075c0118019224a087438c8a3302ca29f41078a4b01c21d0c4e380f3256e2a0210ec4150a4a2a042689252821b046440c803d0bca1764207810d0e662a2c388878f0a4248b2086c08114ba025c2f285d90f42209408687390fb5043641287a102ee1f743488a151ce627d40eb8dde8133046440c85b5126a25dc1db80970102113c5008a6301322944086821d13f608ac3d088250fb61c1c3b3838d02ed08ae08c8a01007a2ab436c8176843b0204531803d04560462086ca510102298c08c8a01103200f42f28025081e10542cb85952a0a05dc198838d02ca1d9c38383a516990266040844f14c60edc01e8119043a0264086859708461652086c119103216d449b885513823b6c50d80eb04b202045318097007a17942ec8023081e0064209822b13f6037c0638137021a4194348807309f21ccc251422b9402075c6ef822a81330204531803d023217942ec809908461ccc2ca8aad0e22495a04cc119140200f420784110b2e27ec04c844b243218ac27c939288471e845008a7d045705dc2118a38843b113c20883b7012e103c10e89c10132194c225421d889e104420a9533153a046440c85b5126a2474500850b126e21541db8097081e3b6c50d821d018611f423b81bf1e56489210ec21d0456043403988ae876f025c04086b1076e275c22789b8876f046404b86b1080a00f41db8541089e564c72c454188221054a928a50880b2a9c2278a84876f04641c78743012e1afc01e8081081e104420a88190b6a544cb958935028622cc4bb8c732d361d9c45185ed09fa14144a695eb2409025e01e80810232104c20a809714ce3544554840511ea2abc1db95ab0ada103c2088413082a1e3454384b9089e482c2da938f0a810ede04b8405155e1054209808114ce35445548411076e2a843c68a8709725ba22a0c411082a54cc52a87430a4a27840bc838f2e5e1d9a1dbc119007a025c0408a67082a104c6a88aa90ada0edc2028aaf0a82103c2a89221241a485c91385950faa11bc9124551823200f404b808114ce10542098d51155215b41db8405155e15043a081d70bca176429c87390e664d7cb718e292a0229540be817726220e3485e45418e8210542098d5115521c4438c8ab7147a1e8453e8a55138e24644988e448a73104c20a924708d6494a202c3b7082a104c040809714ce354401e81190bca176420784052b56501c3998ab70fde1c4493292530902489a202c097080a14e45434405812e1054209808114ce3544554844f080a0edc01e8097082a104c0408a671aa22aa42b681190bca17642079243241a164c91c8733156e1fbc240871124990ede01e8097082a104c0408a671aa22aa42b6811913fe072c1db8aaf0aa22a1c227851d2b562a842a08927123a14acaa789e08aa3025c20a84130102299c6a887b113fe008c20780190826105406f89c5018e14e4ad5906320e611ac83d45398822104c20a878c880b1474ad543b7812e1054209808114ce35442d88597082a104c6a88aa91b865554543437188ee487a1a7c40f082a153a0fec5510b0a07f45014247a50a41120dfc40f08261054921922108ee421207ac52b02d9025e01e8081023217942ec840f0826105407a87410e8606fc6a88a01012e1ccc3f7886d0e2219f492686fd2465025e08c80f5082a104c04087410e8606fc6a88a010fd61cfc20880970b723a041238a0b149e146c11c94a8848f046440b84c5007a15e42da893111fa104420a953314f626fc3d881771cb2096c227940316d106fe208841514c254cc52340f58102104c20a8247069e16e426280f51aa239a437381c3037e28bc0408e8104e228320dfc08113da00f408c85e5004a176400c83370e32053c9d0971906721ce40b98333216503d608c8817048e0d3c0408e810b72131401e86150b6a24d44bb8177060622cc1db85d90bc606fc5068699029226b42028c390b2e0a0c145950514160c3c07a41bf848e0d3c04085b91d02046440b84c5007a18542da893512ee05dc18183b7037e05dc01e861502320dc4202442387265c62202c42323f21c1c1ff8766837f046440b8247069e020474085b9098a00f430a85b5126a25dc0bb830307f224c42d087ad080a104c20a81bf0eca1d9c31786c50c5a0ffc4a2837123ea479429c86ed0cc2268c4a141bf848e0d3c74081770606) (ReplayFast.packedGroup 6 0x27344ef81fb2d8624cc9868a7b03ee26920fec099081e1044a9781fd296906a600f852902320cdc0868099003e009400c841503522a7c553852f152a05c44ef814d09a242f487587850da243da0d4c1dd0ac6046419b810d0132007c2f280250bb2178c20785df0032104420a852f02e207ec0fe844b00e606a453d89d913b6277472984d11d6a46cc3bf8ec883fb195400f41fb821a104420984bf0996394c0fe81fb137a315453f41fd95021ec44df41fb821a207404c825502f60534b3341dd8232077420a84130ab21fdca6d82310b861d7c29684111a2a354419b810d0bca00942ec801902e61cec0fd81fd097e29fc4fa8dfb151507f62f283370bb21cec00c802502e62a545598dfb13f907ee2f283370bb21cec04c817714424c9c8f98a950e362aca0eec337003e179401285d90bc6177c00c81fb0a5214bc0b881fd03ba2a7c54689db153a15940a690ec83fb043426484c51385077600c8025066e007c29781710a520264207841103ba2a544ec8a910ace06a48da807327090776086809903fa134455389dd103a07720fec40f082a485c927850121d507ee00f852f0822104c62a83370132007c012840f003210540b8852903f6026c225877d0f0a2d320fdc413152a100454841f793b227744dc81f71396093c5f541f793b20cdc08686bf0bca17642078413082a0364734873b0fde279438d84b683bb05ec0a68e788353043440e809928ba06a40a68e1c821b007caef801f0a5e14a454b8aaf13c207740bb89c5021a295408c8aa102fa026417e88211b86288c3f381f71cf107760ee801e821b007c1d0810c83f30f34a24410d803e04340eec6550fd9043608681dd13c2104420a9533154205ec0bb801f013227140fc80730a522abc410945d1b861f9a0fcc411003e103c32a844a83ef05341388a3c83bb37b400f41bf8e8a271a04cc099003e17942ec85e30bbe07740bb809b0caa04340df89e105fe27341388845139e0e144e841dd803e14bc04c89a5003e29ecaef89e0826f0f4c6dd410d8a5e007a04cc01f0a520262073c8290ca21e1a04cc137037e07740738099021a2952073c10d14a502660ee811901ce1ec40fb825501ce1ec404c81770716291c5258a4d14b20f4c3c884bf212a15eca04867f13d6504450541f784aa026420a81770716291c5258a4f149a12fc3ae909514a239a44f541dd803e195409b8845003d06fe00f840f0822331a09bc09b01cd0466291801e81eb208ca6740e781ce02641c180f5003e04344d881772bbe398a086c38b02ed03d600f85e5004a0a2c13883331945039e04c80230bc60b1c1c181771a020e2c4d882fd141502660bb838b0722026451680e714aa09c417f8a0a81cf577c00f40998706007c3d383830bb2006468082b70501025e3a6837e810313442858223264900f63a182ee803f020408c85e5004a176420780190822104c20a803d012e007c35880990e66039c07a8d511bc229ac52e871126aa11ac29c852b09f605b487440f5807a025c00f85e50bb2026439981fd01ce03d408c8413082a166c0868137090606fc92381f720f106fe209841509f22a8a09bc40f0826105490692150e222ab42688354821b026401e8097003e17942ec87330d6204642f1840f08d611bc23881dd0e2248cc83582e70d3903d6011840f0032104c99e81372abe51c423580df20c9039e01e809903fa17942ec8733012e007c35880810232103c209841501ea35442ca8843026e1c44235922c8133025c00f86b10102104c20a88250132039c07a8d510b2e127c12f82a281eb299425c8a5c81cf026400f803d0bca103c209841501ce03d4241810d2b2e41ccae684f920f1043600f80f5090200f407394071c02026404b808100460064209841501ca04343488a63248a134428e8a6081eb007ca0380970046103c00c841301ea565c52180de81eb104c20780e7082a4834a038099007a179401280192b9a485427e80f521a5039e00f94071c02026404b86b1007a02042f28025081e00642088413082a11ac23881bf021a565c82e90632b9a12748358a8309fa134480a8e9d1501026604c801f012e008c207801908264cf407394072abe037c83a846b20c9039e3af801f081e104c99e8099012e2094358803d0102129c10e84b914ba2a0c4dd80e708d611bc83281f9245614943488a2703ae097c1de8dd71791039e3af8097003e1ac410e84b91506020452e8099007a00942ec80190826105492180e7026e1344a8081fb1501087604b86b10ebe026401e8081004a176400c8a65154e2a142028e9101ce04dc54f950103f71494a82816c813300f42b185790ada02643af8aa683ef13ec10690e8826f103c2098415241e490c27c924a803f007c01e85e50bb2103c2098415241648e409b84fb2482438c1b18738826f103c20984151c76482a00fc03d010204642f280250bb2103c00c8413082a007c09b8d511c0237843998a6b0e22487c92984fb01ea43ca09bc01f012e1ac401e81190bca176409b873303ba1c440fb8023003207ecaaf849283f7103c20a859b041a36920fbc40f06e20d3a0eecaad089e2a2a09bc081012e007c35881bf007a179409b8593021a23e40fd86912b9a113c4fd81f7143504362c980970bca1764011801901ca1a4408681dd0e7107ee04b86b10b2627d401e85e511f2))) (q (ReplayFast.packedGroup 6 0xb44b5437f9a9a18ac0038d5d00fa14341bf855480fb08dc12081c1009e59bc2d485ad006a17bc03e8e2109f61b94298407d806a08dc12081c1009e16a42d680a90a621d6c9a48951109e236c03e8983033e13ec777437386e6179a47cc5f511f1201e2ee87389007516c50946e58eb6319420c437f80b6385211ecd4d124e2024121823d1df23b841a58007065f0a7417c423d924e24dc76286f9066e201c12086e52c260a0c1bf8331002e0cbc3038281100608f41e496a705c60b847748ef708fa38e2372c6e50bf2249c49b89051d8924de19b893b067e249c1a08943126e001c28685550efa1114ac38ee51dee120477649439d26250c6ae493b924e24ec1a18ee11e260a94708802d054e015cb0982a51c2201443bf936b032625ae504807c92870a9c77c493b924e3b8449bc2a7000d24b656083851589249e4938929853a25aa493c00706920d1449396131e25249e0038349124e0d147894927800e0cec1a283370c0e0a0c1c189271d8e181c403824106fe2024401823d0df25b24198832f002e0f2414082bf0f8607c6155844103e1249e39c86f91d8d24163be950091f30d0c88f4155806a0552463c3432cb51b9612082370efa4dac22481c08c4b1b9437486eb0c4a3b52457c25b0e821f9a456c5e10bae1a62286c50d115a11b42398f1f115e1434456847b08da52fc728450dacbe1432456c8c7115a3d3c24394bf1c9523d630086988153014402980a8918f3c6c23f8f4e9183004cafc48af8a1a22b6456848508f23d3a456cf5f08da3dca286c5ab0b5e4c54286848509223942286ce61090e3dca1b6c74529aa221428686f106da5932451c28b063a09dc13c818711131b143d84081931e231c4c6891d010122163a2970090f316c4a02472f8afe5b3a393c72f0e4e179a0adc15b0ca231a435448778dd617c43dc865d0e4625a444588a1001921b6265853a90d72f8c1d548698bf21cea034c06d00d11eae0f187ab2aae13b41e348558afe150a428c25d26ea083a07ec0fd004d210e06d80d30c5d20fe029810b249257c2215c87908551fbe3cf87d88fdb20143fd87868c774b9450946398da2042c03f885112a6171631d85c50c71187e30f96548a7b134429e41fb83f606fa3f3c3931abd006600c8d268f8b00646b847c38032356a3d8c01929b91e9e00c8bdc8c9700643254185803206123d1c0190f4506f600c81bc8daf006436b408f8032023a3ccc0192c491e3600c94a48c830064320478b80325a623c2c0192d411d7e00c96bc8ebb0064b2747498032511239ec0192e1118fe00c863e8e2f0064a1e471580324f7a387c019288d1c2e00c94aa8e1300645d146fd803227ba377c019136903b600c80ec8c33006430c46ed80321cf2373c0191d6d1b7e00c94668db3006497846c580324d12358c01929291ab600c93b48d53006435646a180324d1a34fc0192651086600c82188d070064985467f80324a82330c019253d18be00c869e8107006404140278032009a2f3c0190bcd185e3718bdb2b425b4a30ac47d091e445a305c1210dd6578a2f2c8010dc1178e40a860a8927093c24945df902a366a2ecc0fb1455104e40d84128513096c1444187830e1e2a014c0291cf916e60148f1c8b6b00a470d459b80523db22b6c0291ed115660148ea48aa300a4768454180523baa29fc0291d7d14e60148e4e8a5b00a47b8452180523d32278c0291ec912fe0148f74896f00a479d44a780324eb224fc3fd2961126612c8f428927204c69c445184922e2a211c3890e2d105620b91a088270e5c41f4411872a321a207c391194d1016124960088031694a6f43bd902a5cea1dbc3972b810dc616595f484db09b475d43558ad223021a7c7511d650c4e1e692f685df0e2c9fa42a390361bba135cce72631098e0bd93368453209ca48422380523c1210ec8130b7907f63c88573089e50520fdc229131107e600c8c4a839b350c76b41a18d7a14fa0ccc6eb0c2e17d4017840700a209ac19e83691426221c44292af11ce213c453893f2772572403d84f106261aa422884bd01d606840cc81cd1c4907de3b8877b101507c63a4862883bb08d411d821282ef3ef47ea86f1200d04661ef8ce8821b41448f681f1219102662b0855b0f3e1672012c02507ca0f8c622402599f20fac6084023899212ec563401f8bee1a5200cc0250032043404c801f023214bc0bb881f03ee008c4e78a37146a28140ee817b27a250444f44023813207dc0bb810d0606207c012801f0a5e14a408c85e50bb2008c2f1840f0bbe104c20a82711432273450b89ad02f61ec49e88a1513ce12fc12f8e79015604f49f983a7058e3f446a894d70e5a16520fbc025003e14a400c85e50bb2178c2ef8a1d04e228ea0eec019021a0c0c4d741a98bea1062012ce81021900660bb801905fe043200cc337003e009400c811903ba158c294852f02e207dc0d48a9f151a07ec0a6821c835307dc00c801f03ba06a42978025066e05c429484150826354404c840f082205ec0fe8a65152a053410e8223169a1e14225807302ee043404c881f03f1088e0868099003e17942ec877f0efa1cec3ea90bf0d96430210ec099003e103c20a90eb21761dfc75c41fd83ee007c08c81dd0a5e158c08681fb03fa4f3cb6141f7803e04640ee81a90a5e14a42f285330ac604342ec85e30bbe) (q (ReplayFast.packedGroup 6 0x27bc00884a505da0a2c14c89ed00960a6c4e9830d0dba03164f682c905fe031416d8feb020a14bc75140c5ae260314b3a86070a5e31fc39c86f726f503164d580c4861b0c349e29567104a1cdc166c2d705b224348478347011903162978c5c80230b2402586030502005cb30829b0532274c147828b018a1acc423888100220b34259869d1376032475144b38bc219ac33387c50662278c7e183c5124e449c08284b280230a2c14782c92cc2180c14d829913de274c14180112026067c4df82c92cc2404c3018281002e178433586670f8a0cc41e28927206a0cec25982fd172d2206164804b2e260a644f78980908f031414782c90096180cb30829b053227bc16582d7108e0ffc626869d0bc219ac3e2900f1f46249c0cf8af0908f180c4f782c913ce18e633589be818b0b24301829913de18e442382c9051e0a644e0828b00965984301829b13de274c17f89270a5e0bdc3e28c5d1d4616cc4dc89ab05fa031444094e4930340ec8c684832321211e14582c90096180c14c89ef13a60c3431cd64913cd0c3617f83ff0a5e3a8c18096a912d5012e02586dd13de012c14c89ed05160a6c4e982830619166603589f90e290c3618689ff05b63fac8f8810524ea032c573430d85b20b5c1ff908d1f6a2714840404b861a0a34145828f04ee09e414d829913de274c14182c9137e178433586650f8a279c11a80f70dfa16644fa8b230dc2012c16681051f8516665b189fc861b27bc4e9828f04f20a6416489bf0bc219ac3e289e70476275c6268598809709e40ad86dd0d7e0cdc82b801120a2042c59181930c7201fc4d5884710960d6402588a1113640d48298981071a0c322ccc2c904f2056c0a486e105360b2c16b83ff138e16647d1810b20591666146828f105a1fdc13c815b0dba0b2417589cd00d602fc05d94d316f6309c61584c12dfa012c4e48561185e166483e49cd93f61c524e3c9cd138d243616c82d7121927fe82b905120b2004436689c502162c841c6838b0c7127b64f682d905ae41224d5c9ab20ad27f6225852304d5275e16582d707fe40bc81686d113ad279e4f382cb05ae409a4fdce8b13f3076c16142ff975227dc17f830116360e1c58449f793ee0bfcb7949f7958a0c045de49f592860c0459149ef8592274c02089db19f527b681d82db233127ae58182db1f3d27a6008819f2025279e81d82cd2259279628989de93c73f0c0cf909a93c3143c4efc0990b2d274e14e89d293af275c61949dd90461f624edc27b02921b14634933293af0fcc1ed8f411b2d274e4e9829b022d274e14d82c91e96275cb89860913a64fcc4ecc14918d21b12161c2c306e5275e164844b0c4e275c9f9826b0a4605224ebcf4b13a70b24020954286e709e41b949d18ffe1fdc3c349cf8416081402749c993920fa41f38c44939b0fa457549cb887e54424e4cd7b07e630b24e3cadf07e62d024e2c6d102162cf24e1c50f275d270640287fb04f605243328b870f861e1a4dfc699189a1a724d8c9b106023e0a4dec5ff1efd26ee3c280a093731f3c2aa49b5808603824d9c43f096126c62f7887e935f148c21c49ad80a2184caf749ab8ec2416a4d3c42101c126963c6804e934704b4013414f9346269455f814f157526960a3814d15b1268e5648b0d028a2b824d0d3b718ae316c4cec38d011926665798aef071a2c024cac62f0a3526260de855c92d70bf41808ce49287305c60e8bc4927f35b41c58d2a9277195c49f41df83be24de0ed8026925709e4138869c92530f9c6744927846a513a482c3a11a0123a60af8167094d21e6079804e87370e6c74f406b8582077ca3a82f680cf01ac033804e90170b84b4848098bda4a922cfc4bb0b3d1ff62fa93cc8eeb0d0c77e475d8a0a24ac99881a88e1300840b846e58dca1c2487c84ff21ad1c2627984f521bd1b9687a90fc8db31e843ed46b187321c22034c46508c619bc2ae4007800e01a230fc0070c3d07de00381f68d3f001c6c14625800e36b2310c00711d116be00387748367001c0d941e1800e07820d5c007035516b6003945e8b57001c3ae4421800e10822d4c0072dad155600396cc8a1b001cb7d449d800e391a1bfc0071c61091600392de8487001c36c4133800e04ca120c0070d61017e003805e847b001c9d84237800e2662054c0070c410286003869e80fb001c965405b800e4ae202bc0071015013e00382448023407c14d8fa6800f24a400380a9006a004428685550b5216ac02784811252015c2f78483083211acb3885050b2a02847af87d51ec5013e49488d7129a00440548057009e17bcaf64011815208f402d875b00223d9cb3796692d163ddc03e8e7e8023016c3ad80110892015c02780a92692254400388db09f63a5a02dc0a90022112402b85ef0b5216b46408e7f2c82016a054c0a9088e00420cbc879184502a60cb801108823c5c78f80a91e3612742d485af048208dc6d742419e3e00442208f1701523c6c24e81970b5e131c262809b168d08de368844900ad065e00888090ffa5302054cf1f2cbe028479884891c8501f63128d4480b708f48d38f672cde5a2c7bb88f91da50046404824300220cbc6ae40119a9a090411b81c1002219549b54011802235340cb4011802224a402b40119a9a18ac0038d5d00fa14342aa801100b63b92008c37f0c56001c0cf80110152) (ReplayFast.packedGroup 6 0x20a437080ab802202aa516c3eb264d28ae41480110c9e1d9e05586e086df1d0c459897706de0d043b34a2987be31f2513c5552b11288e37b817494430f44b044a1d87d62fd250dd52b034928661f283e31815285e8f89051091e473a50ac48109124132506cc5b18ce5bac5fa4a0b8bda26b2504d219267a41921f3c1bd0ab503561f68c0f07d23062067c0cf01aa28221e7c3cf07ce3032504c67f004e013c09a8380803320a462480190bfe1e1a4edd4012642276a236c48708da11fc82f4a058896187c10d45178b06145a501d5af236a120c82243b782f60eda500cfed1fca3ee47a98fca93ff174c2ee87329253120423791cc87bb446423a9120873b0e744948c1f07ba30da4fec2d320550b5616a82dd05a640b216ad05105aa44d24fdc4652601186e30d875893f306d45ca4929879e0fa4614439d87ce0fcc1ed8d4a85270a4c1ce43ef87e624a21f6c3e107da0fbc61b439d8d0e1a34341839c93ef05e4ad1953e93eb17dc34e49ef81760b1a042c085285d27b62fe949893d730d46078389183527a634f86988d631d5c35847a98f4a1ea432549e788d641d24f1c69f0d2d1cd62ff87350d2d276e00384388bcb1fdc2f249d9adfe2df45ea49d7846a23a495d439d908e015a07ac74d073a03d2286c8230a19274e1758380939b1acc414878500ad272604e89c0938f140437249c58dca14149c349c1874a0b624dfc6670f4a179a3a9c7210ea6179a4d8cb09157e0e2c58249ab95c22cd45a896eb16ad267e5ab8b0d16aa2c7422c8b2893030954562482d905a1b824b5c0411f35243627d8505210d226680a901d09f24062440d5112d49211e3aa87510bcd1e0e26287828cdf19bc02b4783898e55723bbc0432a851bf62828503245518e63ac80568b33311c17a44b38cd6179a252c4c516250dce09d84a6861b2264b6543018eee1e0c02b42db82960be216cc235047e23a40e042d782362e1a166cc3307b6351a165c25d041d0b16b40815884f71a743cd85e682cb1e143c34149835a06dc027404badfa4102008c2cb0292012c0b28011059209ec2fe82a90ca61954a4c82db10a20b5c4b589ec84f70b2c0a4804b02ca004416482ab059a00ec04d809d094a27b414085d504f60b12165c01102ca052416493331c2e026c020956c8293012c00882c904ee0b2c180865502920b62180c2cb04ee09e402580110592276416cc2d902c21ec2166c30d05f2255c16642cb84ee0044164956d059600441648880859709dc00881650556026c164956c80171d842f6800a82cb012c00882c9054e0a9418097130596059416bc603061a0be44ab814a85970b241809713054a0a9c00880412666564413d82d705950c0600882c9074e052417a82c9074e05241ae82770096004416b82d885b750047b742d985f21ec411a952685af30e47cd42cf8896143c298416580220b5c42381650b320b6c8fe89b123ad0b2e00882cb09660dcc18089b1226e0b3c8fe42cb85960b6488391531f8e26c48a4404b80220b2402585fd05520a9c32986450caa0524486863905f20bd411a823f0dfa52640e0896b2c9227b24b5c9f705923174778839512d51bf6164814905f203ec17a80b7046a09dc37e8715139a061c4fa89ec921b0b240258011110319546be43739fd60b3c7e14301a2660b3c8eb40dd87921ea41b9404b80220b2402580dd060200ec152809d05021754301827b2e4e12944f682c5858a0be43d8823f016e504c163430181ba012c18082c92e260044a6c8639094a1b8c16b89ea908f3fac16d8fa68f031b8c9804639808249b22ccd05713624132180c60305920044180899f115a1a82180c2c90c0618e20e6c84720a1037602580dd03990b5e16c82d71f6a423481289b120d1073604d82c92e26004461c80f3100209ec36289db05025264a008015039a51641e386f9060227aa06ec09b0096564408b404b809600442cc82ab01360b2406e84a50d775364371862196c64c022ccc04b0dba0044025835d06be0a942cc827705920e9c0a482f50f020c0462e83a513ee0e641c18c7b18fe188417e884719ae30ca310d2791bea2c8459e8e7715cd0c0616c82d7211a423c8128fb5203617b4b1b8051005a21fc44383012ce5166616483a70292004461c44b3a20a0b3c8894165a03e0b6c889404b8022012c4cf801100960b2433582770d661ec4b70831f02c90bfe9cc88371255059613b899f12ae1ec4623823b13f24d7caed404b84ee00441648165059a0be43d8823b05ea012c623831f26bd0b3635d89c081bb4e5c06e416580220b241d3835102920be417a823b188e4d7c02540c58eb21a7a008c29d13de0a6425989ed094a004414d89d305160bb40b280c510a20b1617f956717290316164816513de12cc14582990536274cb3a86dd13da031417f852f059905960b284b30db9059613b828d13de0a6425989ed00220a6c4e9828302ca1b5c12e89f7058a27a416d90cf033e3faa162c2d905ae406c0cf8fb482cb0b244f784b3094a0a3c175828d0b324d3c00882770f1a09e4145829913da274cb3a816506ae05844fa87150a460b1431087850bce08243c387f70e0a157c27544b3802227bc14784b3189a27bc008828f0c060b241868e330f89211e08481051fcd12ce30182c9061a22b43e2430d847608d4107875f2cc1012e30185b28023)))) (q (q (ReplayFast.packedGroup 6 0x2b841e88b289903101c206921698f31c04a8a4c758cfe0e02639c5a926c131968b59145244231e49074c6199f215a46794c59ac6635ec1e68d568acb15942bd8d0898af1fe43a946ffacae1c0c37f45878af2161c60946ff878a0f0c37f9676977f2efc8654a03898a5caa3d2c7a507861b1450145e9802617a262ac7032cae266a629c7031c1a266a597d14122d2482c63c92168ea71ffc4028752894b12946ac4ae9965e0f445744c4d8dbe4d92625c207134d3116931922321ee13e486d4c3d8f46158260ecc1d10a10cf661e833d07260e14697490dab6a293244cc90d113130f619e8d1b071235e2486c90d2aa241aa61bc15d02c6080c2538148986b144402b4baf80a2184c5d74c3195fa031c6024c2f815e052219ec08d19ba0e34665433b86760d2419e90a88677434419d916698571a0c3ec41cd839a04240858fa69853211ca074c23836e06b42104c1f98de32b41c68c8c983b036c0698c1b8cc24d925ebcbd7176e0e4c5cc492d925a26c260ccc2d1ae615dc6bd4b938906494427d90f093532e4c4d48c98982f2dcc1c58bf6981b303455e47bd8f7a47243dd91c0971b2e34649838b18e93036af38af297db473c8f0847523e12fa673d853097c7194c1554bdd8bd621fa5e8c20d28612b7e74c934d15bd1e2e2bf878a974702e42334b9b97362f445d18bba97a30e541c88d90892312445e8848d091e47025e8d049091641125e4c2172cea1f7a5e2c3410696429a5cdc08d19c60e5c5cd4ba387262fb2526cbc51746122c52646298ffe18a25e2d1a5238211cc8d84bb184962b3a3b2c9750ec92ebe9ac86349757036c06987489747468c23c919c9717108406f4491a34a468c248903c96fb155435c4b698d661ec2599ca51234a56dc8cf4a71819603245704a59841a038a11bc03f0166198411b4a4186fe179a17dc6bd01fe0bea3acc0570c3e1d621bdc84706f5280e11d82fa93232904501919e894b132425243c7878a0f1c16089369317120c8eb4025804a296466e453b8a76323a23dc99114e235ec1ef8d40877b16141de431593160c5423d4ac189924afa4c8ca7107d60f446ab47678ece131c25c8b328ecf33f459d447b932248ac244906488db11b43b38ac108f52d0e25d84c916852d1e15d8846963b12ec6cf4b0b898a12ec6764471a02611c48634583a49e453c91d8c7922f504d633785e7086204d2032ccdd19a633e467a8c1114ea1e442c1806496072c0c83281f320292c0e0fa81ef21b12bc635e8c8a95d7590c95e4ac1891a55aa55cc2391c912ade95e93ae956b06f42b04ab385c23b5a558c0ab18712abe05582f6955b00d49e54aab897232824f4c62f0882146a166cc25059a547a4e2c9e90d351b9602d817089ef2714372850309ed2aa641588270e6d2a3644d8304848f4a141238a8d08e640fa09ac66f08c104c609a8131009d2a9e3378466954b2df475c90ea9517208c3c34a6ba9d22a2c5354aa388825442337c66d0cdd2a861948380953f151c275447ba0c211ec9054a9d953a132425d8b0a953b2c5425e8cee953757f4b8584a49533342c25c8cee952f2eac69a4a95872e32fa548d6490d412a36942903c82cb1a4c0b246158c2a4082545d4e91b4614049334a8990461f6a543d1ed20fa07bc8764a85aa221e02541cbc72c852a0605593f294ff046c3124a458576291253dd5110dc529ce3b8877b0d3e34d2538cc21188a0f4c61644b581da12d2536c6c505f129ae9188503245127a62ff87cf13d129862e98f32948b0a5c2f3496b908e1d22451c5e117d114f640d853c90ef0e6445147a7868221da040c56f01010f2e40783ca8b5709742d543ed849229821e7c3cf18b104961f68124879f0f841e742d78d5e0b5a3aec0350eb908ae40d822a8bab17543d348c78a0a231a182c01106090c2e008830a860f004418347a58f4a291209fc2e1027d0e6e170896a80d703dc035418383060e6a534c8192719299e26193ea8bb306042ec4a65812a022c01343cb871e0f2a531c8172a8d29860bd92da94bf0044b1746a98d1e1c5c3548628947b548451e8c3e94a329442408d6694a346c423591b8948f29445234a5da33e42ec28291ba946b1be451a43f194ba0fc41f283eb1825271e33f837c8ecf11b491d907d08ee4862236c46d0ecd256e4ad868489ef13dc4e3922694a3294423f848523490fc667183f1186129766298d9307c6343a52ccd7b07e230b20c6c80f0319295e9b0856094ab0e546bc4a5387260e445eb4a51a372467c24591b49483280c52084872079293e173941e949b11d48d74a4ba3324644240918c948f47048d184812369291619083c4948720a43c34a419406468a51ec5870b16373a51dc31f07850196126881500c91fbe3ef87ef0b2d28261eb8d168d5f5074357941f05ca4fba08cc11919a10c4e1898d3e93cf279c7d684751f69279e24784771ff927169c389c5274a1b923c5c8131c6a16ea3b3ca09267a279a357c6530d5d1c86b8e8b91197e325a370c68d104a1ab434187208d5f28ec00888250ecd194632888250dba1b84357878a9477194c36e8d690d3a180c36e4a39a97a0aaa149c82505251d4e3a98056941b04945064a1dabf632e250ccc67143a316a092ca19024a3262249c3df092528365068c60946f20943ee4a358dee04ea519c7b9200528c62378fee945f) (q (ReplayFast.packedGroup 6 0x2a1a0b3c3ef1419052e667814f15be42d2098c10b02123ec2062c12d252a31e41964089818a149429582db011222b404e813102ce057c30196490b2504c61d2869b14c222b41b293750c06465c5b184ed2c921a0c33485610262038c2ed413190a2060c19a40c582620b6c0448a61115a1a6c0a588270a3a180ca86919706ba03143018378829704c416d8089232e19a413b96b50296038c2368ca50b2e17a40de80988297465c33486032c920d7413b950d2d6a0cdc34d88ad02c257ec2988b4926da06d407e814b09ea00442c1886f165e11cc8d6414b841a052c3f0c01110dd1e0e5fd8c0706062b5a28cc0c715ed013e28c804e87ab0f5457b4335ac36038ca50833489b72bac67342fb95d60bea1eacc8d060632aa198c0ab05e904c60988089115a0f5218dcafd197a0c0c64941318112180cb2488ad02620a743504269805a136c282931d035104c65b180890c065924456813105361a820a5d1ad233e11dc820413185b609dc04486030d3219a4530869b0d06052c1b288ad066204c4413851d089637bc5a4831b0eb104c607182770c061a643348a61115a09a4098844b1bde10d42878d670bb7165c2364131969203fc09843318112298434d86030d062b74044869b05b6180cb2494a102960d944568be9066a586c10b85310c4a145422542db8112598416d8089190e0274456833107ab180c14c8a90866314ac456869b124e4dd430182810d32052cb2480170cd24d4c199878285b7022464380890c061a6414080172c92052c2ed88ad066235b43018281002e5924456869b05160de416d948d06650cc65ca83ab06622c9c41b8c2707aa0f3c38c87e09adb0a6417a4be985162fa21bcc28b06f208fc16d4d6980221c82484c8270b1a24222edd5910bb535661cf962c9aaf13dc63f4d279a4e13142638afe9a4f2bf42648cbc990f004487d45db811259842ed4bb3851639ea2edc089115a2eb430186990bb61f125a2c28b01560be256ec8272d5d1d863b08808811309c40444593894e1b1417b4535a9ee0a54402874881132cfc29a860305ce0b8c0448593114614d417186031afe0b9c56e8ae9008a5674560829b053a2d8c6934ae98c062eca56ec593114614d417186030d2a199ca8a82e715ba2a3c0228b4519ce2b0414d8c8695bb228c6bf8bb28b272cfc349853505ce0b8c2c98089813a0224292804516c62ba22c9c2e319ce0b9c29a94fb0d262d1456e80452cf22b04a71829b051a1e3464382610b260852643c0fd199e4644897915924fe0ebc5834add842e164c5b18adc8127027460e408984ba30749c19527012602240134b45acf22e52475c25916111e0e47587828a6b2cfcb3c8534966f0964b9c453584e22cdc0b78b950a6a2cfc1718b6319ce2b7259bcb3f013a2cdc49382e316c60274179828d19ce0a74147821a966f149404e96b504ea0b8c1398ae999ce2b049d7829d08952b7607e8a5d1b12584219dc33b164d1276022849c8fc32f0c86145358a6a2cfcb3c470d99ca0e5c5ce453584e214ac59f851d02de2e5417382e316c614d46c4852b02de2cfc52e96108a6b1c346738d57172a05bc5a692e90dfe2c9c0fa85350e324f8a386cce7153914d656e8c8715d235a46fa8b3724f21c3227ad1ed23e647848f584f50a6a2d12258c4b10fc21fec6ac41d5899212f46db40c183aa03026b5cb191a260c0c67449ab9c060bdc0ee80de8f0703f43c14025804a07344d54b4981f203b447541f583ea132425e8db483eb2db425d8b48821b07d40864b3f96c61772595c28d16551bb614686ec95d32ba459f4d6995862b141e88aba997f140c65f4d67837a30f26afc09514ca357615c8b6a835706ac10745dd854a17726add5f7030905ae0b5811886571a841958b6a9ab308d42e14d5796862d4c25e8da09aab042c0848fa8994f0f446aa449396262c6456c8493160d0c9e1938ca683eb07cc0fa90169a9b1d7c5d645dd854e17726a3d4d901f934fe67395ce9a731a840c48b6b894e0bca595c2ed0dd91e0e3c190c923e60d0c8b04b1f849e16f2251cd390946432c1a090b088b32dac58f8459165534e6251834b0686458a697cfbb020a2262269c4d317a92dc66fc8d9906062dc2695cf111305349e28e8d1d956e112a68ac3af055d07e60fc948e94ff339cb218de28ea729fc3e987528bbb0b8c2ee4d0999c60c0c6854cfd9aea0c0c6e54cf381a6036c013416b807e05ac70c812b0785161e2c38bbe99db33746a083d71859177613885dc94eb06ecb5f47838f0642bc1a5917e8f070cfc1a090f281fb1e0c07e45dd8896180c6738a750a4609ac9d785dd0d4129d653a82990a4a335e35085dd04d5331e01281190dfe13da65fc4ff218932e6868850123b121ae4358530994f58c463a4ca1808a0a64560437385e608ec11f837297671f145d6c23b046a083a53ac3ab04e60a64524ca4914e92d165a78d730606371a560c2f50d420bcc4028801094e04b4a104aa1894e0bda33fc0b92c890e0638481710cfe04b41c04a758d420bcc11f8aa1094d2256b2b963108cd0c4e5d683cd07ca2eca08cc119112a29d4189411994ea046444a40fd95822d1425d955c81f303e407e46798ff219e25fecbfd1a761d146f24c9daa325972165c59d2c7e06ec1654c8b835217d4a87487b9f76311443d90928e1300543844c87966a) (ReplayFast.packedGroup 6 0x7fc6008e570d0e1a343708c57051e13424a3c91b15c503d648d80ab15c603d461c8283051629d207acbfb032619544a38c17072203d45fa49479236301412a86af180e20742de8655013624d445980ab187221141418bf72aa6148c600491b815652ec6038bfb060650a456b44d1848a5b82113c7410f1e1344aa7891b123a24944a3822726492b8e60284c5098e301c3578ad68a8b19a42a249dd84aa39b40d246418c82277215ac65d056918de64a974b0d5e18dc63b49958e96265256fd21d241611e490c47f189161fc256ec11700492ac6316871e86870d0c79a495785c6180cb248299054e19ac17189572dc208ec55885e51e052ac635782e315575c4c00b4937847624da54ccb73180a2fdcb658c08950f02ac5504a7580225d2c3578c0718122fdc5b9830d180901b6036819094e7008418f8e8a80e318bc21a807094cb0a645588a5f822e0b8414c8ed6945328a464c4a578812014cb6e40998c4a165c2888098948713fc87649e79b4212e46e54869904e1f6203ec8690f9601f2305c9e70c15160e8bd91b50672160a0cbc1972a0d28c68d191d322d60ce4632467f85320b841794557ab7219fc47240bd817a155c66c41658faa059250cd0bb233e13ec8d94a1595c606d2506d6df222a319a3acc7c90f9e1d624ffd193233613e48c6480780de009a2abc55708cd174e2e9880693fb1a0c54449e998ae146a4f0c84d13c248c42f8922e93c317ac2f6923281ab049406a49cd870a0e4c69d499d933a333206ac0d51431262e1a495c6930317d4b56493f96162a6230ec59f155632f2144c2890c390b5614482d504a22cea49bc23f027603e2485c249176123ae311843890f71acc02b42d5851218745dd42d185aa0b4238bca150e2d1e164fe90688c531f643148c2a8ecf28c47fb471793164162347d08121e207bc8f840a3a292028c834460b9fee3fbc23e8fa88b0f1f54044408f81c6082c4d340178e2e161c2918705011e0094301868f0502005c3bf860b0f0a355a2c3c025011e1d9c38285ff0b0d0fbe14594d881ab0fbc06a47858f9a02ac1804767811e0222382c08f0e091c5e04783548e0b0e9c1af808883f7323c6358c9103f631f230ec2591301128eb0d84a282cf04940b3408f8d66187404743678a620a3c370408f804a023c3fd8366811f00946dc86532dca023a354ccaf0b0a3302348c0e3007e312a347c6031b910d9e6dc95db0c060a641b345498a9230d2344c0690ab5182e456935c8b0f22b439c45658bda21fa1aac0250d3507865d28bb4804b0d5401285ff0d161f243e781e10aca1ce44dc86bd16c61bdc3ea8c9d05ce11b22b2c68b0d22465a0f0c7c30f0a0782251c03f02e1124e1c38d2288b314bc39b435586aa1594012437582f20dd21b3c4b305e90d5634480250bfe09c439b96170dea2732193c35f0e6d0b2e4758ce2829727fcacf8c3c804b182c0128691011103061e19631126d00960128a0d0d1224aa032d5f7286202c4057814909c900965b182e7018228342958653013a1494225836702960e7c1c1860b05960c9c01284f709da0b8c66386ff00c9052e2f286770556249c60e9375275e0b8c173890b0b3a331c0a583c9089a073427684930aba13dc5a78b51166a2ca41aa8b5686cf0274329844b0a4a06ec15593af05c6339a032c59d0cee01942c38bbf18a2548465f94e708b101962ce8065147a128c4cf432783760b2c10b414b8b3a331c33b83c30676161c34740c1941a194c5218a0d0ca603041528b630c160a6422585e518920b9c13986bf0cee14c4219850f085e1c5c382835307060eac1b383270296167427b80248297085c2b1814b0d521d9c43d8c59039a4bcc5a8487b9f76424c44c887b1a5e37c2354c6a918b207348f791cf1fce3e0c88846a9988a3eec8498d2f031301443098a5e82971a3c697893f1625030650686530c1609cc17182e716c6052c220829b18921aa452184410a6239ec4f48189172a2994060859d1321030610b8ab92b7a03020a5ca0d0c1619dc5f18c490bca112c03786270e2e29cc52b816f0b3a052c4f081cd1de129ce416851d1875295ea8a85310a1e1c14b428a570d1e31640e68ef116aa3a6c8cd4a57969a34bc7784a438d6620b24f4c7092afa27a2506c60b01111a3e506868e8c172cfc3054a0d941a33d42c28d0e941b15e42bf8cf88c17182c32a8a0c8c9f544407e460b8c16193c5b1860305ce1e9eace846c8c17193c305468f8f4e33d2327c68f0d12193c30cc7851485182e29485950c1617dc6bf87a3114618642d7460b8c16295c2ce85951afe228c4e885232c7613b41b2959115d1182e2ce963f0b2a35fc4518a5714e617dc291860a94e7274429193612c75295e301959c941b27440b28a8893cb02e425a48fb885232940ba88fa81832eb4060456594e6575219ac3350aca343c2b78d0293c305bc66343d986260f641f283871a2d24fe5848b190bc62c1a0b2c68b0fa605923d3ccf919a6178c66e42db85b624fa352cdf31ab50d4e1a98a748d470b4c3d3436d82fa0db2305c7a314ad033e12f80ce8bb714744f0442b847227921b7c40908550b0e1c4836e8033006436e40dd8586037227ac3430c150de619083c686ef1a8c352887c866b318467a432d99320ddc66242db872e34620c1c2f90b3208ec9af4167941a059c06a410d821a))) (q (ReplayFast.packedGroup 6 0x3f541fb915d07fe02dc56082f32166249c1a28be680130154004917080ab02dc00090392b22462c366862b0dba18241fb915d016e459c1ff8ce5068a4f748594009800240e405b95910472462a000c001021245fa000c27f1faa0aa48c4916700020a6c004910b2bae225a004c2a923120fdc8ae83ff06e20c2c89586cd05c6462a000c00105c618148c540018002002413f8fd505524624164916707ee457476f8edd22560a6c885805d06e2184c02c805522e6225c44e889f087a222c954885312a645c415982af050a03349a487950cbe0ed41b581ed0ec64bb213fc0c300e6181456e918a84fb09fc13e82b9069e291205bc0b723160de4302903886f302dc8c583f722ba0de4357847904e20a748c480110d9a459c1ff8c9488f311e41bc86af016e462c1fb915d22ce00441ff8c950d9e45fa23ccab306f309c41fb8365008202dc8c580e114b202d48c2847922ed02de05b903905af0b9c05940b7802202dc13883f722ba459c1ff837915e502de05b82710c060b5c9f94379820a3f5414d80f4816f19ac49586e10d5e0de405b802107ee4574008827705c629e45b48651053626640828fd48dc319ac8cb43798cd6465c1718e8b04ee19ac30186af01ea0a3c14685e7137e0de231bc6af00490fde31b83f70d6b06d4382463787ee18dc59f97128c6f0fdc314c1b5002d0fde1528fd523160a9c8c485eb0532442c366887e87c3151cb214239890245fa119d74b0d5e2ea41388636836b0a9453241139d2a0ebc44788c507ed025e5b18097036a044cae842198c0e080e02b81f7044a0862089c113012e09c41e78b63148e2ccc2c887cb25fe4c5411286b503ed06d604b83cf036a2d8cadc41f18aaa341a0dac0d316c60f3c04b91a514a2291c2c88bda822706d406c8e5b036a0f3ca0384d107c22a2c298827104be1f7c1018879047e08cc08941b5836a501c1e784d107c22a2c29881f1104a4bec3ef809704e22d8c31482388db70cec17dcbc51672430a11cc44b0466146c9748239094a584452e80392af908e693f829b05f603f2119c239046608fc42181aa8c5310bc28780fd2366467c8dd84f92c223624b5f927e836b501c26883cf07c22a2c29881f1104a4bec04b827116c606d450a8703085e110473280fd2366467c8dd84f92c225afc6c441f1879e134458b827518560a3c15584410c51025e13883cf09a2025c5ca882303e227ca354ccd12a1233820f8c271012e2e541e787250e561b9c07b86c510464c142688bdb052e179c14781f08c8f110415542978f3a512a04bd40717d21344411874d0f0e1cac32387cb0d060a5c3a68bab250e025a323c4d110461d343c387250e561b1402b45e397ae178c5298a548bc702341cb8cdc89a30f3c26885e301b22c5c14e85fb87360bd22f1c3cf09a22c5c2f18bad065d178e1e784d10fbe0ba45498b17136617ec3c082e889a313442f1927d079e594c19745e3879e134417485912c8609cc95684d1079e4c022d9c769291513461e784d104e20a74b29880b05e915960ae8eca89a3083406d86550bf209c414e880b0e721bdc37c837287c31fe44ea43cfa82200921d1c7d10f961554520432181b64f5a180d2ff05d10a8e8568475215509561f183e101a9060e41285f90f921a1c36a89b91481059e0e593a281eb180c07a87c70b3103d607a80450076180c0b38be304aa1e941b285b30e521b140c1425581ea00ec0b38be3008a180c12a835906421a842d983c11512022212ac25506422a4212ac7a506ca1f542d941678c060d444ab87a481eb180c195866b01ea1acc34c40f58c060cac33587b103b629cc9af892a8167180cac8804102ce03d45f2866b01661e8412a8e8501c10956146828f06f2179a0b3c0410c06059c701869b0d5e0382122c8cf0805059e3598b8681eb0104ac8860314de586c3e38aa081cf113c53340d581aa246c60240d58b622b8c5fd82a301aa2dccba58ad704b20914605821d126625bc49a891d01ea301c5fb8c0b01aa2dccba58ad704b2039c604838d0e863ab45ff40e797ee302c40985b10156559c33b80e70e9630042bf85e302ce2fe2073c0d516e60ea44148c0b0156015c07387890e0e09543df42a381aa2dcc05582a318120e8c16242a397f603545b9974b15ae09641228c0b043a24f446880f5180e397c5fa839f051629e40c389d70122129a122c0f5180e2feca37893512ee22cc410882501560c0460482a30c561b6c343868d079e091462b884718022fdca6a9553061e0a0c0c14245904a015c1228683051e5b821e7c393071a2fd443b8bf6854703545b98bfb104a02ac1518bf7073e0a2c7418a790e7e1d443aa876b0d5a0e4c36d8bf50c8e061c4eb8091111103d606a8b732e9603d20b3cbff110a06fc2678be1180503560b38c0701aa03d656b830317f503564a380d51236064c0558c3905060a2c54c40d597f6195404d8193108a305c5fd8167180e03d4605891b180a1a6c2bf867d0e5e03541d3859d23810b163a68d0c84ab1aa45ff416782ce28ac604416792362b8c5fd8397123630143ad86bf01ea302c4098255032616f49de893502ce25dc43b8bf715320a8ca948565045507fe3758121058903d607a8783128e246c6028bfb015607fc60483018ca20e0c1d38301264e1e841e741ff928e246c6028bff17f651bc49a89770156) (q (ReplayFast.packedGroup 6 0xdc482e47bfa0c207bc8e747bb8bea048437596268f4b3fb47f2875d1f951a664c081a888e31abc34c426d8bda09b2021c35d054a010c35a8fbf16c6437401782a721fe43c41af80fb0bda43bc08589ad0532425a151c271160109b63dd84ff0ed1081e23890c88087081c247835d0086081c2409016840f081c1ae804316c64052103cb6306ba122486a4049a69e2f1c440404380860a9c103835f06ba03ec024801106a211bc151841b0dd61ee42f883370f4a434c84e92b5075e0034136895512d22ac4b8647a5866e11d484f865d001a25543cac6cd2e19003644588a10dd6003220dc1b50735081e020835f06ba03ec02487b90cee0d4405a8b630ed6081c3d287df0f2a13dc37f87bf0d9e106c35780df03ba4d0a3dfca4321a9106e6b083af08351e963d280b50a8e2f6a3dec0410f5709c49f447a586a21dac1038b6306be0d7407d80490f72004419b87a50cba1a8c1d787ab21d6120486b47ab81f617c475c8d8f0d9e566445247a596c6427424090a08f2b1a8c20dd0a309164272103c35d06a22d8c8558481215d01261ae80490836431c304820721891e1e2f8895b0e451e0e53289b48ed70b843398a831241182624090c88837196c205835f06ba03ec1a890a90dd609bc2f88299054e424486686cd1a2101261ae80490ed64312024c35d00921824809847d0836431a3b5c35d091e404a3b4c7232776260a3b1cfe505a63f123afcfbf1fa640343ae8ff68eab179c341869f0fb91d4613881188973187435784b88d6f0484375968288df1adc237847516c6486a3a7c6b708ea11bc90d474b8c0e0d64b3f470b869604843758b7889330ffc24c407f833e01fa35bc6b724791b8622194868d6f2d8c69441678ae2059a344c4810fe108deba582368927209c249456582fe159216ac1db14750a2616a85b1051118e6127890a86db096c2d889f12e962cda10ac36d2aa506ae0d582148c6b123c5c9442b8a3a10aa2c1c38f13ed128e41b889489332e5c1388b8489271e7c3eb43e78e1650021ecc0c309310d362c787aa866b119c4f28460803f194c1bf85f70cd21a6400f8449004a045c4b195ad0bce288c3ed431993ce131458e42f185e20c4e04d80b3022d0bc6172941e852f31d41d54285904e147431c427fa83e0092121ca4f0049062607986e682c31804b0a40fba1e603ec88181610902437a07dc0fb03120b9c56e41898c06058486f81890166407423b86990cd243a20b0c44502c2111c7e0416182c24074021c0431db1058688080c3020a0584881801100e60624879811704861b4457f424380e62b72103c60927b10626a0e86af004a0624059901c831318dc07d8fc10ca604141038188848314bc60642078532430c00886af15e60ffc8684189a20203ec7e086bf031242620f4c669189d03ee07d80ab05360bd422491010536426430982a5218603ec008809b013a07a410091030bd61b349a08b8f1296254c954889f050a0e2c1834201853605aa0f4c09d054a430c14d80ab00221124a5b8603297a09fc335861910de0c641bd416b81ea52f207dc09b0536426407d84492202184c2f586cd0c6a252c44592a9050e4294170901d02c3122487940fb804a440a062c0372b69030602995b12b05019e5e88a59007e083405b81e8800f001c07180070182081c100875f02c20d5c01f806704862a1a033c067069a1d3c3d840c18736001cb0d803f01820a645b540c1818201941038201000e526470b8067018a30bc36f40c5800e128a060c29b272e564400389ed007e06e40328201040e017c14d82a5041a59d412089a329de03045ca87ed05e9030636e87df0e5e00448db8cc4800f001c14c827504e20b841738ca105ea4e5c5e896532c1d01a635b8296800f01a461180692862080410380d30dbe001c2ec406985c21d446808ce704ea09c4173803f01821d2c106820101a61b8404b8d6b2afa0c84062806910e60ffc2498312818b08341908a46818309c40628f3d007e09c4abe93d501820b9c100820d05c2339c069806914990306100820d007e09c4abe82e119ce034c03486891a024a2c06087ad0ea20b9c1648b95175203ec154852901fa31ec1ec83350b0503ee1708d0104e22e54ac782e11a0209c45ca8207007e1b9469982f10dea07da062c7ad05c21d446808ce704ea09c4173803f15820a7414680fb02d6083410080d3018a1b84397957d07b20ffc03483e719b658446688ce10b0a113c8a640fb9a023cf4106872f18f62ea2060c0c101f60daa3a8c65305ce1b721c0c35d07560a641c0474b84e23cf2101c7f90ffe2014101472f8f7a466c8ca87b723311c5ea038a1c8e0b0ae4176880504e61d2224ec2310476075c24e420f924227bc10744b98e0a2bf425c8af48e0b12f42638c9e8dc3075c06283c28cbf489491984fd21b9013e027805688f317d4391443d8cd223d21fbc3fd07f231aa1dac1df26a50de638b8a1686e31ee4089436ba9664d9a1a7c0250db90abe41187ee84f71f544de8db92bb61994ae685ff03ee199c13d427f85c6311a11cc0ab0f6102deba581b7035a2e2a02cc5050ff90156ba586af02de036404b8a9705d100263a68a8a800300048b380b707ee457400880ab07fe316c1a290b313da59848c4918b0d9a3254aad95671a1a4eda000d167000240e402082e10012462415485fd053a) (ReplayFast.packedGroup 6 0x13405387b90d6a0d7c5b189e107ba010c1ae8337019a098c0f782dd0062044c23e88c7244629ac8a383e12421098e3dc86eb062e419a066c04d014e1ee435a835f16c627841ee86eb0006010c19b80cd04c60c5c8158785075e1974006883712aa5c3436587be84c71ee4016812103de0b7475580310226231c2819143228a098c23e913e84c71bac1378547032a0dc41318507153e13a401085e108cd098e30884090182560c04f88e11276119a0cac50f08f1033602680a70f720f740218337032a07bc16e8837075a0334138934e819b2d8c0ca804d014e1ee41ee804303de231c06682990c29033602680a70f72065416e80cd2c6e000a066c3370086029c02683dd03de20dc1d68003005a0d74443885304e20a6406a8bad28b2027c08280cc832b013405386b506be2d8c4f083dd0dd6010c001826f06ba0cdc1c181950a06141444c906507c2417c205865b04c625044ac80110f29098e308861320ba40840d3c50f156d06563dc86eb005a048413781ff0d6e1c8c3b48b03032a25a44b68e411c7e22844ac877506860ecc1ed81a720c60f8482f840b0cb65c3443e86c906ee183c3099638834f243c375826f081a12acabf85332c86417c32d970d10fa1b241bb8613080105de00880d4814f1ad41af80a716c62582053c35f0d6a029c92e8177249a2d8c235923282ef1ad41af80a724ba01341ee82a506a202d43b59155075e069c934847f246611143c184a302ed069e35a835f014e01341ee83510ed645541d780b50a9a0f1415381778d6a0d7c053925d0006042c36e92a3036a2cb2053c2a716c6029c00886b506be06d40bb86cd04e21b7457f4177a462120492d40a780060d7c08581052106000c1af8b6302020104085921f08ea490405a827101c10136053804d06be1ad490091d9090247ca053c6b506be0134900843b014e17ac22291fe814f0d7c02691df00060d7c0268043005a11148ff883f23e501365b1804d0d6a030c1bc404d80061ad4021804d014e05dc22291fc82ef00b42f6843b23e220fc8ee40a78d6a01347868f0f07ba1bac0218003005a048419b91d70f8e101c28282a723fa1da44c1875d11f2351440788d50336065445083430b1618c2026c2a716c617c41ee86eb00860d7c1ae804d0a06141427e8bbf014e474432e91d5209a000c1ee826f239e069c494404d82ee079c1ee800300860cdc026904d0082473c3d58928809b088c2f886eb005a1a6402c8d450f661ebc46a804d11ad069e05a8547099a118c8e5849b00a618441b74177854e05dc32e81a70be20f743758043000600b4090826f054a0cdc29b84851d8207fc2818b6323aa098c8e9448580860a941ee8003005a05dc32e82a70a6e069c2f886eb024209bc3db843b23aa473c8e986cb090a13f4131d1d10a1e11e48e68ab704c6443a242c043000600b41ee8121066e056442c8299129a4d048874263881602b497a41a787ba1d74021417787ba010c3ae80a796c6413420d913280070f7415286b500860d7c001900d1fd6029c7e383af068622a446d805916c63fda053c6b5054a000c7f5804306a20d7c1ae80a716c61d7a053c1e703de047c7da400396c60d7c15280031fda17c41ee86eb1c1e010c1a8835d066e0e0c7f287a51402016447c831711aa237446c88d704921ecc450885f12be1dd40d3862b258d000e1ee82a50d6a010c19b8003014e1bac2f887b9062e05dc5b18fa903de0b7401881130a063f147fa83e10c1505de19b8043014e0f7437587b9062e0a940bb81e716c6098a18bc0350a0a1a62131c11f1f8a1d8c38587bd1fdd05de05387b907ba0a9402183370eba2d8c20d8fc50ec6055e1d78836814f0a941af8b63014d047e02082e12a85029e7fc84812005000e152835106be0d740bb849f090a401c0018fb7091e2d8c7fc4003854a0d7c7158e2d00860f7409083370706183418b88ab122e55fc2e48121062e229444688a910ba0b4c32e8003056a055c0ac811f014e0924131460d87ba0a941af83af0b93106c7e4448586ba0d7c152849f07ba010c19b85f10f7200c4242449f96c63eea242c7b90be20d7c152835102ee0f7402183370d461c8c4b888db00b212145b18fa8890b0a9420d8b631f8900c601881ef03fd0f7615383dc8567004415943dd86a20f7435a849f0b922d8c8b5848522d11726245848122f5127e8be918316c611fc8b743dd86a21ad41ee849f16c645ba24fc3dd06a20d7c00082a516c645b42e4915e87bb0d441af80010086141435a884d006a105c15283370896016446a88dd11b2243c42f895f093e18342878479156e0f748c38fd31a5644221eec0010a0a105c3a783dd09023f3a1eec417090234ac1ee460da30212048bc449f82463c2425592e1259d11e654f80210999069e28286eb08f21ebcabb880f11421dd43a188f902f21d74124834303921eec203804d1fd219640d383bf10c21fc44bf404d8eba23e412488a1068607243ba86eb024209bc01a84070cb20efc32e887d009a1f5c306849e809b013405388308cb31d0c1fe8179024209bc01a8407117a22fc45d8977045e2574b4d96930c1a1b0432c86aa8c630724ab19423083e263c318804d045d17268b48fcd0216172241bccb706851ff645083428f7714143dd47f18c1a55ba3ebc87512fa5a6a3e3c5f10bea475a1b8d207227a))))) (q (q (q (ReplayFast.packedGroup 6 0xbbe04d811701360a3c0be81ab08f60a744b180f305c22d8c16b8ce705ee112cb2988b70bb609aa0d5c0f304be399406c83e703550296a0880a485bb0e441c58cca814b026c177865505de03cc13a86e70e8e029414c8b630d5e14a416e8a8b0fda16744518a3d27e60b848fc91d3091e415216ec2ef0a5203cc13a86e70bc2029414c827316c65d2c138816f051a0b2435782dd1a6a1bd437c86f70b3a28f44c48319023e4bfc5188bd923f10c6607982750dce178413986af16ba500451a8b2b06850296177809b0caa0292177c2712e960f142f1942907b60a0c14582ef2e961abc298966506324c9a177c2ef17a50f6e0da80f305e60bc4138974b0bc62d8c1709199231a123c81d42ef9a5a0bbc6e643d79022552a1e2c3c52e960f6c1ee8c2d17860044646974b0bc61abc6bb8cdd176e05f4a148d411aea0f5c50f43dd8022504464643db87b6004464643db8a521abc6bb8d75103a03cc66e974b176e4d2c6168bc30136045c4b180c3098a10141848d7b039252a46a043c5802209c4646436d86da4e421d9c0a90bce1b1433a424d81aa09341258af2875f053407d439d873a120c2479122873b40942409022836714040d943818e3203ea00ac0151de50ddeb688a6c86830e741a0437184ba1084143436f84a62dfa1b5d657045228fc1a0c0d5144228a219fc33f068203ea1b2c66b05e2009434e424984925b121afc33707550d3e357834e856b005415a435dac1608ac1878707014d0cae357832a86a30e5c690434385d209d434a43398ca60d3a195c0252d6d0c2e14c827504e6056216ec72b0e4a062216dc7290e62179a0bec0f302f90b4e680828b0e0a30e215fc16f02c101ae3d0806a857b09744d242b580423572158c6ed0f610a4629284ec850f097436b426f8dee173a136c1bb2af9098e178947e840f17dc3bc876f0c861a7c3e189e283df02b41b1919f040e202c83091cf07fe07bc7f88117020a098c8b483391611098e1b19675008a181c37c8a8f03fe4a2a103d1cf2282467c1b1967507fe081c8b483af067203346684207808a181c37c812d0b2507fe387829102a107be229836305520a94a5b8d53233e0ffc0f7866322d107be1b1829b054a59d402286070df22a3c0a8928a83d704b493741e18d1248fc239925483b7222c9548286836713fc07d416196c643140b08609219d069e178809b022e0b9c540416182c2009404d811705ce05860b090c9034e431c23594bf2189069e0b0866900825644ada86af232d058605590132192081c2418487218a432c21e8161088a066e624862482fb0adc17b880100d5056615b832a82af2aa42e14151857e0af44b5412194e2146406a41139af619f46bb40cd856e0f0c11d836a80d70adc03583c903b609cc01380c1851a2daa056c6070061029e0018364814b06d415540a385b607845e6408f972a5d2c751407b8a1e57a2026d74b01b24cea021c1dd05f100c6022800303761dfc1018380801f04140859080801b14142fa962880070a9c1ee80a70dd601340218003005a0cdc018807b0be21ee45b180ad01460c5c006808f03fe1c8c0f38969023e2284487914506860f6c36687870cae4ad497f80b51caa14cc2579142801b1ee42f886eb05a60ebc32e8343001a22944aa8969111a1a1438f82b50c5a003c27a408f84e2023c0f38031036a038a047c0a50086029c5b1833700060f74375804d00f61ee418b802d015a03048a2808f04e205da047c271014a2d8c02180a709fa0cdc1ee86eb009a01ec3dc8317228600c402080cd047e06d404740cd8062082c10289cf036604cc28984eb0b1e0e9c29840c18f720b4c0ab40a5883600c2051c0a5014502b63dc85f10a0607cc0ff40a5809a029c03d87b907ba1bac0218337062d028e5b1804d014e01ec01883dd00860cdc0518343114a22343dc8011106e079c08f91470cba0ac2051cb63006201341ee83af0836451a03dcb63014e0f74021807b01460d0c45488db00b1028e1ee80a70dd601340218337062e0f7c3ae407b8d6a0d7c4f0803107ba029c375826f00860d7491780a5068622a4453807b0dfa197c05180ad016a065472a92070cae184420485d0815b010c001802d07ba048413786b52426102c420805100a644740d3920681470d741af86b50cbe029c02186fd07ba02941a188a911ce000c00780a3240e1844b1a84f50cae115cad4921281471ad40ca9213015a028a03dc043014e0f7401880a5068622844b488a5113622a442e86b506be278402086eb009a000c0168121066e01ec0ac8723013e079c1f580df0202354c18540a5809a0f7435a83af0147106c8a4407b8dd600b4090885712d2056479c872303ce0d0c1f9811f114a45244468d1480630f74053804d0086000c35a835f066e2d8c4f08031019a044c0518043009a07bc001802d066e0f74090815910b2212435a8299243a4474083805100f5028e35a8031066e010c1ee8003009a029c5b1835f13c2044c1ae86fd0cbe028c90381952601028e19b89e1019a044c37e865f014613f49178f2f1e5a07bc016812104de102402980c1108220d441e88a911c2216c3ba83432c6a054490e888502fa0ec4250819b2d75028e05180a507c2484a089c0cd03de04842828aac819b1bac0168121211a41a4282826d155a106418b81eb11aa1ed4a1187fc8063) (q (ReplayFast.packedGroup 6 0xdca048c0932eb6021cb0d95a514b223043e587d104ba03841d2839f075208949449505041e055404881af134d05566738a0481c30104bad808701261f2c3e88f9b01c202d4b4886070e520ecc9f34087879e055404b82732eb6021c14d8c1d02ba001c59582e8810f055404b84d104e6024c303825d0556021c3c681b903620dc436b802705c228d435041558126173c13982990006074c04987d116c6177437986f70df2155415a81a102aa4c042b284a70cfd074e14c8b630bba074a02ad27d00aa07720e9d65305ea0be4170927c82ab1be4392829682a7027470b410f9346271a049c10f02a609740498273196a0ac40e9815d0425043e0498155021e1f7a0aac15304ba024c0eb94a105821b641098e8f0dbd043e0aa810f012632d2087c15304ba024c087975b0b320bdc146823b047e03dc2d58c4d042202444d3415582a60974049866b17ca548a0a9c093196a024c0a981550f324b720aac093021e025c0a988250db21944a0383670b31054e08780932eb61f7c33c80890caa2a2a049c09303d6054c58b8665232d054e049827102a65d6c0f5809316c6055413c93011a9a592417b4093812607ae41294408127054c049975b16c605549808a61115a598457441558082586c16b839b094e2c5c17b41538b222a4c09ccce70c2d024e0878097186e043c0498096824702ac67d410f96c60a64087975b29b24bec30b8b170bf64c02087c0032eb62cfc55540c5ac92180400b40b782c60af2041cc5710f501560798006807f05bca0389f90a6100c665f8cb8805341fc3669080803f00a421f801f096d00a613f8083003e043c01f859b00aa00c425b802903d613c437b850f2b96148423a852d05ce09ea018c08300aa166c0188541044615b405b802880ab00c4087803f000e59d41b182e100a902de2f7819f068a14040f98154810716d400f8441096d017e33484712b6900c601f8607021e010438387f3044208b43f48383054a000c14c880b2b220a0416480831c46383c02f8e071c16389c13780310272184c42b8897129625542f5865d0d9a387c7028e13060e18cc34284fb024600d4b3683eb02a5020e05b8083021e000cac8803f053209bc0628eaf03d63aa2062c0c50b3507ae27d9729130503162f784171a5621fc3668772816f043c00195910532166c2ac81391e5e1b345ee4083807e181c018802880bf043c01f80030532202cac88e071c16076c713401f807e181c05b84f1027216e400f809b021e00fc062856d030a14b423a808300be14820c2c02504f5031604d810f091611cc2968521004a031202fc03f0dee043c1dd85472b9656a437085950a221f44337401f807e02dc27886f7027216e420e810f0b6a112c1f0877d11c6567c477801f0a5a11d4290848b016a15b42a3805f2b95007e01f877d2b9a1f3c3e4837f003e12cc290845b0a7d02de09c80b70b7104e601f95a5021d02de09c84f309f607ac0c280b683d700a4087803f0aa215b41ad81ea8273083446a8833027108362d185a5030a136426b80050b8e10620c2c91111c204e621383e70892166a099c0250a89044622a835b0df24a2c3039675008a34cc24e9501074207fc9a9410f8a7209fc01f848f0a5a17fc08787d508ee1484ace86690d5e00944de410f84fe105c20240b78de2049c26f405f8a221f44553403f87e612fc29c840100be043c2788b630b721414014803f041a02dca81410f89f209fa02fc27f08020fcc29c82630a5a12fc02f85b5005e043c37d84f0821f043c0208475023e148405a95a901be19b49f9410f83ce083401482230f72231c2a88bdf021d017e1f98539080212fc131852d081600a420684f10106079c105820500be088c3dc88c70aa204e40c2810f88ea1482041c4750a4202d4352810f022204cc041440d9ec2243c4b48eb10445102e1f985390136001a200c2630a5a15b45b1848b0b710fce131852d091e09fe5b185b884c712fc131827f16c616e429c80330df613c423b85210cd2102c2cd83f30052100427f856d0a8e58ac0ca846117464b9c456440bab1a27d431e88250d5a1b542d443f380661bec27884770a42016428288d5106610042cd8449087e0fca200c033080212dc0ca848d0ad910262d48c730a924db213fc26304fd101e2fa81a925ae235c2e592b2880b14e42b6848d0b7110060d492d9084d0fce25b83e787c216d2172c2711729098e17382e52b9e098c67342e5a97e14842dc82e52e9612fc1f384ff09f214142b684f12a0600a21f3c2630a7e116c46f88d511e2244c25f82e52e963d8427884730ada540c02c802885cb0b94131869b1a7e004407185a30b421c5a172c2630a7e00441f9863705ca0f9c29043f384c61abc01280110b4e16846738c9e85cb1abcad68e0901c5098e17294c504c60b9617280110b4e16942d08c9f2cca32c2131c2e51ef6098a1f3c45b11e6224c4b243e18b4e1694b9143dd9fc23f742448fa487b7004425c43c588de49621a1cc5919ba334c1e98cf88633024404382bc85df2f4c2a98c3e85bb009c2718988814b507c1e280a52eb65d2ca1486af0136299416e8283051600440558cab171232a40be8c6f27e60c341788cad0caa46da16ec0f3023e0bca0d5c2dd174e0e145cc417d98de0e2c5c440a5814a09c40be80f3035611ec1778c3905e60bc458b880b283d) (ReplayFast.packedGroup 6 0x31741d4813f0742032c0bc83a7190e05c41c180c5019231c463f4087823a000c6438087018a0322065c01101962bba043c75b0f5a20bc08e817107060cdc04381eb02ee0f94469825b119e24e4b7a8c7e83d702ac1d58b450516063c3ab80f705ea015c33882c682ef04740b8801115e6096464a84cb073e3cfc63540878eb605c40088713010e22bc57c83031965021e5798259010d04fe008935b171d031608e80ab05320bd4a6c81eb009e04fc06297130f0105c6008831a82cb0b0c49a411d8136045c7a580ab023e4fca086c81b102e3252065cc6b060631da064c01106590266b9a867d14c5024e5068c88810b085c086817680670114019403f825e1bdc10c4035807e1cda019c00304d900360b98171009e1162004c7d5040e5812002c7d30f9a0c8c006809b000a14dc133809b0c3e505c0429736800b0c8c002868b0d260594006974b012e1f54298875302de026c29b974b013610ec004400d804a0012004c093014900160278b630faa002404c904b0646411c2f6819b0f5a40f4006904300661ba427c805f006a02243ad85290e3a322c2cb8969000a14cc26e40358bda5d2c04d816f1f4a0cdc3b4400d8132002481e819b06461f4c3ea800d06260222006d03b20961fb4b7c840909da017c81986db006a003204cc19b115a0c8c3e987d501c652fca70974b013602649ae96f90a3a0b3a04cc7d501c65d2ca7084e5297e2d3405280e28067412c81d903d20860d2c374831680131f540cd87d306460024b7c804f01120294019809b0a3a5d2c0619401012610f4a8b809881270b3c5a640338f9a14742cb974b0fa605bc2f48429023604742049645008a2ad2004c04f06c200242978011063100261b087d506461fb43e987ad066e0d9cb5a84090012466c8c989ff231a1ba4019869880131f54191836106ce04f4004819b0ac60c4c294852f019203546938c3103da16dc49a88651436024a064c0cb01922b9c5728adb14062aea1b3c7d5014e2d8c2768b4d0243029409043618186066c3ea808903362984191974b0a62026c2e089db0a6d066e3ea87cd224a02ac0cd83238ca60c8a1adc16f1786017a191c6550faa069c04443198fca05bc02f429582de1f94390805e81f71cdcb6f80fa84fb0a5413e430f868e0d1407d42d38476129c51a8322857f02942694245829e2f0c18189d8831735dc6e8839319ee05561388c7e826f131c6e540f3972a0eac02f40cf99ca0fe45d98cff05162e74129817b019e30540798b150022318ca6c81371a0233bc15682b701d6335436981c9063205543f1824482a75bfc15f40f3979e0b4c05540cf8516054c0798bcf100a456c0c580cf0ed9054e0a9801118c5054e09b8152843b013c689415399ca2e74129828b012e34042ea8d13055a0adc66a83d312f2232445c9725061e53bc1bd8d5f1c2d04de58a83ef19de03ac67282571a020adc66a8bb319fe0ab414582b502a6013c68983d3026e1c3410e808d039e1d346518d051a1a266c4008d4f2c7504de2958a9b026d054e58a83ef19de03ac67282571a020adc66a8bb319fe0ab414585d5182a1b4c0e4821d02a630a210ecce507f22e74386817b011a055465188bf271504de1c18ce52e962c542958d0b04b2013c689852f011a0e34666828b1a024e5415682b7061e087409b8cd48673206c40a8df8815f247c057432b8b0e0d5216cc2d905f1008e0118bcb097a2b42192c7a90b5d0c8e19180a6863307240aa88bf077d0c1e80b90d5091e43c2015c02b2391017e02f90ba858f0f04163420d841a1a6a02fc30709064044020848108d6430485c82e70c06017a183cb63216d0b2615a8d4e858309c439b4201804a080215ec16f01f50ac638d80fa852f0724192427f8a3a32ca13dc22d04f61f8443b8d6904f7013cb5b827b0bc2175c195869c84f70e0c329801884c70e145c1423d905a14c211bc17b2de108be3e587d100ad08b63578338844f13b473d92e884471b44367908c84431bd411e4219808a0d8c699804f02e505d62ae817516b21e8a108c2572c45083e2ea896a841b013c07141e183c22b7a0f9c2b7190d074e1f181608127031c55e4087991e324c64b8af310da3252027c0870126013c3ea967505ae085a0d8d36f1b7a077418c401f803e58720d7c01f044d05a600f956e82ab007c11740e1803e1fd2057c01f1291024600f8944809f0244027808701265a445e4409181220e64027949f01c23432048c00301261cb40088087012221bc0aa80af009e5d6c020890c82ab02bc049873124e102be027949f01261cc43968091010e085c943801106c20d6c0b4837d10de4f5c248404f8122024c02780af0e5a2d8c0018011010e59d45d68aaf168a2a4c4379282815f038404987d10f960862027c093010e013cb48406d815e2aba027d75b0126021c3e5809101c216443e8961b02aa081410580ff14fe0fbc4e7804f00d9055604987312eb6021c07087d10f9615542c893150736528433a83b306ed03b6394873101d9038604380aa8123021c04880e12ca605540d7823705ed06be0b1815d094d055604886ef2ca6024c043825d042607746de81d706324dbc1d48225041e0bda070c091010e2f22048c08701261f44048967515722eb418c88510b9e02ac2aa409181261644043975b2c36296427780912d2201041cd829d06b2))) (q (ReplayFast.packedGroup 6 0x14a46e8851d1b7e4a7467b810b076e0fa419e41b19aee02945a9852b1b9602dc26382131b8e159c1b796cf070606c21b7c04f1ba60f943778cf6842702dc12e81d904250d9e6e580a516a6131ca37418b814a062a1b0d3ed06950d760b789d900bd0d460a282e883f307e4653434b809e374a19ec27119550cee2948dca867302dc9b2432da78e1b12192cd3124150a1e05b8286864750e466f414584860514314431b846a2aba044c529011103ee3d680fa841b1e743cd864b13a104ee411864113e503160b7814f00bd024e0bf813a804b024c06240098ca6069c012820d0ca60c6432281a7004a002422281a7004a1a6c16d866908d90c660d380250156194c32a81a7004a1cd43e78a26862f40dc302917c82a70f8c0a94313899e2f8217fcc5f020a00a216ac0b710a10b3e1678011183d0b3e138833c858b1a9c40e8ea0829758fc0a58594852b34345a38d0084ff1c1468042558efa14c2124c4c91de10066138801881472c8c4a184c3014506be2fc86b90d0606ba10ac6cd041f0044016418d9a020ae4107416d80220a520a2c0032e25050eba586af177a30cc0a28ce4822b0e1459e410f825a5a2405b8172805b043c6318143005a325408a8255073e054c5c74115828600b464a839f171e043c63182c51986013c6628411195500b60a180ab005a32f464a811d15fe095c68687ff0e7e53240878c63058a330c1c987e7198a501c12a82110e0e0b1a087c143049232ac0168cbd02860e6464a82c519862e3c1cb816d01aa34940a38cc500be10a42f48045194a043c01386b10e7e04ac08a8cb282db0b146618143192a0e5c129804f198a1c440b68a7d190a0b543c88585031905b61628cc3009e33143888143073232541cb825301561ffc3c487f70b0a063416a970725d632cc29e8cba8287050c0b6800318c505b60a1802d197a0cdc9fb414382862e3c016852b1979050e0168cbd192a31dc1c5819302860354655814700be0114652816d025614a428e8d2519662ff4662811587da04547854143805a32f463b814318c65bb40168cbd192a013c662852b171e546c4668253102a108a0a1cc77066e0b146618cab0e8600b465e8c950a562e3c1c58253009e33141e5871103a2050cb11897b12ea0f4c48f88b1042a09fa162c02d263d08ae115810502165144b8a422b828e11440d1810910c64c34b8a402d859e14bc64a822b195615e4167802d01562e3c1c582c518ed00b61c1802d19290b3e6618c9504560e5c1c9838d171e318c63b8249813a27045a2422b805a08ac2c080d48457013c2bf8cc4805b16c497982d5059e318c043802d18ee0a2c52d402d8b624bcc88d893512ee0b3c04382d5075a22cc48e825b005a2e3c2978cc304561c1c17f8cb3049232acaa08cc50f420b1a17fd4d5110a049c10a402d8b624bcc88d893510ca021c45982d501560dbc016807319860c9415582832d190b3e97982cf1f250b561668c85009e0f4c662402da23624d44bb88b310ca20840bc969b1b0212a4a9f822b13ba00b40858a0a849316c4417824918c60b3e979804f04a909266618525171e446c9798935009e2194459897701aa3094b838c77049204f41ae42c78fb200143ed424781c611b20dcc2c7067506b612580c7048d059e5f6892923ce11ac8eb416382ce1fac11b40e981d20f645d6415d811a35240468d631b3103e681480f8816f06ec05b40f999ca0f4c66a40b7816e06b416740b78a4a03e40d6815d02c601bc05b93ae81f306e416a82aa816f03e405b42fb8bc2186c33742d5835a10fc167c5d90b55048e3578041024504fe08e813e83db19ac0f64013802614d2060c01301810b1e18782fa8587207c19c428584a60d42034c68b00d109f6a8a81d70e020f0a11ed3f3135506be2948284817b15bc0d74071802601c203ec9b90eb1018e2fc83a28073000c13e401980fa562200bc017004a02f200bc019037211240128709002d00660dc816e802f06e401c80171472018c2208027025255f402783551b72312400c86b30a3608f200bd579002d0af62bf8c6c85270e44480426d952a2fcc1c98ba0848f19f41eb419b81361a9205ec3630c0603d414780bd02be02ac719819b104a19e43418056817b03d4147860309661f1447480bc82bf598405580450c06091c0af96491541091e3019649017b02ac008860300060d8c022800704da02f4557833115423534147812f05aa0f54123800513fa0222123c3412d6a27fa05ec0bd04da001c05580110c060d5c0018363008a0bfc123869d0cce0bdc6738aa11a9a08ec09783410ac25ad44ff8c9b231d091e0cd96b5048d02f613680ab0c06000c1b180450cd20a4c34e8669009e066c4128679017a23ea149c66901562abc198869719ce2a8411d80f7051e00143418469025e1572136c0ab0022180c1ab800306c609b4334829306621a5c680828f137621ba149c6690156004430186530c3221bc1bd82930d3909b6301826d10ee00440ad886e84db001c055801100060d8c022813f155e0cc4673828d1a022a846a6823b01ee0a7414780cb10de04bc16a80d5071627446468561135e32444ca857103f5099e5c08a95173a0e4c5f742198432347c67283891b2908664e6899c842f1e9c18a4207847e274a0f6c673260107ae2408fdc82ef1d343a440c58fca0af2043c11d010e) (q (ReplayFast.packedGroup 6 0xf120a1c271053602543ad86cd0b8a252c24781770d9a06240ed8143225d062614d8143221905de1709301208202fc0bb8ba880bb1d6c91b92590312448c308894b00ba57fa0c4d2372b0249620c2c82927a502ceaef844b013614a432780b282870044016827101a22ea206bc2b71a6e3752068c27304ea0a2c0c6409fa83e027c0d380d118f6036413880d7053246dc1ff974b29a1035e04d8a5f05550346a0f82e1053a3b5a04fc09f283e0364ba5827102dd027e0da941f0136258c5038b6301a2036406b974b0d5e027c004844b04e20aac403862704ea28d42f3949701e227640b0409f8136281c5b1941f01b2035cba586af028609c41ae80a517522a943a68275013d050ea0f80d916c6026c4b180d1034e5d2c35782e104e2099c02f8b33148e292c0a1854d07921b4a0c1c27104cd046608c816080cb05bc02f806505dd05ae39083870a1a31aa0acc7412c45043640f810d192d055625389a482972d8c03c4137a00228cc7f3407980f210fc059c0b3069e486c05982431aa604dc90e85eb054a0a647f8887f223104de05982431aa6467c13891cf07fe33941a38345243e07bc86a407980f2051490e82a7054a0a6490d8d531fe22f7488c4079a33e544490180b3002209cc138827502960a7415491190baa06347f880512c9a221c441884f111a226c03c82e126120c9203cc13720c24c6c0828079060a064c1c889b08297480c90d86110166112c14d91192c9a4aa44a58ea70486487209bc0b3013604dcba586af002209c40a58299053a467c6a98233108a099a0a5c0b301362acc08b4137848602ce0aa8137243a069c0aa814b05363fc409b921d016605540ac814b026e48740a2919f00220a2c12040b3820a02cc830415982aa04dc90e81a702960a6c7f88145233e004414582d702b1005e04d801682b34184082899882af04746434155853a052e0a58331026e48740a282ab05e205aa0a5c6530bfa0cc40a596492439052e09b829d0cee049c2fe82a9053a0a9c3299333233e02ac61c82d9000e062c09f41378cee486c36e8214824f350c980411b94ce53ac99541018492099a051c159023102860a682b0813f0df462a81ff133501a639e80a080cb259c0a3814d1825015e29d8c9680871f4439b4019926e12d2004c43f2a220024021877d0bf200640a5804f0086015c00c809f01fa00240c28445260201945128449054e2ccc07185f90efa052c3e587d106fe059c1ff80690bce0b6c37b8bc326ea277a04fc009008617e43be814b00ae06142229301009e52e407140198012010c3be85f90032567c2a38053809e165a00cc0570012014c027809f261222dc07185e10031027e02b8009030a014c02786e305d2027c0558062813f002402b818505d21f44329856300861df4383862b0cde1cfc0b8836d18b9014e222804300ae194c07e86e300120614224843f0efa17e44b9960722524c2423292f9062e027c98d805324a248dc093800f14ad014e98d8c81014641849019141242e014c6fb81271121028e98d8c81091e40b483d906d0cba049c0298839111a0aca004c04300ae11143be85f90012194c1aa82171396581c05140098012060c31f8a368013015c2228009062a010c21f951101fa078437188b7053a0bd2051c0fd26120782021c43f088a1df42fc800902020c5402180a30236567c39996070dea4bfc2ae823104765bbc2e1411b8012040432285f9104e1a0c3ee40a380124c5498482292c0d010e004844502020c54329852b0a3a015c21f877d0bf212c40f0811b01c62304b0d8261280e170c0ab87330ff60c740518191148e1a4415080428237015c080877d088a00240f0852b089204dc08582a704e23bc45234101854e16fc21f951100121114008810126021e041bc82e906d6185a080c43f2a22002428e8057088a1df408d810116660b24984815385160bea08dc0e30156013c5be41018c8a14ac3be85f90202155414a81ae820309fc1724057a852015a038c167262a0de202bc449022e10fca8882a70c8a069cba586af0202112421f84450efa17e40aa815300e2095402b93090296013c21589e90dee179a02bd74b0bc20894b03868302361f4402b875703121f82038c5f90efa11140d38645054e1abcba5815503c224bc98a8445034e078405a974b08920a74020853100e20b720c5cff1033e43520a9ca4702a62ccc8cf91a923724c2498a85470be6014c11295e106c628620aacbb91202065c1cb8b3300224c2425c82710449054e7ee8fe107ba1204ad28fd880b705bc0db805a826f3fec20a8766814b083c6bb8153014a14bc0c540a582aa374405288cf12720d9c295813682ab14bc09bc1d31ba206c40e98dd1026e0d740aa88230e5a0834163415583a637440aa833a83a72f540e98dbf026e3104209827119ed074e292815397aa04dc620827102a633da0d8c13718820e9c67b816f13b2074a0aacdd3026e36aa052c81b014a2d4c09b8c4104963e1ca61840319ee07e46e94137869635dc0aa8bd5026e14bc6e84137814a2d4c0aa8bd50a56372c12c81b10ac604dc40985bb127a234472f833c82ab02945a982131b96501c6e98d7702aa33dc1b08dd10a3a4a746df436184260cea0aac0a502a9084e6bb8213067b33dc138820e84270d8409bc0a516a604dc0278dd31aee02945a9852b17aa) (ReplayFast.packedGroup 6 0xd458d4123806a2aea08fc03516d9047601a8b6e822f00d456240e5806a2d7a06cc0351681026e01a8b6480d300d45884065959a00d60da80650d5e069ca0f8041013601a408f80e5016a5cb44008f97006a0b3406c403580ca507c0208069023e026c072972d10023e5c05a81a7285200d42628b7b01b32d8c0b3409b80ca50a41ed803480d3097c0329429006a1abc008947d0c390196a1480352e961abc0d3806504e2507c06c82e100d20d7426283f1136d01a6a148ce7006a5d2c357893f05262ee2032c06504e250a401a974b0d5e01a45cd84c504cd01a6291974b012e069ca14809b0caa0aac29b8627275e09d4157877100d1019603281a716c656e41708a6e80cb5d2c04b9429006a1abc03284c506b9045610a803281eb01141ab804d833a02dcb42404781ea013400880470ca600b2023c0f5054e03d402680471fae0a7432982710caa08649ca826681eb2d8c0a18122809b3f9c08a804d1fce1b3c0968fea809b3f9c02680f50d9e3faa07ac243008a527419b80f4809b04547f340479fce011c02681158da200ca026c047024e0d5c7f389ed0d9e090c7f54047824e0d5c02382a713da3f5c08e8115009a001a08ac6530bfa0d5c14e89ed054e01141748117039a2c5408a8b2102a22a3c59e85e1072230a4568411d808e049c1ab829d0bfa011448383191581011e093835702863fac023811c824f049c7f58b63023b04747f24127824e050e04180331fce004436882430059049e093812d801205147eb81611fda0d2412180f5834e0a7404180f5190d049e22281239fca3fac08ec4811fcd04463888158820f1624b8a40e9a39208548e3409f8a2a23aa02cc1ab176e346c1c38cdc80970c1c2828960806b027c08e403396c647bc8ea8f2323fa0b5c2419056805f2e1464b952918d500a66ce84f90a0a43aa005c00b01d2105c019907f0bde00d47d7802f089601f402c8271048600a45d79023053201bc820828b020e012cadd852515e1041e01a8faf006641fc00580e9005e17bc03e8059048600a45d7902305160a6482082710a5e2ea2025c0351f5e00cc83f800b01d2105c01785ef00fa01641218029175e408c14c9041062a4c04225819504e2041c841804b0a9e050a083c04303e101f604186dc80b300cc01a907f042a42040a282ab2082016405580e9082e112c08b801105163174437804b0a4a01f434d40598066002c2978a2f027d0146041941c806b110404e82a5208200ec00880e90066002c20b805d006a2e4402586070502414419b8498806b02741529041006609c411682430052099a019c2a7006600248414033825a03a48208033202e09a402c4033a08203a420b8e4d08923ebc00490830066153c21f906d053a408c0cc903706ae089a019c29d01d211247d7802f0016408c0289603089203a400490831f5e00bc0d4400b8016048c05680e9082e00cc2a781068017048c005875b03264104093804b06c6044401a4127801641041ca8123032600241548117024d048e00580e9202e056c83e850102ee41041c7819f1f5e0a6c154902320fe200c091417781d2105c0a2831482b703a40ad8177020e09bc27d907a82ef056c004907f0c0e002c3ad819301d241041c7819f1f5e0a6c811844120da200c31d84fb0a0e41ecaf985312b3e152c2a3960c82b7002c07490830a0a041c820804b033e04b61548fae820f03a415282a705323ebc83f8d2b2045016621f906c8017041c152800b001241fc08380e9082e410414d90230c264d244a592a9088241b402e8a1306d20e1c81b83590119002e0838449020e0a9483f80e92106041c820829b20461d840058951206e236c02c9017025a0d5c71e4123888241b2083c0e91f5e00bc20b81072106048c0a2908102b641fc0bb9017006641ec2a786e919161ee4828417781d2016446b894d10120a64811415b854e048e0c981071f5e41040cf90170246420c08b9051068e049e2fe8653053a056c022904101d2105c82883ff02ee09c4093833082ef03a420b957d0a9e33720adc04502be0b8c560412f809e33a2091c0e9082e112c7d79083208241fc0919023028613fc2a7907d025e143c54f8d1c828741fc074802f080e0d1c8284123808a002c4769036820f03a47d78193082e00240839041033e405c1b195c302de013c69987370dea043e291844b15e207da083c0e9001241fc2f78faf005e05143bf8003011a02b480b814d0832235c4a6907f00521712074cb6320c1011e023810e8167020c34d40959f76041c44c40838106111c3298243028a180c091842502b602740559441189e52ec412866908da239413d859c81072d8c329844b048602540418145088210fcaed8be300de270cb9b89af0166179430181e92c7902ce041843b0c061a74334812308d90256218842f0106180c1b2826a810720945cf8145010611045f140838d0e20943468ceb01064eba045c1450555017622585290136061414d8d470896026c100852f08960a6c04d82a5030a14a400880b300ba00b48db808b04f20254008802d21de02ac14d8073027e05c463f887705f2051c40e8501181a03a406a4095800e54340bb408b8a5e112c0c28011005a0a6c04580950136050c87780070e12268c0bbd30100920cc20a1cc87027e053463f405d8a5e112c14d82a5030a02cc02e81430592)))) (q (q (ReplayFast.packedGroup 6 0x316c09984cf0a1235440b48cd0826704940288ce5041a338c5cb84c309aa22140468cc907420342097c1250936014429980c2824b0144672820d0992336c0928529025e303c07f86bd058e338c06e805119ca08340ab94d92856013c6688ce90f2204cc082867d0f161c1c14d81368267013c674805107de33241638ce319ca21542bf89351266247447b82fb083a10bc191412f81520144672820d19d2004462d81ad029104960928cdb025e0fbc5ca412f825e0234106805119ca205c2958ce32cc624d4499891d11ee0454607819300a2339410683ef19922214a1c841d1bc611340638581092e1254340867b18b6469c678830903923342092ccdb024a147466f83ef29b254446648283083a55d2092ccdb011a338c09294d919ba0a0c08a8c0f19c629a449a88b3051604cc664412599b602340928b96822b14ac08a415f8a46337a0a4ccf119a1030e1068ce519c201d466d80e711fe2494061814919d200440fe8c5b19a207cc1744149841a33846728cdb01ce23f4498879319c623fc492844f280e303c2ba86a900d6055a061c20d19c2339466d80e711fa24c43c98ce311fe249447b844f0992030c0a48ce9280e303c071857500d61aa20a4c67d0ae6125a09fc0b517b504ceaa9812f8a4a337a08acce3022a0b1c2978525011a337c66e88190e8216f449a897702660e0c0e8812e826704cc04e82d4822b083426084cb022904ce04e80b704ba07040c0817f19e6015a092c3ef075612a4664411599ca0bc466d40a9809e022c41180dd0a521fba045c00916c61cac09281150e4a208c3b8875502661f74054808a82671dfc3958125089633ac3234125aaf60024220805c822b1cac39286c50f9607da086cced079a0f8c61040e99a1207e2060c6bf0219010e3bd80428037015c09f40138036004a041c0830265007600e80c0800b051400240dd8a5200ba05ec0832b3902ee28e802e80cf019c9694099898a026203fc4c5057901f63a8834080ef203c05e405780ae0514a0e8057010e0e941cf93f680af052403e8057015601dc4e482f680ef14ac008802d0a5e052402b8877005e02749f389c1051a02ec03b80dd2a2246dc8778c5f0b3e03a417f82a3036a01fc1c68a8d109503a602b82770156380c60d877681bb01dc04e8149089501de04e8057138205249f3828d01764dd4147852508720374a6940578a5e0144008802d0a5600bc0a48077009e03549f3828b13424a34065828302e2043412c815700ae059458f405780ee05c4017825902ae0044027824d01aa00b40a493e7051609544d0857d0e324bcc946852500ad01de0ab852b019209643898149002200bc0b88115016e097439b80e9013a01da08ac0c900220354092824d022a145a0a4c0ab02be0cba05dc045016e052405d812b037a077c0f2415f813a249c4e089ec828f09140b04089811200ba03bc7211ab22682018c031177d01d603a802f0106022203ac5ff0486020c10189c4805f090c0418011005a0b6418b815f060602cc02780d50596324c09f8083002200b4017879f009e03542be84cb103a1eb41818145028e28445078163066e05ac2288077020a01d44c981c70392071441888c307ea08aa0b5c17b02f2323c5d98c6a82c702ac0088083028a055c0b5835a805f020c008802d060632440418011005a598c499930d1262248c49a891d009e03542be84cb060605140e5813f02c6320c64781050a462ecc017415f8022090c18b81db05b209ec06a81470022020c0a2815f02c2074c1ff805e862f090c04e8145062e191414782aa862f020c4568083028a180c3e2815f124d02ce12180b285b3090c0418254859b020c166427b809e02ca093c27b05b20e441c38126860b1bd44e840478066011c366810520b10b4e02080de81f705bc0a780fa847f0bcc350823f05a50bee6f1844d0cfa125a10ec0f9043a03c2178c9cb00f90bbe98095cb0629061667e818485c70b8c020880b009e09041da42e38a4a562c02782312d46063a16ec26504290406673828f135e017201ac03502010b6601a892c811300d404440c5806a0312123c035048d057e01a815e82e300d40b840cb806a032a064c0350191091601a8244859b00d419541f3806a07ca126c0350499008e01a8022826700d409942a3806a0a8a033c03500cd001e01a8006851300d414442cb806a18e2163c035059507d601a81f4856700d425242b1806a5842157c03516e10aa601a88c0854300d46064293806a2d0a07ec03501f90a0601a8a9c84f700d44d8426f806a0e6a135c035133d09a601a95b4829f00d40a74267806a3e6a12fc0352c35096601a8c5c84ab00d463f4249806a2c8a120c0351be508ce01a95be846300d4afb40df806a037a071c03501c508b601a8ac8844f00d45684217806a2c3210ac035160d084e01a8b18841b00d45844201806a2c120ffc035161d07e601a8b1283df00d455f41e9806a2bda0f0c03515d9076e01a8abc83a700d457941b7806a2c020dac03515dd06c601a8b30835f00d456141ab806a2d2a0d4c035158d069e01a8ad4833f00d4570419d806a2d5a0ccc03516a9065e01a8b4e832b00d459a4191806a2d9a0c6c0351679062e01a8b14831300d457d4185806a2d420bbc03515f1056e01a8ad882b300d45674151806a2b2a0a1c03515a504b601a8b24824f) (q (ReplayFast.packedGroup 6 0x163c26d4077809e14ac5e0817907fa02e406c84c904a203246b786a701d601dc2c78d8d089e38940e181cf00620adc13a811a80ef013c2958bc102f2036412880c900e22034415815d0e861734138803c80e309842e14063807a013c0ae87191af500ee12180dd017605140088185003604fc0a382ab05160b5c14180ef2a56032c667953d0e8605dc0e988b51162094c48f886712ea286caa784fd2555006611980c4802b013c03b87d50fa201f4029804f003200540d080e0802b117c05f801501fa0b44174800b01aa062c34740198fa2013c3e587d50e621ca400c80e3016a00ec1bf937700e100ee3e88053009e00640cd8241016a56943e5844b0c3e068416d822f08ba027a00cc7290e621f44029804f0a8e01f43e587d506c62d8c1ac80a301fa03b422e822f00c60b6c311844b00760062051c18d01460b420c6c00b03161a3c13880d483172d8c247807881471b8ca88861f26ed014e029807d8b1a028c03e4139ac8604e2051c0a30b1a590c3ea82e881471634b2194070faa038c05a807080fb028c23180ff00f90146028821c806b014401a40a580a202920c2c051041d03e602880f8805b0144016417180a205c200dc0510035032e02880ca8307014410c418180a20612064c051019105fe02882c282f7014412240cf80a2033a0b5c051057d059e02881f280470144011415780a2055a0b2c05103a9058e028870c81d30144074416180a20aca0afc0510561057602882ae81fb014407e415580a20a020a4c0511751051e0288258827f014412a40f180a203c209bc051044d04ce0288c14825f014466a411f80a2064208ec05103190456028818a822701445ce410180a233fa079c051023d037e028811c81a7014468940bd80a22fc205cc0511b2d02c60288de6815f014469e40a3817201f2043d64306a101f6b218aae80ef010403b407185a60ba2033c051010d01561818212806301446a581b10606358200ec2e10082001c018860700aa0c84027874b04e25b2439b86f7003a01c41b9405580a200c430382e100820b9c00380df00ee08c4058805500ce02a413887390dee1bd403e89df16d60a2c29580bc80fb4a4c3ee40678e9658c403e4055808201dc5b182e702cd00ce0288182806301441708041000e00c4019827104ea03cc02a824502c2046400e80a30616077c14e89d10791015602880f3000e0b84018803304e2010400e8055048a200408c81df29f10156028827105ea091414c828b05ca017a019c031008200cc14c82b501bd00ce04e852f000e4dd4493827100620154170800705e60bdc14e880122620f2408c807d006647cc4c5919080630104069803100ce19841d4809d0671019e0188115040a09d4138805505c20b9c003801d120a046c679856316c6013c03c85290b2a019c01484e70d4201c632a810080cf01440c2834300b247c4b67811280632d8c027805505c20b9c00380af088601e4138827500620814673813f023601c451283430a0a019c23a9240823709f406b9493051e179a057c11b05c2149413a809d015e0a9c14c8cd70a6d046e13a82e10082046c14e8531087e34e208dc53100a20104069862f00aa2d8c03c804f05c20b9c00382710062082c2ca801d02aa38342718029014a0d0c63d405584e20154170800719ce014407e82810a5214ac0fa80230e320eba079c2e100820b9c0278b1704622a8202ac051014a0b8402a40bd848a03ca018c0310235015667382928063045417387df04e20b84020800709ee00c462a86ff198e057405e80d300aa00f411e867f07fe0684526411b80a2045417387df014a046c06882cf0e5e35ec092c3030339046e02882e119ce029413a827100820b9c00382a705320c2c33f82f50d4229241a1823b03ba2004135803306062d842af86cd183247e208acb6305ce1f7c13882e10082001c2978655022a015411e867f0fd904560288cc7028d01262fe8045000e10fc044844500124c0407a8115053a012208ac445000e0224980829d059101260248ac0811301440048088821b037416640e18aaa07c405496c8817b1c6419f8000815f0ce406980db0cc10206008805710dd01de05a80de80eb0cdc0864005800a2d8c7ec400583d63f8400280751fc63f7c27f81eb05b23f82002c005016501d60f58fe10bfe01d47ef8005017a3f6c03b84771f4901de0f582d71fc101d623f8fdc80e7203c3a0823700ee0204b6089190d821d9201ec03d181e337403a8ce30afa014467281250d4e0834261824b01d620746ff841d0236031c53b800b00e614dc315959b107611d403c407599ba049403a820d00a233942618529015e33a4061c7372dbe19f492e40af824a126c03a80510452030a01eccdd015e337c1068115172e0144672812509860384671881d28f60b14498844d11fa265c20e812f2bf633a40088c5b0266023401e8cc92a6613842718e0d0666063a099c0af02bd04be092849b00a2030a070c0af0a3a337a057c133280e33a40978ce10a0e0d34668879107f601446728811022a2e5c0bd81250d4e03842678137015e142a09bc137026503860288ce5280e33a4408858f03b20494353820d0ab61134533890301c204de3a08529011904ce0978ce1022a2e5c106805119ca049435384c319c62074162947b089a24d449895fb123a23f467489970022) (ReplayFast.packedGroup 6 0x540d38053045a147c02840538286014c11640559c1a06ba029c11700a606bc13281590a3a014609b867d02a214a402981af0f22014408b83f9026e20440a187110e821f044c6898712ee024402a86a704920fbc0d4405380a601a600881da80a70adc3d680b3006d014608b83e903b60f94025c271006500f60eb94f910024f0c18f82b728ee2a8406d8d4c807704dc0ac828910a900ce01e805300d20144019803b002a034c09983eb0096233c43880c7020e0292025c03b002a034c028813307d6205403481930066095c1428403011a012c0a440698076014c295811280ab1d040e84053860600ca028c033007614ac028830302250146029803b00a214a4046851d0066095c54a81570606057c0808cf101f20442029c03b002a0152028c03b000200cc1818053102a00cc12b803b0a5601a404681630806232c4b782fd005a014409783bd014901a6294803a80a700ec000815707a600cc0288303025d014601d852900660c0c01d852b02aa02340b180150e6e0294b6f830b2375012e1d080ce806700ec29481570076045401980150426090c0618216807700ec0258216809b005c155404b807a0134008804b06060782025c02f00c6012c0278051011a00f4074803b05ba084a028c03b0152084c02880e9009a00cc01e825b2e1e24cc4b7802f006e0adc10a83d316b500ee01d804c8097012c01e804d0606056a028c57901d1012e074824f009a00cc2be970f127a23440178051007a012c469405180a2023403480a900a501a601e804d0606014404680690152084a034c03d01d2093c02680330afa5c3c499896f0f5a0fac5ad821500a2023432482010a4e084c074824f009a00cc2be970f1262248c49a891d03ce07fc72e8885062601a2029c03d009a0c0c0f3816f0706053c09380530231018e15b803680a303a4127804d006615f4b87893d11a200bc01e805100963482028c75b02ae0e0c01e805101a2023a028c3030099012e181815700960f4410a404d82c200f4008802d022a03a40178821009a034c0278133009603c414b812e809b0044016802f00a204cc026804b01f10146028811501d228b4a1a8383030604bc029c1671a010136028804d022603a405b825d0afe5b3c1c18183013a58b2028c04d0a5e044a026c0e9002200b40178051009a4c9a028c1930706033c0a4404d80a2012e0b38036800b005c0024033806602342948160806700ec02581ff02c200540598015042619f43ad852b042e07bc2c296df006601cc2df80691cea03ea025c51d02c100ee181803c806f0074174401596c6005201ac71901e50056a0380370076018c295816f002a124c029851d009900560368037002a00eca03804b2b2e090400b85290ba60024295803516660eac171844b07de10e2036d4070076014c18a404b806e501c295816f00c600ec5b18079009618d4029800a80972d8c01d804b00da4c0400a831480db002400b9407046201ec29b404b96c600dca03852b02de018c01d8493009608c428e84ea8097012c03c4063814a14a401d8037280e08a403184c9042e065c0cc819f0a5615d440b822d081e0652031c03b0452018c2948037280e14ac0b7806d029e2d8c183406d801604840638c1116ee310c1ca8b632602021cadc4063a80e014e00e80e2809b0c5498085c1009a0bbc2d685e11745013644c863500f2122432f403b806e05142959407048614a40b640378076090ca03803b006e136c5b1965d021a091a01dc03b006e018c0299407009a038c310406390d21e6c3ce87ff280e01340718037104e2d8c13c9301026a0cd2026c063009a209c3ec879d006e590c1804063807600dc029804d96c60074980403b80762d8c00e83148077209c2e18235155e501c07180372c86188201bc229122a020c48440338e6e5b7c934403185260292014c0110e4221dc4374017854a005c01480370a52027400b8031088e112401d894f0da200cc0c2403b8882111c059810d0486013c41382470b8629ec18d40378062111c4c8810d2b71005e0188447002e090c980829b0591005e04e80310882111c2248017002200ec98080ab00ba006c53d951110ee0bd417b80ef006d005e0868017010900ee00893010156017453d951105ea0bdc3908037853e155a018c01d006e3e2c133806c80532a8c07e401f8a8e572c54f85e10281005e00b808900750006294804f00c6027c064852b02ba007c022802904e20154136804d0e320334000803106220f34038874100ee0c0c057818f016101de096818f01c901c6108962304a6069a014c04f0581007e027801f00ee1cda00fc04f02ba018c295802900aa029c2218703003d00a604f80710701007e0278063013e00a400f80df009e110c09c92bd02c9007e0bf815d07f203242958303034e0e5c36386d1003e1e246ea803108861e5c04d401f803e1d0428e80e4805300a40a5409f824a029203ec1650976037a03bc04f04e20322038c0710606069c0a6819c80e302f40a680a480ab0154069406380fa013c06c80b9019235bc03185630b1e35ec6c6807701ce348c47f828b124a035c743803080c7013c2958bc100e21fe43fd882b1af601dc691828b29920bd417c8399040e00f439b806306a60eba03ec04f0a562f0406c825104c20fbca6c8d23050601f426d81d90a520574b47858280fb))) (q (ReplayFast.packedGroup 6 0x2d8c0028011005a000c00b80cb0606323c0df88851922133c55a82691a5d003e002804f00a900260078005800a112400280510caa17f400e82430012005422295b8801300140288243009600742fe829d006e00640018655088a002418781cd03da30a40244019800a0144025829d00061114004803b1b125364018401580460b92002c0030096001400a808b00a201345b1828d002e016c182810e802b00140288243027600140288017002a012c422801d0a522d8c1218019003e0c3c037804700c1007e5a689912b4e4a0a00cc00500a2005c422804b002a090c0528059236d00562978005800a0e0c00a804d00320a2c9484019800a0e0c00a804d048600641724015800a0e0c121804b013a4f9c13980d1051a0074024807d06060a1c031804700e600f46b240058006001400a804b00be090c00e801700f6025c005801e803300e401b4015800a01c4139827505320d7c121803705760ae4010800b00f214c4a9984350866009c19485e6800b000c02893e704e609d400b804b04864dd4002807f0df21bdc0498018800b014400b8035009e00549f3828300960074121800501a201ac01b803b055a01d40528181005649d49934035802e012c028801d048614ac00fd1b7199e029406f811d1dfe047a002c005087646dc667801f006a0292028c243006e0a6400e86ba805730b468d8d791a820c440159564807b0cdc01e403380a200ca02cc33700b101fe19b842c80fb0cdc0c1407b866e05ea01cc039006501e619b8c5280ef0cdc3904073866e27aa037c337024d01b6393803280cf21dc0194061866e052202ec1870065016e19b96c880a71c540194049866e023a022c3372cf5010e1ac8032808309e4019403f84ee00ca01ec03307120e4c50489ea807700f41488b4c805f0a2c040402baa9a0ee2012c00300bd008e13f82948043211c63a400d83f63232003c00b00cd000e001800704e2015a001c0070006005c011800704e20a0c005800706ae000c0068045002204f4016829d02e20a2400d881d10ee0a341fb80cb02f2160c0a389d10152148c09f83c701925bd42bd89351262219445981a3034a0e2c1508c8f18fa132c081874500c21e440b4837507621b0a00ccb2b006d001e0058019000e0082011c04905550086024804c800f0064017800703760a9c38480670042008c5b1805c80471754a6c843b13f500860dd80f510d6006614c8018803f46ac8e3802b209500665b18017053a112c14e802f01ea00cc0068007002e0114008843b00de189c18a9301003202dc104927f0dca12b417580370971006621d816f02e6086c256805a801b0d8c3038203007e59d40038045001a090c010812b003205d49ee8985154e119c3bd82248033011405683630c0e080c00681290256002400b82ab2cea010c00c873b08b20884104816e8033090c11782ed006d003e0be8c8c8017002c02080170032000400f852b0a520094007829929b1002e02080170032002c000801f0a5614a401281090486042c7da8fb30bd610ec02982991f4100665b18001008214a4295800f19ce536495e83ef2c8628fc13882990031003e00b801f089600041218041001d007e011800b0002090c020851d002e00540048445087e0124a88801f006200ec050804a807701f40d5401f8062355404a81b30262007c9804023801614ac01d843f2a22008a01dc52b0076002c0008243008214a400b8015004a0424085816b05be088c05e8711064e3eda012c025199d002e0008243008214a4295801700160e0c5b1930100da10fca8886e31a020b92036c383004b0b9414582aa80172d8c0008243008214ac00b9301062a009400582a704e2333c062400b80f2002c121806d091e496480091b91f060a641ce406d8016041497c40258b1e04e2007d6d50baa0ad44fd4001802a004401680410a52147429580170166006c0558073004a317c000867d001e07a40bb81b700da28fc0c44073802a02cc02085290a3a111421f83152602544454285bf2db2054c17a4025805a005406a802510ee03040a380c9027e01cc00d404180ee147400b8b630896007402082a904be09bc5788aa080ef012400e864d2666010414e826f047d01ce065871116e901c6001803280db1c440394069a2762e12032c147003605c418680ca80ab004402a829d0caa01944378721030e09dc11c406596c60054017806480ab00540178055002246dc016406581c656e202ac0a90051014e365887f268259ac7d5405198d20cb201ec1b9014e00ca012c737004900ee034803b034e04dc0288159103a014c0328139257a06a4353821f00d606ba01dc1370cfa015402980650076048c08b83eb284e006c01e81a880ab014c032803b024615ac2bb8159002a069a029c06900a6069c02a81af0076048c00a82cb02b204dc2c0854304e224cc1168033261a2faa02ac1e32951014e0298055048600ec09181370cfa0f7c8f840538076048c09b80230cfa162c01ec6bd01fe04dc408803b0246339ca1582ad083e06ba01dc137007600cc0288159007a013c0d38069022e0a241f28e0d035e1e4403f403d807a04dc33e805102b204dc262806500a600ec019871b0459014e02881590ad21e3c09b881d086d00ee01d803d809e069a01dc05102b215fc09b867d00d2045c01d893312de177c01e81ae80a3) (q (ReplayFast.packedGroup 3 0x14004862b003600440018655087e003c0008077028e544406481710e2612e42d94009800a001c002801b0022000c026828b001200940a6813e80130014034804504c5000e0028007000a000c3158011005a00340048147001e002c064809902e100360028011001221bc0178b450026017407b805280131954001c00b000a000c004804d05060044016806700c900260028011005a03748db4003800a00a40028041009a004401685230a5202a4001804300ce0a3c01982a1001226a45c6806d03ee15ec73787a306060032001c0050a520a24291803f009a004401689d100ce0a341508009171a132cb638935123a) (ReplayFast.packedGroup 0 0x1402b8005000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41214 : (runProg 6 (evenMask 217) (s41214,get4 s41214 0) p41214).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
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
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h82 h84 h87 h88 h94 h96 h100 h102 h104 h106 h108
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u23 := (R u87 Z1129 87)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s41214 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3254 127),(R Z6867 u104 104),(R u1 Z3 1)⟩,⟨Z702,Z4184,(R Z7732 u94 94),Z702⟩,⟨(R u24 Z1621 24),Z5082,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R u113 Z2573 113),Z5955,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z3500,(R Z7020 u104 104),(R (R Z167 u20 20) u36 36)⟩,⟨(R u82 (R Z915 u81 81) 82),Z4628,(R u82 (R Z915 u81 81) 82),(R u82 (R Z915 u81 81) 82)⟩,⟨(R u38 Z1936 38),Z5358,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u38 Z2769 38),Z6147,(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨Z353,Z3683,Z7171,Z353⟩,⟨(R u24 Z1198 24),Z4797,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2154,Z5575,Z2154,Z2154⟩,⟨(R u113 Z2956 113),(R Z6503 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z543 79),Z3866,Z7621,(R u79 Z543 79)⟩,⟨(R Z1393 u95 95),Z4938,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u38 Z2363 38),(R Z5740 u96 96),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u108 Z3114 108),Z6667,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u63 Z3274 63),Z6922,(R u65 Z28 65)⟩,⟨(R u15 Z730 15),Z4303,Z7755,(R u15 Z730 15)⟩,⟨Z1783,(R Z5131 u106 106),Z1783,Z1783⟩,⟨(R u113 Z2633 113),Z6008,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3553,(R Z7075 u104 104),(R u1 Z199 1)⟩,⟨(R u84 Z1005 84),Z4684,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1984,Z5394,Z1984,Z1984⟩,⟨Z2806,Z6260,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z414 1),Z3724,(R Z7370 u104 104),(R u1 Z414 1)⟩,⟨Z1268,Z4835,Z1268,Z1268⟩,⟨(R u108 Z2275 108),(R Z5606 u96 96),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z2989,Z6547,Z2989,Z2989⟩⟩,⟨⟨Z582,(R Z3946 u106 106),Z7646,Z582⟩,⟨(R u84 Z1429 84),Z4978,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5820 u106 106),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3154 127),Z6715,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3325,(R Z6975 u104 104),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u79 Z753 79),Z4415,(R Z7802 u104 104),(R u79 Z753 79)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5175 u106 106),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u100 Z2681 100),Z6063,(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨Z244,Z3596,Z7116,Z244⟩,⟨(R u87 Z1063 87),Z4738,(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨Z2039,Z5414,Z2039,Z2039⟩,⟨Z2860,Z6336,Z2860,Z2860⟩⟩,⟨⟨Z462,Z3767,(R Z7446 u104 104),Z462⟩,⟨Z1295,(R Z4858 u96 96),Z1295,Z1295⟩,⟨Z2317,(R (R Z5656 u96 96) u106 106),Z2317,Z2317⟩,⟨(R u63 Z3024 63),Z6588,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z612,Z4032,Z7683,Z612⟩,⟨Z1491,(R Z5011 u96 96),Z1491,Z1491⟩,⟨(R u108 Z2493 108),(R Z5841 u106 106),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3199,Z6747,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3432,(R Z6994 u104 104),(R u65 Z116 65)⟩,⟨(R u79 Z788 79),Z4492,Z7839,(R u79 Z788 79)⟩,⟨(R Z1918 u102 102),Z5336,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2717 49),Z6096,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R Z296 u102 102),Z3644,Z7139,(R Z296 u102 102)⟩,⟨(R u82 Z1108 82),(R Z4761 u106 106),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2121,(R Z5537 u96 96),Z2121,Z2121⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z6452 u94 94),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z491,Z3828,(R (R Z7581 u94 94) u104 104),Z491⟩,⟨Z1330,Z4894,Z1330,Z1330⟩,⟨Z2347,Z5706,Z2347,Z2347⟩,⟨Z3086,Z6627,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z659 79),Z4112,(R (R Z7705 u94 94) u104 104),(R u79 Z659 79)⟩,⟨Z1511,Z5045,Z1511,Z1511⟩,⟨(R u113 Z2534 113),Z5858,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R Z3229 u94 94),Z6827,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3260 127),Z6880,(R u1 Z8 1)⟩,⟨Z710,Z4263,Z7740,Z710⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5086,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z5968,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩⟩,⟨⟨(R u100 Z176 100),Z3506,Z7032,(R u100 Z176 100)⟩,⟨(R Z941 u20 20),Z4644,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u38 Z1940 38),Z5362,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2783,Z6159,Z2783,Z2783⟩⟩,⟨⟨(R u24 Z369 24),Z3690,Z7330,(R u24 Z369 24)⟩,⟨(R u24 (R (R Z1205 u20 20) u23 23) 24),(R Z4815 u96 96),(R u24 (R (R Z1205 u20 20) u23 23) 24),(R u24 (R (R Z1205 u20 20) u23 23) 24)⟩,⟨Z2203,Z5580,Z2203,Z2203⟩,⟨Z2966,(R Z6520 u94 94),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z551 79),Z3874,Z7631,(R u79 Z551 79)⟩,⟨Z1398,(R Z4945 u106 106),Z1398,Z1398⟩,⟨Z2367,(R Z5744 u96 96),Z2367,Z2367⟩,⟨Z3124,Z6691,Z3124,Z3124⟩⟩⟩,⟨⟨⟨Z35,(R u127 Z3295 127),(R Z6935 u94 94),Z35⟩,⟨(R u15 Z734 15),Z4308,Z7763,(R u15 Z734 15)⟩,⟨(R Z1787 u36 36),Z5137,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2645,Z6024,Z2645,Z2645⟩⟩,⟨⟨(R u1 Z207 1),Z3560,(R Z7096 u94 94),(R u1 Z207 1)⟩,⟨(R u84 (R u82 Z1012 82) 84),Z4700,(R u84 (R u82 Z1012 82) 84),(R u84 (R u82 Z1012 82) 84)⟩,⟨Z2002,(R Z5399 u106 106),Z2002,Z2002⟩,⟨(R u63 Z2820 63),Z6271,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z434 65),Z3738,(R Z7416 u104 104),(R u65 Z434 65)⟩,⟨Z1277,(R Z4842 u106 106),Z1277,Z1277⟩,⟨(R u108 (R u100 Z2285 100) 108),Z5629,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨Z2998,Z6559,Z2998,Z2998⟩⟩,⟨⟨(R Z591 u44 44),Z3985,(R Z7653 u104 104),(R Z591 u44 44)⟩,⟨(R u84 Z1440 84),Z4988,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5826,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3165 127),Z6721,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3352,Z6980,(R u82 (R u65 Z71 65) 82)⟩,⟨(R u15 Z759 15),(R Z4428 u96 96),Z7813,(R u15 Z759 15)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z5179,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u100 Z2687 100),Z6071,(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R u38 Z263 38),Z3614,(R (R Z7121 u94 94) u104 104),(R u38 Z263 38)⟩,⟨Z1076,(R Z4744 u106 106),Z1076,Z1076⟩,⟨(R u38 Z2046 38),(R Z5510 u96 96),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2870,Z6411,Z2870,Z2870⟩⟩,⟨⟨Z473,Z3774,Z7451,Z473⟩,⟨Z1304,Z4881,Z1304,Z1304⟩,⟨Z2327,(R Z5661 u96 96),Z2327,Z2327⟩,⟨(R u127 Z3049 127),Z6599,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4048,Z7687,(R u15 Z621 15)⟩,⟨(R (R Z1497 u94 94) u95 95),Z5032,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u49 Z2514 49),(R Z5846 u106 106),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3208,Z6792,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3445,Z6999,(R u65 Z127 65)⟩,⟨(R Z810 u96 96),Z4508,Z7851,(R Z810 u96 96)⟩,⟨Z1923,Z5340,Z1923,Z1923⟩,⟨(R u113 Z2732 113),Z6112,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z300,Z3651,Z7151,Z300⟩,⟨(R (R Z1126 u88 88) u94 94),Z4766,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R Z2130 u106 106),(R Z5541 u96 96),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u49 Z2920 49),Z6464,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z502,Z3842,(R Z7590 u104 104),Z502⟩,⟨Z1343,Z4899,Z1343,Z1343⟩,⟨Z2351,(R Z5728 u96 96),Z2351,Z2351⟩,⟨(R Z3095 u44 44),(R Z6639 u104 104),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z677,Z4136,(R Z7711 u94 94),Z677⟩,⟨Z1515,Z5049,Z1515,Z1515⟩,⟨Z2541,Z5862,Z2541,Z2541⟩,⟨(R u63 Z3235 63),(R Z6836 u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u63 Z3266 63),Z6889,(R u1 Z18 1)⟩,⟨Z719,(R Z4271 u96 96),Z7745,Z719⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5108 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2597 49),(R Z5988 u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u84 Z181 84),Z3524,(R Z7057 u94 94),(R u84 Z181 84)⟩,⟨(R u84 Z951 84),(R Z4656 u106 106),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u38 Z1944 38),(R Z5368 u96 96),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2794,Z6167,Z2794,Z2794⟩⟩,⟨⟨Z390,Z3699,(R (R Z7346 u94 94) u104 104),Z390⟩,⟨Z1236,Z4821,Z1236,Z1236⟩,⟨(R u108 Z2218 108),Z5584,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2977,(R Z6528 u94 94),Z2977,Z2977⟩⟩,⟨⟨Z562,Z3879,(R (R Z7636 u94 94) u104 104),Z562⟩,⟨Z1406,Z4950,Z1406,Z1406⟩,⟨Z2384,(R Z5748 u96 96),Z2384,Z2384⟩,⟨(R u63 Z3128 63),Z6699,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3317,Z6944,(R u1 Z40 1)⟩,⟨(R u79 Z742 79),(R Z4380 u96 96),Z7767,(R u79 Z742 79)⟩,⟨(R u100 Z1797 100),(R Z5144 u96 96),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2668 u36 36),Z6032,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u65 Z225 65),Z3572,Z7103,(R u65 Z225 65)⟩,⟨(R Z1045 u23 23),Z4716,(R Z1045 u23 23),(R Z1045 u23 23)⟩,⟨(R Z2024 u104 104),Z5404,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2840 127),Z6284,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3758,Z7432,(R u65 Z446 65)⟩,⟨(R Z1285 u81 81),Z4848,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u108 (R Z2291 u106 106) 108),Z5638,(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨Z3009,Z6564,Z3009,Z3009⟩⟩,⟨⟨(R u108 Z600 108),Z4000,Z7665,(R u108 Z600 108)⟩,⟨Z1453,Z5000,Z1453,Z1453⟩,⟨Z2454,Z5833,Z2454,Z2454⟩,⟨Z3184,Z6727,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3359,(R (R Z6985 u94 94) u104 104),(R u1 Z91 1)⟩,⟨(R u15 Z763 15),Z4452,(R Z7821 u104 104),(R u15 Z763 15)⟩,⟨(R u38 Z1874 38),Z5188,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u84 Z2691 84),(R Z6076 u104 104),(R u84 Z2691 84),(R u84 Z2691 84)⟩⟩,⟨⟨Z276,Z3619,(R Z7127 u94 94),Z276⟩,⟨Z1084,Z4748,Z1084,Z1084⟩,⟨Z2084,(R Z5521 u96 96),Z2084,Z2084⟩,⟨(R u24 Z2878 24),(R Z6423 u104 104),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨Z480,Z3799,(R Z7472 u104 104),Z480⟩,⟨(R u82 Z1316 82),(R Z4885 u106 106),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2331,(R Z5687 u106 106),Z2331,Z2331⟩,⟨(R u127 Z3057 127),Z6607,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z643,Z4072,(R Z7691 u94 94),Z643⟩,⟨Z1503,(R Z5037 u106 106),Z1503,Z1503⟩,⟨(R u49 Z2524 49),(R Z5850 u106 106),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3215,Z6812,Z3215,Z3215⟩⟩⟩,⟨⟨⟨Z139,Z3456,(R Z7009 u104 104),Z139⟩,⟨(R u84 (R u82 Z901 82) 84),(R Z4532 u96 96),(R u84 (R u82 Z901 82) 84),(R u84 (R u82 Z901 82) 84)⟩,⟨(R u38 Z1928 38),Z5346,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2744 113),(R Z6128 u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3666,(R Z7156 u104 104),(R u79 Z331 79)⟩,⟨(R u87 Z1174 87),Z4787,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2135,Z5564,Z2135,Z2135⟩,⟨(R u49 Z2932 49),Z6480,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z509 u106 106),Z3848,Z7596,(R Z509 u106 106)⟩,⟨Z1364,Z4903,Z1364,Z1364⟩,⟨Z2355,(R (R Z5732 u96 96) u106 106),Z2355,Z2355⟩,⟨(R u108 Z3100 108),(R Z6647 u104 104),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z689,(R Z4147 u96 96),(R (R Z7716 u94 94) u104 104),Z689⟩,⟨Z1519,Z5055,Z1519,Z1519⟩,⟨(R u49 Z2546 49),Z5868,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3241 63),(R Z6841 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u63 Z3270 63),Z6895,(R u65 Z23 65)⟩,⟨(R Z723 u94 94),Z4292,(R Z7750 u104 104),(R Z723 u94 94)⟩,⟨(R Z1736 u36 36),Z5114,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2621 113),Z6000,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u100 Z185 100),Z3546,Z7067,(R u100 Z185 100)⟩,⟨(R u84 (R u82 Z998 82) 84),(R Z4668 u106 106),(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨(R u38 Z1950 38),(R Z5372 u96 96),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R Z2802 u102 102),Z6248,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3716,(R Z7355 u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1262,Z4825,Z1262,Z1262⟩,⟨Z2235,(R Z5600 u96 96),Z2235,Z2235⟩,⟨Z2981,Z6539,Z2981,Z2981⟩⟩,⟨⟨Z573,Z3883,(R Z7641 u94 94),Z573⟩,⟨(R u84 Z1422 84),(R Z4972 u106 106),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2397 u106 106),(R Z5752 u96 96),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3149,Z6707,Z3149,Z3149⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3321,Z6970,(R u65 Z63 65)⟩,⟨(R u79 Z747 79),Z4404,(R Z7797 u104 104),(R u79 Z747 79)⟩,⟨Z1817,Z5166,Z1817,Z1817⟩,⟨(R (R Z2672 u20 20) u36 36),Z6056,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z233 65),Z3589,Z7110,(R u65 Z233 65)⟩,⟨(R u87 Z1052 87),Z4732,(R u87 Z1052 87),(R u87 Z1052 87)⟩,⟨(R u38 Z2032 38),Z5408,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u127 Z2849 127),Z6311,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z452 65),Z3762,(R Z7442 u94 94),(R u65 Z452 65)⟩,⟨Z1289,(R Z4854 u96 96),Z1289,Z1289⟩,⟨Z2312,Z5647,Z2312,Z2312⟩,⟨(R Z3015 u106 106),Z6572,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4008 u96 96),(R Z7671 u104 104),(R u108 Z606 108)⟩,⟨Z1468,(R Z5006 u96 96),Z1468,Z1468⟩,⟨(R Z2477 u44 44),Z5837,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3195,(R Z6737 u94 94),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3413,(R Z6990 u94 94),(R u1 Z102 1)⟩,⟨(R u15 Z767 15),Z4468,(R Z7830 u104 104),(R u15 Z767 15)⟩,⟨Z1891,Z5328,Z1891,Z1891⟩,⟨(R u49 Z2701 49),Z6088,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z287,Z3637,Z7133,Z287⟩,⟨(R u24 Z1091 24),Z4754,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2105,Z5531,Z2105,Z2105⟩,⟨(R Z2906 u104 104),Z6440,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z484,Z3813,(R Z7571 u104 104),Z484⟩,⟨(R u82 Z1323 82),Z4889,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2342,Z5693,Z2342,Z2342⟩,⟨Z3068,Z6619,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z648 79),(R Z4096 u106 106),(R Z7696 u94 94),(R u79 Z648 79)⟩,⟨Z1507,(R Z5041 u106 106),Z1507,Z1507⟩,⟨(R u113 Z2528 113),Z5854,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R Z3225 u94 94),Z6819,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3463,Z7015,(R Z162 u20 20)⟩,⟨(R u84 (R u82 Z905 82) 84),(R Z4548 u96 96),(R u84 (R u82 Z905 82) 84),(R u84 (R u82 Z905 82) 84)⟩,⟨(R u38 Z1932 38),Z5350,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u38 Z2761 38),Z6139,(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R u79 Z341 79),Z3675,Z7162,(R u79 Z341 79)⟩,⟨(R (R (R u87 Z1180 87) u88 88) u95 95),Z4793,(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R (R u87 Z1180 87) u88 88) u95 95)⟩,⟨Z2144,(R Z5571 u106 106),Z2144,Z2144⟩,⟨(R u113 Z2947 113),Z6492,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z518 15),Z3861,(R Z7612 u104 104),(R u15 Z518 15)⟩,⟨(R Z1388 u95 95),Z4915,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u38 Z2359 38),(R (R Z5736 u96 96) u106 106),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3108,Z6659,Z3108,Z3108⟩⟩,⟨⟨Z694,Z4168,(R Z7728 u94 94),Z694⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5076,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2569 113),Z5872,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3249 127),Z6847,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3255 127),(R Z6868 u104 104),(R u1 Z4 1)⟩,⟨Z704,Z4188,(R Z7734 u104 104),Z704⟩,⟨Z1629,Z5083,Z1629,Z1629⟩,⟨(R u113 (R u82 Z2574 82) 113),Z5956,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩⟩,⟨⟨(R u84 Z173 84),Z3501,(R Z7021 u104 104),(R u84 Z173 84)⟩,⟨Z917,Z4632,Z917,Z917⟩,⟨(R u38 Z1937 38),Z5359,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u38 Z2773 38),Z6148,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u24 Z359 24),Z3684,Z7172,(R u24 Z359 24)⟩,⟨(R u24 Z1202 24),Z4798,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2155,Z5577,Z2155,Z2155⟩,⟨(R u113 Z2958 113),(R Z6504 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z544 79),Z3868,Z7628,(R u79 Z544 79)⟩,⟨Z1394,Z4939,Z1394,Z1394⟩,⟨Z2364,(R Z5741 u96 96),Z2364,Z2364⟩,⟨(R u108 Z3116 108),Z6668,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u127 Z3291 127),(R Z6925 u104 104),(R u65 Z30 65)⟩,⟨(R u15 Z731 15),Z4304,Z7756,(R u15 Z731 15)⟩,⟨Z1784,Z5134,Z1784,Z1784⟩,⟨(R u113 Z2634 113),Z6019,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3555,Z7078,(R u1 Z200 1)⟩,⟨(R u84 Z1006 84),Z4688,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1989,Z5395,Z1989,Z1989⟩,⟨(R u63 Z2808 63),Z6264,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z415 1),Z3733,(R Z7381 u104 104),(R u1 Z415 1)⟩,⟨Z1271,Z4836,Z1271,Z1271⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z5607 u96 96),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z2990,Z6548,Z2990,Z2990⟩⟩,⟨⟨(R Z587 u44 44),Z3954,Z7648,(R Z587 u44 44)⟩,⟨Z1430,(R Z4980 u96 96),Z1430,Z1430⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5822 u106 106),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3162 127),Z6716,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3327,Z6976,(R u65 Z68 65)⟩,⟨(R u79 Z755 79),Z4416,Z7804,(R u79 Z755 79)⟩,⟨(R u100 Z1854 100),(R Z5176 u106 106),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u84 Z2682 84),Z6064,(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨Z247,Z3598,Z7117,Z247⟩,⟨(R u87 Z1064 87),Z4739,(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨Z2040,Z5415,Z2040,Z2040⟩,⟨(R u24 Z2863 24),Z6340,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨Z463,Z3769,Z7447,Z463⟩,⟨Z1298,(R Z4876 u106 106),Z1298,Z1298⟩,⟨Z2318,(R Z5657 u96 96),Z2318,Z2318⟩,⟨(R u63 Z3025 63),Z6592,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z618,Z4036,Z7684,Z618⟩,⟨(R (R Z1494 u94 94) u95 95),(R Z5029 u106 106),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R Z2504 u104 104),(R Z5842 u106 106),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3200,(R Z6782 u94 94),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3433,Z6995,(R u65 Z117 65)⟩,⟨(R u79 Z789 79),Z4496,Z7841,(R u79 Z789 79)⟩,⟨(R Z1919 u102 102),Z5337,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2719 49),Z6099,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z297 u102 102),Z3645,(R Z7145 u104 104),(R Z297 u102 102)⟩,⟨(R u82 Z1109 82),Z4762,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2122,(R Z5538 u96 96),Z2122,Z2122⟩,⟨(R (R Z2911 u88 88) u104 104),Z6455,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨Z496,Z3829,(R Z7584 u94 94),Z496⟩,⟨(R u82 Z1334 82),Z4895,(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2348,Z5707,Z2348,Z2348⟩,⟨Z3089,Z6628,Z3089,Z3089⟩⟩,⟨⟨(R u79 Z660 79),Z4116,(R Z7706 u94 94),(R u79 Z660 79)⟩,⟨Z1512,Z5046,Z1512,Z1512⟩,⟨(R u113 Z2535 113),Z5859,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3232 63),Z6828,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 (R Z3263 u95 95) 127),Z6881,(R u1 Z9 1)⟩,⟨Z712,Z4264,(R Z7741 u104 104),Z712⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5087,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2594,Z5971,Z2594,Z2594⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),Z3517,Z7033,(R u100 (R u84 Z177 84) 100)⟩,⟨(R u87 (R u84 Z948 84) 87),Z4648,(R u87 (R u84 Z948 84) 87),(R u87 (R u84 Z948 84) 87)⟩,⟨(R u38 Z1941 38),(R Z5365 u96 96),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2788,Z6160,Z2788,Z2788⟩⟩,⟨⟨(R u24 Z372 24),Z3691,Z7331,(R u24 Z372 24)⟩,⟨(R u24 (R Z1206 u23 23) 24),Z4818,(R u24 (R Z1206 u23 23) 24),(R u24 (R Z1206 u23 23) 24)⟩,⟨(R Z2212 u44 44),Z5581,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2968,(R Z6524 u94 94),Z2968,Z2968⟩⟩,⟨⟨(R u79 Z555 79),Z3875,Z7632,(R u79 Z555 79)⟩,⟨Z1400,Z4946,Z1400,Z1400⟩,⟨(R u38 Z2368 38),(R Z5745 u96 96),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3125 63),Z6692,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 Z3296 127),Z6936,(R u1 Z36 1)⟩,⟨(R u15 Z735 15),Z4312,Z7764,(R u15 Z735 15)⟩,⟨(R Z1788 u36 36),(R Z5140 u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2647,Z6025,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z212 1),Z3561,Z7097,(R u1 Z212 1)⟩,⟨(R (R u84 Z1021 84) u88 88),Z4704,(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨Z2015,(R Z5400 u106 106),Z2015,Z2015⟩,⟨(R Z2829 u23 23),Z6272,(R Z2829 u23 23),(R Z2829 u23 23)⟩⟩,⟨⟨(R u65 Z437 65),Z3739,Z7422,(R u65 Z437 65)⟩,⟨Z1280,Z4845,Z1280,Z1280⟩,⟨(R u108 (R u100 Z2286 100) 108),Z5630,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨Z3002,Z6560,Z3002,Z3002⟩⟩,⟨⟨Z593,Z3987,Z7659,Z593⟩,⟨(R Z1443 u96 96),Z4989,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5827,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3166 127),Z6722,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨Z88,Z3353,Z6981,Z88⟩,⟨(R u15 Z760 15),Z4440,Z7814,(R u15 Z760 15)⟩,⟨(R (R u100 Z1867 100) u104 104),Z5180,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u84 Z2688 84),Z6072,(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨(R u38 Z267 38),Z3615,(R Z7124 u94 94),(R u38 Z267 38)⟩,⟨(R u24 Z1078 24),Z4745,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2050,(R Z5514 u106 106),Z2050,Z2050⟩,⟨Z2871,Z6412,Z2871,Z2871⟩⟩,⟨⟨Z474,Z3793,Z7457,Z474⟩,⟨Z1307,Z4882,Z1307,Z1307⟩,⟨Z2328,(R Z5662 u96 96),Z2328,Z2328⟩,⟨(R u127 Z3050 127),Z6600,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4052,(R Z7688 u94 94),(R u15 Z622 15)⟩,⟨(R Z1499 u95 95),Z5033,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2515 49),(R Z5847 u106 106),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3209,(R Z6807 u94 94),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3451,Z7000,(R u65 Z128 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4512,Z7852,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1925 38),(R Z5341 u96 96),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u113 Z2733 113),Z6120,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3661,(R Z7152 u104 104),(R u15 Z309 15)⟩,⟨(R u87 Z1167 87),Z4767,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨(R Z2131 u106 106),(R Z5559 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u49 Z2921 49),(R Z6467 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z506,Z3843,Z7593,Z506⟩,⟨Z1350,Z4900,Z1350,Z1350⟩,⟨Z2352,(R Z5729 u96 96),Z2352,Z2352⟩,⟨(R Z3096 u44 44),(R Z6640 u104 104),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z683,Z4140,(R (R Z7712 u94 94) u104 104),Z683⟩,⟨Z1516,Z5051,Z1516,Z1516⟩,⟨(R u49 Z2542 49),Z5863,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3237 63),(R Z6837 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 Z3267 63),(R Z6890 u94 94),(R u65 Z19 65)⟩,⟨(R Z720 u94 94),(R Z4272 u96 96),Z7746,(R Z720 u94 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5111,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2598 49),Z5991,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u100 Z182 100),Z3525,Z7058,(R u100 Z182 100)⟩,⟨(R u84 Z952 84),(R Z4657 u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u38 Z1945 38),(R Z5369 u96 96),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨Z2797,Z6168,Z2797,Z2797⟩⟩,⟨⟨(R Z400 u88 88),Z3703,(R Z7351 u94 94),(R Z400 u88 88)⟩,⟨Z1257,Z4822,Z1257,Z1257⟩,⟨(R u108 Z2219 108),Z5585,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z2978,(R Z6532 u94 94),Z2978,Z2978⟩⟩,⟨⟨Z565,Z3880,(R Z7637 u94 94),Z565⟩,⟨Z1407,Z4951,Z1407,Z1407⟩,⟨Z2390,(R Z5749 u96 96),Z2390,Z2390⟩,⟨(R u63 Z3138 63),Z6700,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3318,Z6959,(R u1 Z42 1)⟩,⟨(R u79 Z743 79),Z4392,Z7768,(R u79 Z743 79)⟩,⟨(R u100 Z1799 100),(R Z5145 u96 96),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2669 u20 20),Z6040,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R u65 Z226 65),Z3575,Z7106,(R u65 Z226 65)⟩,⟨(R Z1046 u23 23),Z4720,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R Z2027 u104 104),Z5405,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 (R u87 Z2841 87) 127),Z6288,(R u127 (R u87 Z2841 87) 127),(R u127 (R u87 Z2841 87) 127)⟩⟩,⟨⟨(R u65 Z447 65),Z3759,(R Z7434 u94 94),(R u65 Z447 65)⟩,⟨(R Z1286 u81 81),(R Z4851 u96 96),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2295,Z5639,Z2295,Z2295⟩,⟨(R Z3012 u106 106),Z6567,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u108 Z601 108),Z4004,(R Z7667 u104 104),(R u108 Z601 108)⟩,⟨Z1454,Z5001,Z1454,Z1454⟩,⟨Z2468,Z5834,Z2468,Z2468⟩,⟨Z3188,Z6728,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3378,(R Z6986 u94 94),(R u1 Z92 1)⟩,⟨(R u15 Z764 15),Z4456,(R Z7822 u104 104),(R u15 Z764 15)⟩,⟨(R u38 Z1875 38),Z5189,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u100 (R u84 Z2692 84) 100),Z6079,(R u100 (R u84 Z2692 84) 100),(R u100 (R u84 Z2692 84) 100)⟩⟩,⟨⟨Z281,Z3620,Z7129,Z281⟩,⟨Z1085,Z4749,Z1085,Z1085⟩,⟨Z2095,(R Z5525 u106 106),Z2095,Z2095⟩,⟨Z2880,(R Z6424 u104 104),Z2880,Z2880⟩⟩,⟨⟨Z481,Z3800,Z7486,Z481⟩,⟨Z1317,(R Z4886 u106 106),Z1317,Z1317⟩,⟨Z2338,(R Z5689 u106 106),Z2338,Z2338⟩,⟨(R u127 Z3061 127),Z6608,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4076,(R Z7693 u94 94),(R u79 Z645 79)⟩,⟨Z1504,(R Z5038 u106 106),Z1504,Z1504⟩,⟨(R u113 Z2525 113),(R Z5851 u106 106),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3217,Z6816,Z3217,Z3217⟩⟩⟩,⟨⟨⟨Z141,Z3458,Z7010,Z141⟩,⟨(R u84 (R u82 Z902 82) 84),(R Z4536 u96 96),(R u84 (R u82 Z902 82) 84),(R u84 (R u82 Z902 82) 84)⟩,⟨(R u38 Z1929 38),Z5347,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2745 113),Z6131,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),Z3670,(R Z7157 u104 104),(R u87 (R u79 Z334 79) 87)⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),(R Z4788 u96 96),(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R (R u87 Z1176 87) u88 88) u95 95)⟩,⟨Z2141,(R Z5567 u106 106),Z2141,Z2141⟩,⟨(R u113 Z2940 113),Z6484,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z510 u106 106),Z3854,Z7604,(R Z510 u106 106)⟩,⟨Z1366,Z4905,Z1366,Z1366⟩,⟨(R u38 Z2356 38),(R (R Z5733 u96 96) u106 106),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3101,(R Z6648 u104 104),Z3101,Z3101⟩⟩,⟨⟨Z690,(R Z4148 u96 96),(R (R Z7717 u94 94) u104 104),Z690⟩,⟨Z1520,Z5056,Z1520,Z1520⟩,⟨(R u49 Z2547 49),Z5869,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3242 63),Z6842,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u63 Z3271 63),Z6899,(R u65 Z24 65)⟩,⟨(R u15 Z726 15),Z4296,(R Z7751 u104 104),(R u15 Z726 15)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5116 u96 96),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2622 113),(R Z6003 u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z3547,(R Z7071 u94 94),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 (R u82 Z999 82) 84),(R Z4672 u106 106),(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨Z1977,(R Z5390 u106 106),Z1977,Z1977⟩,⟨(R Z2803 u102 102),(R Z6252 u94 94),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3718,Z7356,(R (R Z404 u88 88) u104 104)⟩,⟨Z1264,(R Z4827 u96 96),Z1264,Z1264⟩,⟨Z2241,(R (R Z5601 u96 96) u106 106),Z2241,Z2241⟩,⟨Z2984,Z6540,Z2984,Z2984⟩⟩,⟨⟨Z576,Z3884,(R Z7642 u94 94),Z576⟩,⟨Z1423,Z4975,Z1423,Z1423⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z5817 u106 106),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3151 127),Z6708,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3322,(R Z6971 u94 94),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u79 Z748 79),Z4408,(R Z7799 u104 104),(R u79 Z748 79)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5168,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6059 u94 94),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z237 65),Z3591,(R Z7111 u104 104),(R u65 Z237 65)⟩,⟨(R u87 Z1053 87),Z4733,(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨(R u38 Z2033 38),Z5409,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u127 (R u87 Z2850 87) 127),Z6312,(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩⟩,⟨⟨Z455,Z3763,(R Z7443 u94 94),Z455⟩,⟨Z1291,(R Z4855 u96 96),Z1291,Z1291⟩,⟨Z2313,Z5650,Z2313,Z2313⟩,⟨(R Z3016 u106 106),(R Z6575 u104 104),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u108 Z607 108),Z4020,(R Z7672 u104 104),(R u108 Z607 108)⟩,⟨Z1469,(R Z5008 u96 96),Z1469,Z1469⟩,⟨Z2478,(R Z5838 u106 106),Z2478,Z2478⟩,⟨Z3196,Z6738,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3417,(R Z6991 u94 94),(R u1 Z103 1)⟩,⟨(R u15 Z768 15),(R Z4472 u96 96),(R Z7831 u104 104),(R u15 Z768 15)⟩,⟨Z1897,(R Z5329 u96 96),Z1897,Z1897⟩,⟨(R u49 Z2706 49),Z6091,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z290,Z3639,Z7134,Z290⟩,⟨(R u24 Z1092 24),Z4755,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2107,(R Z5534 u96 96),Z2107,Z2107⟩,⟨(R Z2907 u88 88),Z6443,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z485,Z3814,Z7575,Z485⟩,⟨Z1324,Z4890,Z1324,Z1324⟩,⟨Z2343,Z5694,Z2343,Z2343⟩,⟨Z3071,Z6620,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z656 79),Z4100,(R Z7697 u94 94),(R u79 Z656 79)⟩,⟨Z1508,Z5042,Z1508,Z1508⟩,⟨(R u113 Z2530 113),Z5855,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R Z3226 u94 94),Z6821,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3465,(R Z7016 u104 104),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 (R u82 Z906 82) 84),(R Z4552 u96 96),(R u84 (R u82 Z906 82) 84),(R u84 (R u82 Z906 82) 84)⟩,⟨(R u38 Z1933 38),Z5351,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u38 Z2765 38),Z6140,(R u38 Z2765 38),(R u38 Z2765 38)⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),Z3677,Z7167,(R u87 (R u79 Z343 79) 87)⟩,⟨(R (R u87 Z1181 87) u95 95),Z4794,(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,⟨Z2145,Z5572,Z2145,Z2145⟩,⟨(R u113 Z2952 113),(R Z6495 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z519 15),Z3863,(R Z7614 u104 104),(R u15 Z519 15)⟩,⟨(R Z1389 u95 95),Z4917,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2360,(R (R Z5737 u96 96) u106 106),Z2360,Z2360⟩,⟨(R u108 Z3109 108),Z6660,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z695,Z4172,(R Z7729 u94 94),Z695⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5077 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2570 113),Z5890,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3250 127),(R Z6856 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3257 127),Z6870,(R u1 Z5 1)⟩,⟨Z706,Z4260,Z7735,Z706⟩,⟨Z1659,Z5084,Z1659,Z1659⟩,⟨(R u113 Z2575 113),Z5959,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u100 Z174 100),Z3503,Z7023,(R u100 Z174 100)⟩,⟨(R (R Z939 u20 20) u23 23),Z4636,(R (R Z939 u20 20) u23 23),(R (R Z939 u20 20) u23 23)⟩,⟨(R u38 Z1938 38),Z5360,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2775,Z6155,Z2775,Z2775⟩⟩,⟨⟨(R u24 Z365 24),Z3686,(R Z7296 u94 94),(R u24 Z365 24)⟩,⟨(R u24 (R (R Z1203 u20 20) u23 23) 24),Z4813,(R u24 (R (R Z1203 u20 20) u23 23) 24),(R u24 (R (R Z1203 u20 20) u23 23) 24)⟩,⟨Z2156,Z5578,Z2156,Z2156⟩,⟨Z2961,(R (R Z6507 u94 94) u104 104),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z545 79),Z3869,Z7629,(R u79 Z545 79)⟩,⟨Z1395,(R Z4941 u96 96),Z1395,Z1395⟩,⟨(R u38 Z2365 38),(R Z5742 u96 96),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u108 Z3117 108),Z6671,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u127 Z3292 127),Z6930,(R u65 Z32 65)⟩,⟨(R u15 Z732 15),Z4305,Z7757,(R u15 Z732 15)⟩,⟨Z1785,Z5135,Z1785,Z1785⟩,⟨(R u113 Z2635 113),Z6020,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3557,Z7081,(R u1 Z201 1)⟩,⟨(R u84 (R u82 Z1010 82) 84),Z4692,(R u84 (R u82 Z1010 82) 84),(R u84 (R u82 Z1010 82) 84)⟩,⟨Z1998,(R Z5397 u106 106),Z1998,Z1998⟩,⟨(R u63 Z2811 63),(R Z6267 u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z423 1),Z3735,Z7387,(R u1 Z423 1)⟩,⟨Z1273,Z4837,Z1273,Z1273⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z5625 u106 106),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨Z2992,Z6555,Z2992,Z2992⟩⟩,⟨⟨(R Z588 u44 44),Z3976,Z7650,(R Z588 u44 44)⟩,⟨(R u84 Z1434 84),Z4983,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5823,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3163 127),Z6719,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3328,Z6978,(R u82 (R u65 Z69 65) 82)⟩,⟨(R (R u79 Z757 79) u95 95),Z4420,Z7806,(R (R u79 Z757 79) u95 95)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z5177 u106 106),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u100 (R u84 Z2683 84) 100),Z6067,(R u100 (R u84 Z2683 84) 100),(R u100 (R u84 Z2683 84) 100)⟩⟩,⟨⟨Z261,Z3602,(R Z7118 u94 94),Z261⟩,⟨(R u87 Z1065 87),(R Z4740 u96 96),(R u87 Z1065 87),(R u87 Z1065 87)⟩,⟨(R u38 Z2044 38),Z5416,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u24 Z2866 24),Z6404,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨Z471,Z3771,Z7449,Z471⟩,⟨Z1300,Z4879,Z1300,Z1300⟩,⟨Z2319,(R Z5659 u96 96),Z2319,Z2319⟩,⟨(R u63 Z3037 63),Z6595,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4040,Z7685,(R u15 Z619 15)⟩,⟨(R (R Z1495 u94 94) u95 95),Z5030,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u49 Z2509 49),(R Z5843 u106 106),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3201,Z6783,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3434,Z6997,(R u65 Z118 65)⟩,⟨(R u79 Z791 79),Z4500,Z7842,(R u79 Z791 79)⟩,⟨(R Z1920 u102 102),Z5338,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2727 113),Z6100,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z298 u102 102),Z3647,Z7146,(R Z298 u102 102)⟩,⟨Z1112,Z4764,Z1112,Z1112⟩,⟨Z2125,(R Z5539 u96 96),Z2125,Z2125⟩,⟨Z2912,Z6456,Z2912,Z2912⟩⟩,⟨⟨Z497,Z3830,(R Z7586 u94 94),Z497⟩,⟨(R Z1337 u94 94),Z4897,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2349,(R (R Z5725 u96 96) u106 106),Z2349,Z2349⟩,⟨(R Z3092 u44 44),(R Z6631 u104 104),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z669,Z4120,(R Z7708 u94 94),Z669⟩,⟨Z1513,Z5047,Z1513,Z1513⟩,⟨(R u113 Z2537 113),Z5860,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3233 63),(R Z6829 u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3264,Z6883,(R u1 Z12 1)⟩,⟨Z715,Z4268,Z7742,Z715⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5103,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2595 49),Z5984,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u84 Z179 84),Z3521,Z7034,(R u84 Z179 84)⟩,⟨(R u87 (R u84 Z949 84) 87),(R Z4652 u106 106),(R u87 (R u84 Z949 84) 87),(R u87 (R u84 Z949 84) 87)⟩,⟨(R u38 Z1942 38),(R (R Z5366 u96 96) u106 106),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2790,Z6163,Z2790,Z2790⟩⟩,⟨⟨Z375,Z3696,(R Z7336 u104 104),Z375⟩,⟨(R u24 (R (R Z1207 u20 20) u23 23) 24),(R Z4819 u106 106),(R u24 (R (R Z1207 u20 20) u23 23) 24),(R u24 (R (R Z1207 u20 20) u23 23) 24)⟩,⟨(R Z2214 u44 44),Z5582,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2972,(R Z6525 u94 94),Z2972,Z2972⟩⟩,⟨⟨(R u79 Z556 79),Z3876,(R Z7633 u94 94),(R u79 Z556 79)⟩,⟨Z1401,Z4948,Z1401,Z1401⟩,⟨Z2377,(R Z5746 u96 96),Z2377,Z2377⟩,⟨(R u63 Z3126 63),Z6695,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3298 127),(R Z6939 u104 104),(R u1 Z37 1)⟩,⟨(R u15 Z737 15),Z4372,Z7765,(R u15 Z737 15)⟩,⟨(R Z1789 u36 36),(R (R Z5141 u96 96) u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2652,Z6027,Z2652,Z2652⟩⟩,⟨⟨(R u1 Z213 1),Z3566,Z7099,(R u1 Z213 1)⟩,⟨Z1023,Z4708,Z1023,Z1023⟩,⟨Z2016,(R Z5401 u106 106),Z2016,Z2016⟩,⟨(R u127 Z2834 127),Z6280,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3741,(R Z7423 u94 94),(R u65 Z440 65)⟩,⟨(R Z1282 u81 81),Z4846,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u108 Z2287 108),(R Z5634 u106 106),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3004,Z6561,Z3004,Z3004⟩⟩,⟨⟨(R u108 Z595 108),Z3988,(R Z7660 u104 104),(R u108 Z595 108)⟩,⟨Z1447,(R Z4991 u96 96),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5828,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3177,Z6723,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3355,(R Z6982 u94 94),(R u1 Z89 1)⟩,⟨(R u15 Z761 15),(R Z4444 u106 106),Z7817,(R u15 Z761 15)⟩,⟨Z1871,Z5181,Z1871,Z1871⟩,⟨(R u100 (R u84 Z2689 84) 100),(R Z6073 u104 104),(R u100 (R u84 Z2689 84) 100),(R u100 (R u84 Z2689 84) 100)⟩⟩,⟨⟨Z268,Z3616,(R Z7125 u94 94),Z268⟩,⟨(R u24 Z1079 24),Z4746,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R Z2055 u36 36),Z5518,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u24 Z2872 24),Z6416,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z475,Z3794,Z7464,Z475⟩,⟨(R Z1312 u18 18),(R Z4883 u106 106),(R Z1312 u18 18),(R Z1312 u18 18)⟩,⟨Z2329,Z5682,Z2329,Z2329⟩,⟨(R u127 Z3051 127),(R Z6603 u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4060,(R Z7689 u94 94),(R u15 Z630 15)⟩,⟨Z1501,Z5034,Z1501,Z1501⟩,⟨(R u49 Z2516 49),(R Z5848 u106 106),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3211,Z6808,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3452,(R Z7002 u104 104),(R u65 Z129 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4524 u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1926 38),Z5344,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u113 Z2738 113),Z6123,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3663,(R Z7154 u104 104),(R u15 Z315 15)⟩,⟨(R u87 Z1168 87),Z4785,(R u87 Z1168 87),(R u87 Z1168 87)⟩,⟨(R Z2133 u106 106),Z5562,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u49 Z2929 49),(R Z6468 u104 104),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z507 u106 106),Z3845,Z7594,(R Z507 u106 106)⟩,⟨Z1362,Z4901,Z1362,Z1362⟩,⟨(R u38 Z2353 38),(R Z5730 u96 96),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R Z3097 u44 44),(R Z6643 u104 104),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z685,Z4144,(R (R Z7714 u94 94) u104 104),Z685⟩,⟨Z1517,Z5052,Z1517,Z1517⟩,⟨(R u49 Z2543 49),Z5864,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3238 63),(R Z6838 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u63 Z3268 63),Z6891,(R u65 Z20 65)⟩,⟨(R Z721 u94 94),Z4284,Z7747,(R Z721 u94 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5112,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2606 49),Z5992,(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z3528,Z7062,(R u100 (R u84 Z183 84) 100)⟩,⟨(R u87 Z960 87),(R Z4660 u106 106),(R u87 Z960 87),(R u87 Z960 87)⟩,⟨(R u38 Z1946 38),(R Z5370 u96 96),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R Z2800 u102 102),Z6236,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R Z401 u104 104),Z3704,(R Z7352 u94 94),(R Z401 u104 104)⟩,⟨Z1259,Z4823,Z1259,Z1259⟩,⟨(R u108 Z2223 108),Z5586,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2979,Z6535,Z2979,Z2979⟩⟩,⟨⟨Z567,Z3881,(R Z7639 u94 94),Z567⟩,⟨Z1410,Z4966,Z1410,Z1410⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z5750 u96 96),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u63 Z3139 63),Z6703,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3319,(R Z6960 u94 94),(R u1 Z44 1)⟩,⟨(R u79 Z744 79),(R Z4396 u106 106),Z7770,(R u79 Z744 79)⟩,⟨(R u100 Z1800 100),(R Z5146 u96 96),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6051,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z227 65),Z3578,(R Z7107 u94 94),(R u65 Z227 65)⟩,⟨Z1048,Z4724,Z1048,Z1048⟩,⟨(R Z2028 u104 104),Z5406,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2846 127),Z6292,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z449 65),Z3760,(R (R Z7437 u94 94) u104 104),(R u65 Z449 65)⟩,⟨(R Z1287 u81 81),(R (R Z4852 u96 96) u106 106),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2300,Z5640,Z2300,Z2300⟩,⟨Z3013,Z6568,Z3013,Z3013⟩⟩,⟨⟨Z602,(R Z4005 u96 96),(R Z7669 u104 104),Z602⟩,⟨Z1455,(R Z5004 u96 96),Z1455,Z1455⟩,⟨(R Z2475 u44 44),Z5835,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3190,Z6729,Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3395,(R Z6988 u94 94),(R u1 Z100 1)⟩,⟨(R u15 Z765 15),Z4460,(R Z7828 u104 104),(R u15 Z765 15)⟩,⟨Z1886,Z5190,Z1886,Z1886⟩,⟨(R u100 (R u84 Z2693 84) 100),Z6080,(R u100 (R u84 Z2693 84) 100),(R u100 (R u84 Z2693 84) 100)⟩⟩,⟨⟨Z284,Z3632,(R Z7130 u104 104),Z284⟩,⟨Z1086,Z4750,Z1086,Z1086⟩,⟨Z2096,Z5529,Z2096,Z2096⟩,⟨Z2886,Z6428,Z2886,Z2886⟩⟩,⟨⟨Z482,Z3810,Z7488,Z482⟩,⟨Z1318,(R Z4887 u106 106),Z1318,Z1318⟩,⟨Z2339,(R Z5690 u106 106),Z2339,Z2339⟩,⟨(R u127 Z3062 127),Z6615,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4080 u96 96),(R Z7694 u94 94),(R u79 Z646 79)⟩,⟨Z1505,(R Z5039 u106 106),Z1505,Z1505⟩,⟨(R u113 Z2526 113),(R Z5852 u106 106),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3220,Z6817,Z3220,Z3220⟩⟩⟩,⟨⟨⟨Z146,Z3460,Z7012,Z146⟩,⟨(R u84 (R u82 Z903 82) 84),(R Z4540 u96 96),(R u84 (R u82 Z903 82) 84),(R u84 (R u82 Z903 82) 84)⟩,⟨(R u38 Z1930 38),Z5348,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2750,Z6132,Z2750,Z2750⟩⟩,⟨⟨(R u79 Z335 79),Z3671,Z7159,(R u79 Z335 79)⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),Z4791,(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,⟨Z2142,(R Z5568 u106 106),Z2142,Z2142⟩,⟨(R u113 Z2943 113),Z6487,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z511 u106 106),Z3858,Z7608,(R Z511 u106 106)⟩,⟨Z1367,(R Z4910 u96 96),Z1367,Z1367⟩,⟨(R u38 Z2357 38),(R (R Z5734 u96 96) u106 106),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u108 Z3105 108),(R Z6651 u104 104),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z691,Z4160,(R Z7719 u94 94),Z691⟩,⟨Z1522,Z5074,Z1522,Z1522⟩,⟨(R u49 Z2549 49),Z5870,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3247 63),Z6844,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 Z3272 63),Z6900,(R u65 Z25 65)⟩,⟨(R u15 Z727 15),Z4300,(R Z7752 u104 104),(R u15 Z727 15)⟩,⟨Z1765,Z5124,Z1765,Z1765⟩,⟨(R u113 Z2624 113),(R Z6004 u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z3550,Z7072,(R u100 (R u84 Z187 84) 100)⟩,⟨(R u84 (R u82 Z1000 82) 84),Z4676,(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,⟨Z1978,Z5391,Z1978,Z1978⟩,⟨(R Z2804 u102 102),Z6255,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z406,Z3719,Z7360,Z406⟩,⟨Z1265,(R Z4831 u106 106),Z1265,Z1265⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z5604 u96 96),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨Z2986,(R Z6543 u104 104),Z2986,Z2986⟩⟩,⟨⟨Z577,Z3885,Z7644,Z577⟩,⟨Z1424,Z4976,Z1424,Z1424⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z5818 u106 106),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3152 127),Z6711,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3323,Z6972,(R u65 Z65 65)⟩,⟨(R u79 Z750 79),Z4412,(R Z7800 u104 104),(R u79 Z750 79)⟩,⟨(R u100 Z1848 100),(R Z5172 u106 106),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u100 Z2679 100),(R Z6060 u94 94),(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨(R u65 Z238 65),Z3593,Z7112,(R u65 Z238 65)⟩,⟨Z1057,Z4735,Z1057,Z1057⟩,⟨(R u38 Z2034 38),Z5412,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u127 (R u87 Z2852 87) 127),Z6319,(R u127 (R u87 Z2852 87) 127),(R u127 (R u87 Z2852 87) 127)⟩⟩,⟨⟨Z459,Z3764,Z7444,Z459⟩,⟨Z1292,(R Z4856 u96 96),Z1292,Z1292⟩,⟨Z2314,Z5651,Z2314,Z2314⟩,⟨(R Z3017 u106 106),(R Z6576 u104 104),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u108 Z610 108),(R Z4024 u106 106),Z7674,(R u108 Z610 108)⟩,⟨Z1470,(R Z5009 u96 96),Z1470,Z1470⟩,⟨(R Z2479 u44 44),(R Z5839 u106 106),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3197,Z6742,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3418,Z6992,(R u1 Z104 1)⟩,⟨(R u79 Z785 79),Z4484,(R Z7832 u104 104),(R u79 Z785 79)⟩,⟨Z1911,(R Z5333 u106 106),Z1911,Z1911⟩,⟨(R u49 Z2707 49),Z6092,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z294,Z3641,Z7135,Z294⟩,⟨Z1096,Z4756,Z1096,Z1096⟩,⟨Z2108,(R (R Z5535 u96 96) u106 106),Z2108,Z2108⟩,⟨(R (R Z2908 u88 88) u104 104),Z6445,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨Z486,Z3820,Z7577,Z486⟩,⟨(R u82 Z1328 82),Z4891,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2344,Z5701,Z2344,Z2344⟩,⟨Z3073,Z6623,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z657 79),Z4104,(R Z7703 u94 94),(R u79 Z657 79)⟩,⟨Z1509,Z5043,Z1509,Z1509⟩,⟨(R u113 Z2531 113),Z5856,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R Z3227 u94 94),(R Z6822 u104 104),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3467,(R Z7018 u104 104),(R (R Z165 u20 20) u36 36)⟩,⟨(R u82 Z907 82),(R Z4621 u106 106),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u38 Z1934 38),(R Z5352 u96 96),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u38 Z2767 38),(R Z6143 u104 104),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u79 Z344 79),Z3680,Z7169,(R u79 Z344 79)⟩,⟨(R u24 Z1196 24),Z4795,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2146,Z5573,Z2146,Z2146⟩,⟨(R u113 Z2953 113),(R Z6496 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z531 15),Z3864,(R Z7616 u104 104),(R u15 Z531 15)⟩,⟨(R Z1390 u95 95),Z4918,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2361,(R Z5738 u96 96),Z2361,Z2361⟩,⟨(R u108 Z3111 108),Z6663,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z696,Z4176,(R Z7730 u94 94),Z696⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5080,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z5918,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨(R u127 Z3251 127),Z6861,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 Z3258 127),Z6873,(R u1 Z6 1)⟩,⟨Z708,Z4261,Z7739,Z708⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5085,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z5967,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩⟩,⟨⟨(R u84 Z175 84),Z3505,Z7026,(R u84 Z175 84)⟩,⟨(R (R Z940 u20 20) u23 23),Z4640,(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨(R u38 Z1939 38),Z5361,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2781,Z6156,Z2781,Z2781⟩⟩,⟨⟨Z366,Z3688,Z7305,Z366⟩,⟨(R u24 (R (R Z1204 u20 20) u23 23) 24),Z4814,(R u24 (R (R Z1204 u20 20) u23 23) 24),(R u24 (R (R Z1204 u20 20) u23 23) 24)⟩,⟨Z2189,Z5579,Z2189,Z2189⟩,⟨Z2965,(R Z6519 u94 94),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z550 79),Z3873,Z7630,(R u79 Z550 79)⟩,⟨Z1397,Z4944,Z1397,Z1397⟩,⟨(R u38 Z2366 38),(R Z5743 u96 96),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3119,Z6672,Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R u127 Z3293 127),Z6934,(R (R u65 Z34 65) u81 81)⟩,⟨(R u15 Z733 15),Z4307,Z7758,(R u15 Z733 15)⟩,⟨(R Z1786 u36 36),Z5136,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2636 113),Z6023,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3559,Z7095,(R u1 Z206 1)⟩,⟨(R u84 (R u82 Z1011 82) 84),Z4696,(R u84 (R u82 Z1011 82) 84),(R u84 (R u82 Z1011 82) 84)⟩,⟨Z2001,(R Z5398 u106 106),Z2001,Z2001⟩,⟨(R u63 Z2814 63),(R Z6268 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z426 1),Z3737,(R Z7412 u94 94),(R u1 Z426 1)⟩,⟨Z1274,(R Z4838 u96 96),Z1274,Z1274⟩,⟨(R u108 Z2278 108),Z5628,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z2995,Z6556,Z2995,Z2995⟩⟩,⟨⟨(R Z590 u44 44),Z3980,Z7651,(R Z590 u44 44)⟩,⟨(R u84 Z1435 84),(R Z4984 u106 106),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5824,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3164 127),(R Z6720 u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3351,Z6979,(R u65 Z70 65)⟩,⟨Z758,Z4424,Z7807,Z758⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5178,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u84 Z2686 84),Z6068,(R u84 Z2686 84),(R u84 Z2686 84)⟩⟩,⟨⟨(R u38 Z262 38),Z3613,(R Z7120 u94 94),(R u38 Z262 38)⟩,⟨(R Z1074 u81 81),Z4743,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u38 Z2045 38),Z5417,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u24 Z2869 24),(R Z6408 u94 94),(R u24 Z2869 24),(R u24 Z2869 24)⟩⟩,⟨⟨Z472,Z3773,Z7450,Z472⟩,⟨Z1301,Z4880,Z1301,Z1301⟩,⟨Z2326,(R Z5660 u96 96),Z2326,Z2326⟩,⟨(R u127 Z3045 127),Z6596,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4044,Z7686,(R u15 Z620 15)⟩,⟨(R (R Z1496 u94 94) u95 95),Z5031,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u49 Z2511 49),(R Z5844 u106 106),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3203,Z6791,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3437,Z6998,(R u65 Z126 65)⟩,⟨(R u79 Z793 79),Z4504,Z7850,(R u79 Z793 79)⟩,⟨(R Z1922 u102 102),Z5339,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2731 113),Z6108,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z299 u102 102),Z3649,Z7148,(R Z299 u102 102)⟩,⟨(R u82 Z1121 82),Z4765,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2128,(R Z5540 u96 96),Z2128,Z2128⟩,⟨(R u49 Z2917 49),Z6460,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z499,Z3831,(R Z7587 u94 94),Z499⟩,⟨Z1341,Z4898,Z1341,Z1341⟩,⟨(R u38 Z2350 38),(R Z5726 u96 96),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R Z3094 u44 44),(R Z6632 u104 104),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z671,Z4128,(R Z7710 u94 94),Z671⟩,⟨Z1514,Z5048,Z1514,Z1514⟩,⟨(R u113 (R Z2540 u81 81) 113),Z5861,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u63 Z3234 63),(R (R Z6832 u94 94) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u63 Z3265 63),Z6886,(R u1 Z14 1)⟩,⟨(R Z718 u94 94),(R Z4269 u96 96),Z7744,(R Z718 u94 94)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5104 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2596 49),(R Z5987 u94 94),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u100 Z180 100),Z3522,Z7036,(R u100 Z180 100)⟩,⟨(R u87 (R u84 Z950 84) 87),(R Z4653 u106 106),(R u87 (R u84 Z950 84) 87),(R u87 (R u84 Z950 84) 87)⟩,⟨(R u38 Z1943 38),(R Z5367 u96 96),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2792,Z6164,Z2792,Z2792⟩⟩,⟨⟨Z380,Z3697,(R Z7343 u94 94),Z380⟩,⟨Z1235,Z4820,Z1235,Z1235⟩,⟨(R u108 Z2217 108),Z5583,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2976,(R Z6527 u94 94),Z2976,Z2976⟩⟩,⟨⟨(R u79 Z557 79),Z3878,(R Z7635 u94 94),(R u79 Z557 79)⟩,⟨Z1404,Z4949,Z1404,Z1404⟩,⟨Z2378,(R Z5747 u96 96),Z2378,Z2378⟩,⟨(R u63 Z3127 63),Z6696,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3316 u96 96),Z6943,(R u1 Z39 1)⟩,⟨(R u15 Z741 15),Z4376,Z7766,(R u15 Z741 15)⟩,⟨(R u100 Z1796 100),(R Z5143 u96 96),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2658,Z6031,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z221 65),Z3569,(R Z7100 u104 104),(R u65 Z221 65)⟩,⟨(R Z1044 u23 23),Z4712,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2019,(R Z5402 u106 106),Z2019,Z2019⟩,⟨(R u127 Z2837 127),Z6283,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z441 65),Z3756,(R Z7427 u104 104),(R u65 Z441 65)⟩,⟨(R Z1283 u81 81),Z4847,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R u108 (R u100 Z2288 100) 108),(R Z5636 u106 106),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨Z3006,Z6563,Z3006,Z3006⟩⟩,⟨⟨Z599,Z3996,Z7663,Z599⟩,⟨Z1452,(R Z4995 u106 106),Z1452,Z1452⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5832,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3182,(R Z6724 u104 104),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3357,(R Z6984 u94 94),(R u1 Z90 1)⟩,⟨(R u15 Z762 15),Z4448,(R Z7819 u104 104),(R u15 Z762 15)⟩,⟨(R u38 Z1873 38),Z5182,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u100 Z2690 100),(R Z6075 u104 104),(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨Z275,Z3618,(R Z7126 u94 94),Z275⟩,⟨(R u24 Z1080 24),Z4747,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2083,Z5519,Z2083,Z2083⟩,⟨(R u24 Z2875 24),Z6419,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z478,Z3795,(R Z7470 u104 104),Z478⟩,⟨(R Z1314 u18 18),(R Z4884 u106 106),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2330,Z5683,Z2330,Z2330⟩,⟨(R u127 Z3056 127),(R Z6604 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4068,(R (R Z7690 u94 94) u104 104),(R u15 Z634 15)⟩,⟨Z1502,(R Z5036 u106 106),Z1502,Z1502⟩,⟨(R u49 Z2517 49),(R Z5849 u106 106),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3214,(R Z6811 u104 104),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3454,Z7008,(R u65 Z130 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4528 u96 96) u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1927 38),(R Z5345 u106 106),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2743 113),Z6124,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3665,(R Z7155 u104 104),(R u15 Z318 15)⟩,⟨(R u87 Z1171 87),Z4786,(R u87 Z1171 87),(R u87 Z1171 87)⟩,⟨(R Z2134 u106 106),Z5563,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u49 Z2930 49),Z6472,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z508 u106 106),Z3847,Z7595,(R Z508 u106 106)⟩,⟨Z1363,Z4902,Z1363,Z1363⟩,⟨Z2354,(R Z5731 u96 96),Z2354,Z2354⟩,⟨Z3099,(R Z6644 u104 104),Z3099,Z3099⟩⟩,⟨⟨Z688,(R Z4145 u96 96),(R (R Z7715 u94 94) u104 104),Z688⟩,⟨Z1518,Z5054,Z1518,Z1518⟩,⟨(R u49 Z2544 49),Z5867,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3239 63),Z6840,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 Z3269 63),(R Z6894 u104 104),(R u65 Z21 65)⟩,⟨(R Z722 u94 94),(R Z4288 u106 106),(R Z7748 u104 104),(R Z722 u94 94)⟩,⟨Z1712,Z5113,Z1712,Z1712⟩,⟨(R u49 Z2610 49),Z5996,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u84 Z184 84),Z3545,Z7066,(R u84 Z184 84)⟩,⟨(R u87 Z961 87),(R Z4664 u106 106),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u38 Z1948 38),(R Z5371 u96 96),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨Z2801,Z6244,Z2801,Z2801⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3706,Z7354,(R (R Z402 u88 88) u104 104)⟩,⟨Z1260,Z4824,Z1260,Z1260⟩,⟨(R u108 Z2224 108),(R Z5587 u96 96),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z2980,Z6536,Z2980,Z2980⟩⟩,⟨⟨Z568,Z3882,(R Z7640 u94 94),Z568⟩,⟨Z1413,(R Z4968 u96 96),Z1413,Z1413⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z5751 u96 96),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u63 Z3140 63),Z6704,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3320,(R Z6964 u104 104),(R u65 Z62 65)⟩,⟨(R u79 Z746 79),Z4400,(R Z7780 u104 104),(R u79 Z746 79)⟩,⟨Z1808,(R Z5147 u96 96),Z1808,Z1808⟩,⟨(R (R Z2671 u20 20) u36 36),Z6052,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z232 65),Z3579,Z7108,(R u65 Z232 65)⟩,⟨(R u87 Z1051 87),Z4728,(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z2029,Z5407,Z2029,Z2029⟩,⟨(R u127 (R u87 Z2847 87) 127),(R Z6308 u94 94),(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩⟩,⟨⟨(R u65 Z450 65),Z3761,(R Z7441 u94 94),(R u65 Z450 65)⟩,⟨Z1288,(R Z4853 u96 96),Z1288,Z1288⟩,⟨Z2303,Z5643,Z2303,Z2303⟩,⟨(R Z3014 u106 106),Z6571,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u108 Z604 108),(R Z4007 u96 96),(R Z7670 u104 104),(R u108 Z604 108)⟩,⟨Z1466,(R (R Z5005 u96 96) u106 106),Z1466,Z1466⟩,⟨(R Z2476 u44 44),Z5836,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3194,Z6730,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3412,(R Z6989 u94 94),(R u1 Z101 1)⟩,⟨(R u15 Z766 15),Z4464,(R Z7829 u104 104),(R u15 Z766 15)⟩,⟨Z1887,Z5327,Z1887,Z1887⟩,⟨Z2700,Z6087,Z2700,Z2700⟩⟩,⟨⟨Z285,Z3633,Z7131,Z285⟩,⟨(R u24 Z1090 24),Z4752,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2104,Z5530,Z2104,Z2104⟩,⟨Z2896,Z6436,Z2896,Z2896⟩⟩,⟨⟨Z483,Z3811,(R Z7567 u94 94),Z483⟩,⟨(R u82 Z1322 82),(R Z4888 u106 106),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2341,(R Z5692 u106 106),Z2341,Z2341⟩,⟨(R u127 Z3063 127),Z6616,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4092,(R Z7695 u94 94),(R u79 Z647 79)⟩,⟨Z1506,(R Z5040 u106 106),Z1506,Z1506⟩,⟨(R u113 Z2527 113),Z5853,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3224,(R Z6818 u94 94),Z3224,Z3224⟩⟩⟩,⟨⟨⟨Z152,Z3462,Z7014,Z152⟩,⟨(R u84 (R u82 Z904 82) 84),(R Z4544 u96 96),(R u84 (R u82 Z904 82) 84),(R u84 (R u82 Z904 82) 84)⟩,⟨(R u38 Z1931 38),Z5349,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2753,Z6136,Z2753,Z2753⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z3672,Z7160,(R u87 (R u79 Z340 79) 87)⟩,⟨(R (R (R u87 Z1179 87) u88 88) u95 95),(R Z4792 u106 106),(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R (R u87 Z1179 87) u88 88) u95 95)⟩,⟨Z2143,(R Z5569 u106 106),Z2143,Z2143⟩,⟨(R u113 Z2946 113),Z6488,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z512,Z3860,Z7611,Z512⟩,⟨Z1370,(R Z4914 u106 106),Z1370,Z1370⟩,⟨Z2358,(R (R Z5735 u96 96) u106 106),Z2358,Z2358⟩,⟨(R u108 Z3107 108),(R Z6652 u104 104),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z693,(R Z4164 u106 106),(R Z7722 u94 94),Z693⟩,⟨Z1525,Z5075,Z1525,Z1525⟩,⟨(R u113 Z2568 113),Z5871,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3248 127),Z6846,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u63 Z3273 63),(R Z6921 u94 94),(R u65 Z27 65)⟩,⟨(R u15 Z728 15),Z4301,(R Z7753 u104 104),(R u15 Z728 15)⟩,⟨Z1782,(R Z5127 u96 96),Z1782,Z1782⟩,⟨(R u113 Z2632 113),Z6007,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z194,Z3551,Z7074,Z194⟩,⟨(R u84 Z1004 84),Z4680,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1983,Z5393,Z1983,Z1983⟩,⟨(R Z2805 u102 102),Z6256,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u1 Z411 1),Z3722,Z7361,(R u1 Z411 1)⟩,⟨Z1267,Z4834,Z1267,Z1267⟩,⟨(R u108 Z2274 108),(R Z5605 u96 96),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z2987,(R Z6544 u104 104),Z2987,Z2987⟩⟩,⟨⟨Z579,Z3886,(R Z7645 u104 104),Z579⟩,⟨(R u84 Z1428 84),Z4977,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2401,(R Z5819 u106 106),Z2401,Z2401⟩,⟨(R u127 Z3153 127),Z6712,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3324,Z6974,(R u65 Z66 65)⟩,⟨(R u79 Z751 79),Z4413,(R Z7801 u104 104),(R u79 Z751 79)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z5174 u106 106),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u84 Z2680 84),Z6061,(R u84 Z2680 84),(R u84 Z2680 84)⟩⟩,⟨⟨(R u65 Z239 65),Z3595,Z7115,(R u65 Z239 65)⟩,⟨Z1058,Z4737,Z1058,Z1058⟩,⟨Z2038,Z5413,Z2038,Z2038⟩,⟨Z2859,(R Z6323 u104 104),Z2859,Z2859⟩⟩,⟨⟨Z460,Z3765,Z7445,Z460⟩,⟨Z1294,(R Z4857 u96 96),Z1294,Z1294⟩,⟨Z2315,(R Z5655 u96 96),Z2315,Z2315⟩,⟨Z3018,Z6580,Z3018,Z3018⟩⟩,⟨⟨(R u108 Z611 108),Z4028,Z7677,(R u108 Z611 108)⟩,⟨Z1471,(R Z5010 u96 96),Z1471,Z1471⟩,⟨(R u108 Z2492 108),(R Z5840 u106 106),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3198,Z6746,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3420,Z6993,(R u65 Z115 65)⟩,⟨(R u79 Z786 79),(R Z4488 u106 106),Z7838,(R u79 Z786 79)⟩,⟨Z1912,Z5334,Z1912,Z1912⟩,⟨(R u49 Z2713 49),Z6095,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3642,Z7136,(R Z295 u102 102)⟩,⟨(R Z1101 u18 18),(R Z4757 u96 96),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2109,(R Z5536 u96 96),Z2109,Z2109⟩,⟨(R (R Z2909 u88 88) u104 104),Z6447,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z488,Z3823,(R Z7578 u94 94),Z488⟩,⟨(R u82 Z1329 82),Z4893,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z2345,Z5704,Z2345,Z2345⟩,⟨Z3082,Z6624,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z658 79),Z4108,(R Z7704 u94 94),(R u79 Z658 79)⟩,⟨Z1510,Z5044,Z1510,Z1510⟩,⟨(R u113 Z2532 113),Z5857,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R Z3228 u94 94),Z6825,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3498,(R Z7019 u104 104),(R (R Z166 u20 20) u36 36)⟩,⟨(R u82 Z908 82),(R Z4624 u106 106),(R u82 Z908 82),(R u82 Z908 82)⟩,⟨(R u38 Z1935 38),(R Z5356 u106 106),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2768,(R Z6144 u104 104),Z2768,Z2768⟩⟩,⟨⟨(R u87 (R u79 Z346 79) 87),Z3682,Z7170,(R u87 (R u79 Z346 79) 87)⟩,⟨(R u24 Z1197 24),Z4796,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2153,Z5574,Z2153,Z2153⟩,⟨(R u113 Z2955 113),(R Z6500 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z539 79),Z3865,(R Z7617 u104 104),(R u79 Z539 79)⟩,⟨(R Z1392 u95 95),Z4919,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u38 Z2362 38),(R Z5739 u96 96),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u108 Z3113 108),Z6664,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z697,Z4180,(R Z7731 u94 94),Z697⟩,⟨(R u24 Z1617 24),(R Z5081 u106 106),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2572 113),Z5942,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3253 127),(R Z6866 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41214 ok41214)
