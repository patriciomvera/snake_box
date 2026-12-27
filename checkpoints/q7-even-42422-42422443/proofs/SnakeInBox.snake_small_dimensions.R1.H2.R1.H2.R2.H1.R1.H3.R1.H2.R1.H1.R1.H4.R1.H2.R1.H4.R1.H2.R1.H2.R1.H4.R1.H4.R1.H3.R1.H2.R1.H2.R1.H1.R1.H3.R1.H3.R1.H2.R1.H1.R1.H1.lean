import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s35861 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408193) (lf 1098986069003108388) (lf 57349)) (node (lf 1368103) (lf 6862891436130552741904) (lf 1368103) (lf 1368103)) (node (lf 15772278987) (lf 113262583201856) (lf 15772278987) (lf 15772278987)) (node (lf 68727060930667) (lf 972882535221231672) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5033517067) (lf 3178861) (lf 127555295051826) (lf 5033517067)) (node (lf 59926403964965) (lf 8264916049926136627228) (lf 59926403964965) (lf 59926403964965)) (node (lf 14564237461) (lf 113257751363656) (lf 14564237461) (lf 14564237461)) (node (lf 1675407238955417700) (lf 990866690986508296) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 1220755) (lf 1135014318951071772) (lf 8117414170323392626744) (lf 1220755)) (node (lf 1405189058732695592) (lf 95668786282536) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 1567320846287716380) (lf 105012488142856) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 141304224719069) (lf 12616957964) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 51131384569877) (lf 16107044899) (lf 8560280160873489334360) (lf 51131384569877)) (node (lf 96718788228421268288241696) (lf 864785691287486508) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1876069) (lf 134155384815652) (lf 1876069) (lf 1876069)) (node (lf 3178761) (lf 115458653700116) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1204363) (lf 3342663) (lf 1044953867785797668) (lf 1204363)) (node (lf 8486322021408760414342) (lf 8043555114444149587984) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12322920488879339913230) (lf 123159127523406) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7449927759) (lf 1004418178912763974) (lf 7449927759) (lf 7449927759))) (node (node (lf 1171471) (lf 3277173) (lf 118759872987196) (lf 1171471)) (node (lf 11142328850567594819598) (lf 7084369465202851627036) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 47834326425623) (lf 8043744299713359953998) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577781943) (lf 118756383326216) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429642899) (lf 11544059948) (lf 9002920936257845018680) (lf 14429642899)) (node (lf 138001394393259) (lf 8264961092519480180776) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103322218653) (lf 122609103093772) (lf 139103322218653) (lf 139103322218653)) (node (lf 1007711) (lf 882806686598234124) (lf 1007711) (lf 1007711))) (node (node (lf 221199) (lf 927843788759089210) (lf 221199) (lf 221199)) (node (lf 1630403) (lf 8265105209906579554348) (lf 1630403) (lf 1630403)) (node (lf 7449944167) (lf 14966669354) (lf 7449944167) (lf 7449944167)) (node (lf 3522833) (lf 8560262109091584475156) (lf 3522833) (lf 3522833)))) (node (node (node (lf 10000343173) (lf 3227987) (lf 127554489745446) (lf 10000343173)) (node (lf 128105521160359) (lf 7084387473004291375120) (lf 128105521160359) (lf 128105521160359)) (node (lf 16175079569) (lf 138554572243056) (lf 16175079569) (lf 16175079569)) (node (lf 1657386792662171752) (lf 1004421478253002834) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 7600842263877932630150) (lf 3383707) (lf 127556637229126) (lf 7600842263877932630150)) (node (lf 133603213631667) (lf 1008892084880998428) (lf 133603213631667) (lf 133603213631667)) (node (lf 66526426882121) (lf 1135024762164019286) (lf 66526426882121) (lf 66526426882121)) (node (lf 113643749955258445145505848) (lf 7969876220142187741192) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12416458889) (lf 1008900885470511148) (lf 8117513251714218213436) (lf 12416458889)) (node (lf 68723570860061) (lf 1134999473396187176) (lf 68723570860061) (lf 68723570860061)) (node (lf 12987084341976450695256) (lf 1004400583371014164) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 2023615) (lf 972886377069330444) (lf 2023615) (lf 2023615))) (node (node (lf 1564815) (lf 117660831105096) (lf 1564815) (lf 1564815)) (node (lf 98530627489893313900199942) (lf 138550143057966) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1908841) (lf 13289119814) (lf 1908841) (lf 1908841)) (node (lf 3227941) (lf 12348489764) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208417415) (lf 3342685) (lf 111062083518506) (lf 11208417415)) (node (lf 129204361732267) (lf 1008885489422041104) (lf 129204361732267) (lf 129204361732267)) (node (lf 133605361377491) (lf 105561169920064) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846332147) (lf 74769206706184) (lf 16846332147) (lf 16846332147))) (node (node (lf 10403094675) (lf 981874338628845584) (lf 14496399448) (lf 10403094675)) (node (lf 101717107859607) (lf 1008892086491807772) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003542139091) (lf 666607518017028104) (lf 138003542139091) (lf 138003542139091)) (node (lf 9298289549712696230074) (lf 108856349065228) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537361555) (lf 13087801408) (lf 1098986069003436100) (lf 10537361555)) (node (lf 1135012671898730668) (lf 105564659515436) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1892581) (lf 122606686879780) (lf 1892581) (lf 1892581)) (node (lf 17249050865) (lf 1044956066809085964) (lf 17249050865) (lf 17249050865))) (node (node (lf 1843361) (lf 117658683899990) (lf 1843361) (lf 1843361)) (node (lf 57729259986953) (lf 117659958689846) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108541542568) (lf 1826924) (lf 128108541542568) (lf 128108541542568)) (node (lf 3457327) (lf 846777889042399268) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 155659) (lf 3522881) (lf 1044943972181000228) (lf 155659)) (node (lf 88859811084653856798556166) (lf 8264843985735028801552) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15772246155) (lf 131954281152576) (lf 15772246155) (lf 15772246155)) (node (lf 110016824881924623630630956) (lf 1099000916973879352) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 13624369291) (lf 3342701) (lf 107764488110136) (lf 13624369291)) (node (lf 33538124849165) (lf 783712101901647900) (lf 33538124849165) (lf 33538124849165)) (node (lf 16443482261) (lf 1080981565829988424) (lf 16443482261) (lf 16443482261)) (node (lf 138554908754148) (lf 8560036922513145774088) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1220741) (lf 11275624488) (lf 7969876246530466807864) (lf 1220741)) (node (lf 12953526441) (lf 105564391079976) (lf 12953526441) (lf 12953526441)) (node (lf 123709890977949) (lf 122605478772748) (lf 123709890977949) (lf 123709890977949)) (node (lf 1153060609606975708) (lf 14093533196) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 85837127663781805736280076) (lf 983075) (lf 1044956067077619804) (lf 85837127663781805736280076)) (node (lf 141300197728441) (lf 8855301941074556616748) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047258149) (lf 1004400584578973734) (lf 7047258149) (lf 7047258149)) (node (lf 3293449) (lf 9932996628) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597587) (lf 3490121) (lf 1098999263142838308) (lf 1597587)) (node (lf 22542605918217) (lf 95667175669776) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040714439) (lf 123159664394326) (lf 16040714439) (lf 16040714439)) (node (lf 16175194343) (lf 1044943978019749958) (lf 16175194343) (lf 16175194343))) (node (node (lf 5301723147) (lf 3375481) (lf 134153036005436) (lf 5301723147)) (node (lf 131403384938639) (lf 837755297430192156) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311441748167) (lf 9298122896727891165262) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528440295513) (lf 134149546344456) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10134659209) (lf 878301994438541356) (lf 8560262128882793775160) (lf 10134659209)) (node (lf 138001260044443) (lf 8264979106917989695528) (lf 138001260044443) (lf 138001260044443)) (node (lf 16980353181) (lf 122610042732556) (lf 16980353181) (lf 16980353181)) (node (lf 115457138689183988937637950) (lf 990893079265738764) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1319067) (lf 1008913531397734458) (lf 1319067) (lf 1319067)) (node (lf 1459221259681833026) (lf 1008900882584829996) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 7986798663) (lf 1004418177033715754) (lf 7986798663) (lf 7986798663)) (node (lf 3326229) (lf 11140382756) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1105927) (lf 3424599) (lf 7453313359374526644262) (lf 1105927)) (node (lf 127555698237606) (lf 864770301345923088) (lf 127555698237606) (lf 127555698237606)) (node (lf 63227757748243) (lf 864791192066850870) (lf 63227757748243) (lf 63227757748243)) (node (lf 16175194345) (lf 122609640243282) (lf 16175194345) (lf 16175194345))) (node (node (lf 1224996691971784716) (lf 3539327) (lf 118760812511306) (lf 1224996691971784716)) (node (lf 1089971177395601554) (lf 7896134290838605381660) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1549304248956297288) (lf 9298239996915272777818) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 8389615675) (lf 9003001974662858768392) (lf 8389615675) (lf 8389615675))) (node (node (lf 828750302433935496) (lf 107213927415852) (lf 9002983988851651575868) (lf 828750302433935496)) (node (lf 68723570745373) (lf 8855446054063609479208) (lf 68723570745373) (lf 68723570745373)) (node (lf 15101305049) (lf 1004411578487455764) (lf 15101305049) (lf 15101305049)) (node (lf 9445859000902036996286) (lf 1098987168514752524) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 2214830097) (lf 10939727944) (lf 2214830097) (lf 2214830097)) (node (lf 127008023109831) (lf 927837185985019950) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129454227497) (lf 14966931530) (lf 62129454227497) (lf 62129454227497)) (node (lf 3162407) (lf 13556596772) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1122313) (lf 3440993) (lf 7305739408983605051434) (lf 1122313)) (node (lf 102816082649227) (lf 6715371533333206204444) (lf 102816082649227) (lf 102816082649227)) (node (lf 16443449555) (lf 927847084408291392) (lf 16443449555) (lf 16443449555)) (node (lf 16577880243) (lf 891787497707765768) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161207443) (lf 10940022812) (lf 134155183489116) (lf 14161207443)) (node (lf 135801968418967) (lf 1134992876326813724) (lf 135801968418967) (lf 135801968418967)) (node (lf 9224371956933029675210) (lf 1004393985495842824) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 70926889558109) (lf 120952453365772) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 12550627475) (lf 1597512) (lf 8560262136579375169606) (lf 12550627475)) (node (lf 1135012671898615964) (lf 119858310889516) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 1876131) (lf 122607492284452) (lf 1876131) (lf 1876131)) (node (lf 17248952513) (lf 134148204101644) (lf 17248952513) (lf 17248952513))) (node (node (lf 303139) (lf 1008926176385433690) (lf 303139) (lf 303139)) (node (lf 57730333745161) (lf 12214796342) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449976939) (lf 1004403883919212594) (lf 7449976939) (lf 7449976939)) (node (lf 3195187) (lf 945857082320945188) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 990902974870536228) (lf 1138821)) (node (lf 127005338443943) (lf 7084306408210998558736) (lf 127005338443943) (lf 127005338443943)) (node (lf 1810635) (lf 14362001480) (lf 1810635) (lf 1810635)) (node (lf 13429788193594314358828) (lf 1004413780731969604) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 24740957888523) (lf 3441009) (lf 118759604551736) (lf 24740957888523)) (node (lf 12617883818) (lf 10469572636) (lf 12617883818) (lf 12617883818)) (node (lf 1098999269854691476) (lf 1080983764853276744) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 8121147479) (lf 8560054936911655288840) (lf 8121147479) (lf 8121147479))) (node (node (lf 5838659603) (lf 92369916067880) (lf 7453376419664914595896) (lf 5838659603)) (node (lf 33539064422427) (lf 119858042454056) (lf 33539064422427) (lf 33539064422427)) (node (lf 16980353243) (lf 122606955347980) (lf 16980353243) (lf 16980353243)) (node (lf 1139548161054572732) (lf 884748) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 990879889489084564) (lf 16912769148) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1153027620231151776) (lf 963864884029227052) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7852564549) (lf 1004413778718703654) (lf 7852564549) (lf 7852564549)) (node (lf 3244301) (lf 8560117993903508357140) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483101701) (lf 3293515) (lf 97867675353126) (lf 2483101701)) (node (lf 57727112241161) (lf 105562780467216) (lf 57727112241161) (lf 57727112241161)) (node (lf 1843407) (lf 123159932829786) (lf 1843407) (lf 1843407)) (node (lf 16040943791) (lf 1099000917913403462) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731956871) (lf 3506553) (lf 118760409858116) (lf 9731956871)) (node (lf 1071961176664227982) (lf 7896071240443822080028) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9076798002144061571270) (lf 1008919574282502222) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528306077753) (lf 7969822176946659196936) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14563860617) (lf 94568939323436) (lf 1044936275868319800) (lf 14563860617)) (node (lf 9224227824150619963546) (lf 8265006128515753967656) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778327) (lf 81370236092436) (lf 778327) (lf 778327)) (node (lf 2105567) (lf 972880879511109644) (lf 2105567) (lf 2105567))) (node (node (lf 1826977) (lf 927847087293972544) (lf 1826977) (lf 1826977)) (node (lf 1459221259480481796) (lf 102266258800686) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15638257863) (lf 1099000916034355242) (lf 15638257863) (lf 15638257863)) (node (lf 3490077) (lf 972868784883023908) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764917767) (lf 3277145) (lf 828753598149492774) (lf 4764917767)) (node (lf 127555698237576) (lf 1008885487811231760) (lf 127555698237576) (lf 127555698237576)) (node (lf 12470512451469747699730) (lf 1008906380142968886) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7986913395) (lf 118754504335448) (lf 7986913395) (lf 7986913395))) (node (node (lf 10805715081) (lf 774708755769425936) (lf 134153975529546) (lf 10805715081)) (node (lf 31339772796967) (lf 8043744272225569259548) (lf 31339772796967) (lf 31339772796967)) (node (lf 1843417) (lf 1135030259722158176) (lf 1843417) (lf 1843417)) (node (lf 16980599019) (lf 882786895388639244) (lf 16980599019) (lf 16980599019))) (node (node (lf 972878685320429704) (lf 11677491246) (lf 9003056046445689634876) (lf 972878685320429704)) (node (lf 103916399599773) (lf 95669054717996) (lf 103916399599773) (lf 103916399599773)) (node (lf 843877) (lf 1004418175557320724) (lf 843877) (lf 843877)) (node (lf 8658067553) (lf 1098989367538040844) (lf 8658067553) (lf 8658067553))) (node (node (lf 6509830161) (lf 963883583041880142) (lf 6509830161) (lf 6509830161)) (node (lf 1035941177349128326) (lf 95665565270062) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66527500509225) (lf 14967046232) (lf 66527500509225) (lf 66527500509225)) (node (lf 3424553) (lf 15570108452) (lf 3424553) (lf 3424553)))) (node (node (node (lf 11342520455) (lf 3539297) (lf 8560181056392919564330) (lf 11342520455)) (node (lf 6862972516324592599178) (lf 8264898035527627112476) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14832787605) (lf 1008911877701107776) (lf 14832787605) (lf 14832787605)) (node (lf 9224480056519836713138) (lf 81372987424776) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7748434236364146507923) (lf 89620667236380) (lf 8560172053591711318066) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 7084324435803647606824) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956382669815962) (lf 1004400582565707784) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329235005) (lf 11140382732) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14698373275) (lf 13826023502) (lf 8117540281008563880010) (lf 14698373275)) (node (lf 516143) (lf 138550008840236) (lf 516143) (lf 516143)) (node (lf 1892515) (lf 111057050353700) (lf 1892515) (lf 1892515)) (node (lf 3187075) (lf 972858889278357524) (lf 3187075) (lf 3187075))) (node (node (lf 1368227) (lf 1135026965952036954) (lf 1368227) (lf 1368227)) (node (lf 12101532535098123517960) (lf 113262180548666) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 8255266891) (lf 1004418177570586674) (lf 8255266891) (lf 8255266891)) (node (lf 3178809) (lf 101162317971492) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1138823) (lf 3162439) (lf 990907372917112868) (lf 1138823)) (node (lf 100617059360903) (lf 6715389541134645952528) (lf 100617059360903) (lf 100617059360903)) (node (lf 43435743043599) (lf 983112) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584211023) (lf 990899676537126980) (lf 7584211023) (lf 7584211023))) (node (node (lf 9887652990688889487364) (lf 3539313) (lf 134152767569976) (lf 9887652990688889487364)) (node (lf 1540269) (lf 123155772080156) (lf 1540269) (lf 1540269)) (node (lf 1761367) (lf 123153356161096) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 107761266884616) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237127) (lf 1134999476013858856) (lf 891813888537444408) (lf 1237127)) (node (lf 103916399648939) (lf 138549740404776) (lf 103916399648939) (lf 103916399648939)) (node (lf 16980386013) (lf 122607492284428) (lf 16980386013) (lf 16980386013)) (node (lf 1056879) (lf 1044932977064558604) (lf 1056879) (lf 1056879))) (node (node (lf 990895282853224596) (lf 100066497462326) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 581699) (lf 94566053642284) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 1044957720237375526) (lf 15638241477) (lf 15638241477)) (node (lf 3375377) (lf 7969885233938512265236) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630618117) (lf 3440975) (lf 111061815083046) (lf 4630618117)) (node (lf 57728185999369) (lf 123154966773776) (lf 57728185999369) (lf 57728185999369)) (node (lf 15101190289) (lf 131956428636256) (lf 15101190289) (lf 15101190289)) (node (lf 8855513644349823500462) (lf 1004421477716131914) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892706443) (lf 3391869) (lf 134153572876356) (lf 13892706443)) (node (lf 63225878437907) (lf 9298023790048298139676) (lf 63225878437907) (lf 63225878437907)) (node (lf 9076798001593970114710) (lf 9298140915524447191126) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445950943320) (lf 7231970428395444469768) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14563942549) (lf 963864889196724268) (lf 8117459208518689669180) (lf 14563942549)) (node (lf 35738222026781) (lf 963862685005971496) (lf 35738222026781) (lf 35738222026781)) (node (lf 1827031) (lf 1004396185324437524) (lf 1827031) (lf 1827031)) (node (lf 2056415) (lf 972885277557686284) (lf 2056415) (lf 2056415))) (node (node (lf 1826971) (lf 1135012670153392192) (lf 1826971) (lf 1826971)) (node (lf 47834058006599) (lf 119858445107246) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577781959) (lf 14966784056) (lf 16577781959) (lf 16577781959)) (node (lf 3490079) (lf 11408850980) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208302727) (lf 3178845) (lf 101166478721066) (lf 11208302727)) (node (lf 90068884478223274941366282) (lf 8265069165716397735952) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14430134419) (lf 927847081589669952) (lf 14430134419) (lf 14430134419)) (node (lf 7986896947) (lf 122610311331932) (lf 7986896947) (lf 7986896947))) (node (node (lf 5570207763) (lf 837759150552727568) (lf 14093746258) (lf 5570207763)) (node (lf 65424633159703) (lf 8265123215508996046876) (lf 65424633159703) (lf 65424633159703)) (node (lf 51133398212635) (lf 122606687084582) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846315707) (lf 294924) (lf 16846315707) (lf 16846315707))) (node (node (lf 6107144219) (lf 13087719478) (lf 8560262135479863541828) (lf 6107144219)) (node (lf 139101174472877) (lf 8264925065921484406828) (lf 139101174472877) (lf 139101174472877)) (node (lf 942187) (lf 1044916484390510612) (lf 942187) (lf 942187)) (node (lf 8658034753) (lf 990910671452045324) (lf 8658034753) (lf 8658034753))) (node (node (lf 12953329821) (lf 1080977173353726030) (lf 12953329821) (lf 12953329821)) (node (lf 57729259987013) (lf 102266795671606) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789388457) (lf 15570821224) (lf 132506789388457) (lf 132506789388457)) (node (lf 3309867) (lf 945853783786012708) (lf 3309867) (lf 3309867)))) (node (node (node (lf 756683911430455428) (lf 3309923) (lf 107764085456946) (lf 756683911430455428)) (node (lf 8633913991695749628042) (lf 6420241642551826022428) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14832836805) (lf 1135012667536113728) (lf 14832836805) (lf 14832836805)) (node (lf 13724936103172250681444) (lf 846751500763168776) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 151734014066692) (lf 981891931620196380) (lf 8117540267814424346674) (lf 151734014066692)) (node (lf 66524816023607) (lf 8043555127638289121320) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718605853) (lf 1004411577682149384) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672121417788) (lf 11408850956) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 51129505521685) (lf 15033172003) (lf 9003002010946742485066) (lf 51129505521685)) (node (lf 1564847) (lf 819749698234925100) (lf 1564847) (lf 1564847)) (node (lf 1990851) (lf 120952655151140) (lf 1990851) (lf 1990851)) (node (lf 3285391) (lf 103364025614356) (lf 3285391) (lf 3285391))) (node (node (lf 10773348923201055662114) (lf 1135030262339436640) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 12175256455500754599946) (lf 131953878499386) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16846250187) (lf 1004410481391730744) (lf 16846250187) (lf 16846250187)) (node (lf 3506491) (lf 891820483057057828) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 90117) (lf 3440961) (lf 909835981346619428) (lf 90117)) (node (lf 30239724216359) (lf 7084252365015470014480) (lf 30239724216359) (lf 30239724216359)) (node (lf 13893197963) (lf 117660629778496) (lf 13893197963) (lf 13893197963)) (node (lf 68727060930661) (lf 1004421476508172344) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 11476787339) (lf 3244397) (lf 11946262578) (lf 11476787339)) (node (lf 33538124898317) (lf 774704905868115996) (lf 33538124898317) (lf 33538124898317)) (node (lf 16443449493) (lf 1135020364117164104) (lf 16443449493) (lf 16443449493)) (node (lf 1675407239156768868) (lf 1044909887320260616) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 10537312403) (lf 774711505823563816) (lf 8560136028093227171896) (lf 10537312403)) (node (lf 106115288719529) (lf 783718698971414568) (lf 106115288719529) (lf 106115288719529)) (node (lf 15101305051) (lf 74774039224328) (lf 15101305051) (lf 15101305051)) (node (lf 141304224719037) (lf 13153894412) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 51131384569869) (lf 16107462768) (lf 990910672525819992) (lf 51131384569869)) (node (lf 11806492703664705601568) (lf 7600923344060025405484) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7315726437) (lf 1004396186532397094) (lf 7315726437) (lf 7315726437)) (node (lf 3211529) (lf 118757188632596) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335435) (lf 3375433) (lf 118754504278052) (lf 1335435)) (node (lf 8486322024707295297670) (lf 8264916043329066860560) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893198023) (lf 131955220676686) (lf 13893198023) (lf 13893198023)) (node (lf 7449927727) (lf 972886383981690950) (lf 7449927727) (lf 7449927727))) (node (node (lf 1140973579) (lf 3309941) (lf 120958896275516) (lf 1140973579)) (node (lf 96218744414351) (lf 819740898920677404) (lf 96218744414351) (lf 96218744414351)) (node (lf 103367511432038939215151174) (lf 8265105228598277226574) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577650871) (lf 120955406614536) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282159239) (lf 11543273516) (lf 8117513249515194957880) (lf 12282159239)) (node (lf 138001394393243) (lf 9297978760649094119464) (lf 138001394393243) (lf 138001394393243)) (node (lf 2072797) (lf 115454224359436) (lf 2072797) (lf 2072797)) (node (lf 974959) (lf 891813885987192844) (lf 974959) (lf 974959))) (node (node (lf 188431) (lf 963872585778118714) (lf 188431) (lf 188431)) (node (lf 1663171) (lf 963864886311043116) (lf 1663171) (lf 1663171)) (node (lf 7986815079) (lf 882798991828877354) (lf 7986815079) (lf 7986815079)) (node (lf 3178773) (lf 972858890620960788) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221568645) (lf 3277139) (lf 11140956198) (lf 13221568645)) (node (lf 128104447402121) (lf 9297996761853464100880) (lf 128104447402121) (lf 128104447402121)) (node (lf 131956429406352) (lf 16912449656) (lf 131956429406352) (lf 131956429406352)) (node (lf 1657395039200723052) (lf 990907373118521426) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1187857) (lf 3408255) (lf 13288439878) (lf 1187857)) (node (lf 133603213598867) (lf 1080949679992668188) (lf 133603213598867) (lf 133603213598867)) (node (lf 66526963769417) (lf 8855446081551400173658) (lf 66526963769417) (lf 66526963769417)) (node (lf 113643749955257345633878072) (lf 7969885227341442498568) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14563942537) (lf 1008913530458210348) (lf 8117540273311982485564) (lf 14563942537)) (node (lf 35738221912093) (lf 8265105207707556298792) (lf 35738221912093) (lf 35738221912093)) (node (lf 106390194929471084095537184) (lf 1004403881905946644) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1958111) (lf 990900775847247884) (lf 1958111) (lf 1958111))) (node (node (lf 1826959) (lf 123156241842248) (lf 1826959) (lf 1826959)) (node (lf 98531217785703672605851654) (lf 864786790799114286) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642343) (lf 14966898758) (lf 66528037642343) (lf 66528037642343)) (node (lf 3260709) (lf 12616957988) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355901063) (lf 3318163) (lf 118758665027626) (lf 13355901063)) (node (lf 102815948431499) (lf 9298167898639304491024) (lf 102815948431499) (lf 102815948431499)) (node (lf 8929206034056095482002) (lf 1135012667535720512) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16443662547) (lf 9126903816) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013707411) (lf 1008895936393117712) (lf 134154915053656) (lf 12013707411)) (node (lf 135802102669479) (lf 9298167905236374257692) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733439131) (lf 1004384089891045384) (lf 121510733439131) (lf 121510733439131)) (node (lf 2072701) (lf 111055640756236) (lf 2072701) (lf 2072701))) (node (node (lf 10537361547) (lf 589859) (lf 7969903275824812474438) (lf 10537361547)) (node (lf 1135012671898730652) (lf 11543314476) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1925349) (lf 122606955348004) (lf 1925349) (lf 1925349)) (node (lf 17249050849) (lf 120953527566348) (lf 17249050849) (lf 17249050849))) (node (node (lf 12953329809) (lf 117660831383638) (lf 12953329809) (lf 12953329809)) (node (lf 57730333745221) (lf 119858981978166) (lf 57730333745221) (lf 57730333745221)) (node (lf 131957033582760) (lf 16376127604) (lf 131957033582760) (lf 131957033582760)) (node (lf 3506479) (lf 882806686598234148) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 286739) (lf 3547567) (lf 108858899480612) (lf 286739)) (node (lf 88859811120682653817520134) (lf 9297861653864642740240) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129206509461643) (lf 12885884992) (lf 129206509461643) (lf 129206509461643)) (node (lf 13429734148749317144620) (lf 1004418178241675324) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 13624500363) (lf 3285391) (lf 108863999754296) (lf 13624500363)) (node (lf 59927477723173) (lf 100066027552796) (lf 59927477723173) (lf 59927477723173)) (node (lf 16443285653) (lf 117655797940296) (lf 16443285653) (lf 16443285653)) (node (lf 2023543) (lf 93467615510536) (lf 2023543) (lf 2023543))) (node (node (lf 10537312389) (lf 11274838056) (lf 8117450199120411656248) (lf 10537312389)) (node (lf 105565532897448) (lf 11274879016) (lf 105565532897448) (lf 105565532897448)) (node (lf 1810651) (lf 14965571596) (lf 1810651) (lf 1810651)) (node (lf 1153060609606975676) (lf 14496235532) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 121508719730843) (lf 1335416) (lf 9003056064037875679324) (lf 121508719730843)) (node (lf 869299194305118368) (lf 864785694508711980) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7852630117) (lf 1004403883113906214) (lf 7852630117) (lf 7852630117)) (node (lf 3326217) (lf 134150351650836) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7158066364012550996100) (lf 3162443) (lf 127550597431332) (lf 7158066364012550996100)) (node (lf 57727112241189) (lf 783705508053106704) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893165199) (lf 131955757547606) (lf 13893165199) (lf 13893165199)) (node (lf 16175194319) (lf 108858899685446) (lf 16175194319) (lf 16175194319))) (node (node (lf 5301723143) (lf 3424633) (lf 108864805060676) (lf 5301723143)) (node (lf 855780147877691534) (lf 9297996768450533867548) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 135804250415315) (lf 8265123242996786741326) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528440295481) (lf 6936804508817045258248) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12416376981) (lf 837764099630121004) (lf 8560280143281303289912) (lf 12416376981)) (node (lf 7010609527555859234970) (lf 837761897721184296) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1826911) (lf 122610311200780) (lf 1826911) (lf 1826911)) (node (lf 2105595) (lf 1044936275599491084) (lf 2105595) (lf 2105595))) (node (node (lf 1319063) (lf 102265521111098) (lf 1319063) (lf 1319063)) (node (lf 1459205866317692932) (lf 9298167914032467279916) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 6912794663) (lf 1004421475568648234) (lf 6912794663) (lf 6912794663)) (node (lf 3375389) (lf 828753594659684388) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1543577607) (lf 3490135) (lf 7969822193439333613606) (lf 1543577607)) (node (lf 127554691580040) (lf 9298023783451228373008) (lf 127554691580040) (lf 127554691580040)) (node (lf 63228026183699) (lf 963870381587365942) (lf 63228026183699) (lf 63228026183699)) (node (lf 17248952553) (lf 1099000918718709842) (lf 17248952553) (lf 17248952553))) (node (node (lf 1224996691971784712) (lf 107213926793251) (lf 120959835799626) (lf 1224996691971784712)) (node (lf 1089973376418857106) (lf 8043708243428550230044) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 15101272279) (lf 1135026961187274842) (lf 15101272279) (lf 15101272279)) (node (lf 8255332411) (lf 81366276538380) (lf 8255332411) (lf 8255332411))) (node (node (lf 972865490509791368) (lf 1135001675037114412) (lf 8560280145480326545468) (lf 972865490509791368)) (node (lf 106115557187757) (lf 1008898683561574440) (lf 106115557187757) (lf 106115557187757)) (node (lf 17248821465) (lf 909808494965243924) (lf 17248821465) (lf 17248821465)) (node (lf 2105473) (lf 945866977925742604) (lf 2105473) (lf 2105473))) (node (node (lf 4362346525) (lf 13087211592) (lf 4362346525) (lf 4362346525)) (node (lf 118211393151111) (lf 963865983540854830) (lf 118211393151111) (lf 118211393151111)) (node (lf 66528037642313) (lf 14094426194) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211559) (lf 14093533220) (lf 3211559) (lf 3211559)))) (node (node (node (lf 40134926016521) (lf 3473761) (lf 7305793452179133595690) (lf 40134926016521)) (node (lf 129205167055019) (lf 7084306414808068325404) (lf 129205167055019) (lf 129205167055019)) (node (lf 14564352149) (lf 963875881427320896) (lf 14564352149) (lf 14564352149)) (node (lf 16846315731) (lf 990866690986311688) (lf 16846315731) (lf 16846315731))) (node (node (lf 12013756563) (lf 13087506460) (lf 15570141288) (lf 12013756563)) (node (lf 7010591510958326464662) (lf 6420241649148895789096) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8191345281055680184474) (lf 860280996443275272) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 70926889492573) (lf 127550328438796) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 14698111123) (lf 13825064995) (lf 972886378411655238) (lf 14698111123)) (node (lf 532543) (lf 123156845821996) (lf 532543) (lf 532543)) (node (lf 1925351) (lf 105015708942372) (lf 1925351) (lf 1925351)) (node (lf 17248821441) (lf 9932406804) (lf 17248821441) (lf 17248821441))) (node (node (lf 319523) (lf 1080983770423492698) (lf 319523) (lf 319523)) (node (lf 12101532535098123534404) (lf 138550679928886) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 7315742795) (lf 1004410480989077554) (lf 7315742795) (lf 7315742795)) (node (lf 3309875) (lf 972878680487821348) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1204357) (lf 3260741) (lf 111057922768932) (lf 1204357)) (node (lf 100616656707719) (lf 756683907067609104) (lf 100616656707719) (lf 100616656707719)) (node (lf 1810629) (lf 14630469704) (lf 1810629) (lf 1810629)) (node (lf 1957999) (lf 945863680263340100) (lf 1957999) (lf 1957999))) (node (node (lf 15944059559941) (lf 3457393) (lf 120958627840056) (lf 15944059559941)) (node (lf 12617883818) (lf 113260167282716) (lf 12617883818) (lf 12617883818)) (node (lf 1098997070428668052) (lf 119854821228616) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 8121147447) (lf 97865662087176) (lf 8121147447) (lf 8121147447))) (node (node (lf 3691175943) (lf 107213658587176) (lf 7969885253729721565240) (lf 3691175943)) (node (lf 67624059232299) (lf 123156577386536) (lf 67624059232299) (lf 67624059232299)) (node (lf 14832853149) (lf 1564684) (lf 14832853149) (lf 14832853149)) (node (lf 1153060609204125884) (lf 16375513100) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 8117414157133615939732) (lf 16913031292) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1153027620231119008) (lf 981879282807144492) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7852564517) (lf 1004418176765280294) (lf 7852564517) (lf 7852564517)) (node (lf 3260685) (lf 7969840197942238478356) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4630585349) (lf 3342667) (lf 101166210285606) (lf 4630585349)) (node (lf 31338833158153) (lf 9664266256) (lf 31338833158153) (lf 31338833158153)) (node (lf 1974479) (lf 131956025983066) (lf 1974479) (lf 1974479)) (node (lf 16040911055) (lf 945866978798223434) (lf 16040911055) (lf 16040911055))) (node (node (lf 11745239183) (lf 3539321) (lf 120959433146436) (lf 11745239183)) (node (lf 8781505959233624260750) (lf 8043645193033766928412) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8191327264458147414166) (lf 9298167932724164952142) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528305946681) (lf 8117396129536604045320) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14564139159) (lf 107213927022636) (lf 1098979471933669432) (lf 14564139159)) (node (lf 9224227823600260169882) (lf 8855301938875533361192) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778319) (lf 122605478903828) (lf 778319) (lf 778319)) (node (lf 2105535) (lf 1044938474622779404) (lf 2105535) (lf 2105535))) (node (node (lf 1269911) (lf 963875884313002048) (lf 1269911) (lf 1269911)) (node (lf 1876165) (lf 105564793733166) (lf 1876165) (lf 1876165)) (node (lf 15638257831) (lf 12819251250) (lf 15638257831) (lf 15638257831)) (node (lf 3522845) (lf 990883183660941348) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4765048839) (lf 3359067) (lf 8560136018197622521894) (lf 4765048839)) (node (lf 1400875) (lf 1080943082922901520) (lf 1400875) (lf 1400875)) (node (lf 12470512453668770955282) (lf 864793387868880954) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 7852679251) (lf 122610042896472) (lf 7852679251) (lf 7852679251))) (node (node (lf 87970662170760) (lf 10939924496) (lf 118761349382226) (lf 87970662170760)) (node (lf 31339772698647) (lf 8265105201110486532124) (lf 31339772698647) (lf 31339772698647)) (node (lf 1794139) (lf 1135039055815180400) (lf 1794139) (lf 1794139)) (node (lf 16980599003) (lf 972858889278226444) (lf 16980599003) (lf 16980599003))) (node (node (lf 972878685320413320) (lf 13087653934) (lf 7969885260326791331908) (lf 972878685320413320)) (node (lf 139100906021037) (lf 6715398563727063498796) (lf 139100906021037) (lf 139100906021037)) (node (lf 876645) (lf 972858889748545556) (lf 876645) (lf 876645)) (node (lf 8658067521) (lf 990907372917112844) (lf 8658067521) (lf 8658067521))) (node (node (lf 6510092321) (lf 981897979403911246) (lf 6510092321) (lf 6510092321)) (node (lf 1035945575395639430) (lf 8265069182209072152622) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 108807456308923179341512744) (lf 14765514844) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3506473) (lf 884772) (lf 3506473) (lf 3506473)))) (node (node (node (lf 9731907717) (lf 3162467) (lf 891806191956049962) (lf 9731907717)) (node (lf 8633913991695816810658) (lf 8855193845887406506012) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 16443400389) (lf 9298167925027583557696) (lf 16443400389) (lf 16443400389)) (node (lf 2007157) (lf 747672307484622856) (lf 2007157) (lf 2007157))) (node (node (lf 1220629) (lf 927831143905607708) (lf 7969885250431186681906) (lf 1220629)) (node (lf 9076653868811560468630) (lf 774711499716657192) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 860288693024784392) (lf 1810525) (lf 1810525)) (node (lf 68726792364093) (lf 945847186716147724) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8043618171440365453450) (lf 14362894422) (lf 8560262138778398425162) (lf 8043618171440365453450)) (node (lf 1581247) (lf 7084369473998944649260) (lf 1581247) (lf 1581247)) (node (lf 1990891) (lf 122609103093796) (lf 1990891) (lf 1990891)) (node (lf 3195139) (lf 1044916484390027284) (lf 3195139) (lf 3195139))) (node (node (lf 1400995) (lf 1080987066810892384) (lf 1400995) (lf 1400995)) (node (lf 1663051) (lf 117660227125306) (lf 1663051) (lf 1663051)) (node (lf 7181262891) (lf 1004421476105519154) (lf 7181262891) (lf 7181262891)) (node (lf 3359035) (lf 1098979471933243428) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204359) (lf 3227975) (lf 115455969345572) (lf 1204359)) (node (lf 6715398561535624495238) (lf 7084324422609508073488) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12322920488879339946054) (lf 16912449608) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7584210991) (lf 122608700719172) (lf 7584210991) (lf 7584210991))) (node (node (lf 9887652997286160605194) (lf 3391859) (lf 107764756545596) (lf 9887652997286160605194)) (node (lf 1433647) (lf 131951865233436) (lf 1433647) (lf 1433647)) (node (lf 48934106587207) (lf 1135030259721961544) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880279) (lf 108860778528776) (lf 16577880279) (lf 16577880279))) (node (node (lf 1499287) (lf 1135014319756378152) (lf 7969903268128231079992) (lf 1499287)) (node (lf 103916399648923) (lf 6863008542915004121128) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101304989) (lf 122607894986764) (lf 15101304989) (lf 15101304989)) (node (lf 1056863) (lf 97863783038988) (lf 1056863) (lf 1056863))) (node (node (lf 270359) (lf 1008906383028650038) (lf 270359) (lf 270359)) (node (lf 614467) (lf 1135001672419442732) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 122606687453222) (lf 16443547845) (lf 16443547845)) (node (lf 3408145) (lf 8560181044298291658772) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2483200005) (lf 3457359) (lf 115459861659686) (lf 2483200005)) (node (lf 10920940896786378440712) (lf 131951059927056) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1974497) (lf 15033368672) (lf 1974497) (lf 1974497)) (node (lf 1974385) (lf 990902975072010314) (lf 1974385) (lf 1974385))) (node (node (lf 11745222791) (lf 3416479) (lf 111063962566726) (lf 11745222791)) (node (lf 11289920813158002606098) (lf 927827290380369948) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1777753) (lf 8855446079352376918102) (lf 1777753) (lf 1777753)) (node (lf 113643749955258445950943288) (lf 7305757404690416893960) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12416360585) (lf 963877534184423468) (lf 8560181066288524214332) (lf 12416360585)) (node (lf 68723839311931) (lf 981877083783888936) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827023) (lf 12819005460) (lf 1827023) (lf 1827023)) (node (lf 2056383) (lf 1044942872669356044) (lf 2056383) (lf 2056383))) (node (node (lf 1237135) (lf 113262784528456) (lf 1237135) (lf 1237135)) (node (lf 56630151028807) (lf 123156980039726) (lf 56630151028807) (lf 56630151028807)) (node (lf 16577781927) (lf 13154902084) (lf 16577781927) (lf 16577781927)) (node (lf 3522847) (lf 891806189405683748) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355786375) (lf 3244381) (lf 103365502009386) (lf 13355786375)) (node (lf 90068884532266470469812234) (lf 927820696129224720) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16309248211) (lf 963875879145504832) (lf 16309248211) (lf 16309248211)) (node (lf 7718199347) (lf 127550597431391) (lf 7718199347) (lf 7718199347))) (node (node (lf 3422773267) (lf 864780748316999696) (lf 134154512400466) (lf 3422773267)) (node (lf 93696104730989123407757334) (lf 8855419025868775440412) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104575551798932480008470554) (lf 122609640030271) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16846250203) (lf 97859890610188) (lf 16846250203) (lf 16846250203))) (node (node (lf 3959644179) (lf 12483584058) (lf 9003002007648207601732) (lf 3959644179)) (node (lf 139101174472861) (lf 783720901215895596) (lf 139101174472861) (lf 139101174472861)) (node (lf 876579) (lf 81371108990996) (lf 876579) (lf 876579)) (node (lf 8657969249) (lf 1044953867785797644) (lf 8657969249) (lf 8657969249))) (node (node (lf 15100813469) (lf 1135020366734786638) (lf 15100813469) (lf 15100813469)) (node (lf 40136939708425) (lf 105565330604086) (lf 40136939708425) (lf 40136939708425)) (node (lf 131957033582820) (lf 15571083368) (lf 131957033582820) (lf 131957033582820)) (node (lf 3326251) (lf 972875381952888868) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1138699) (lf 3342691) (lf 115460666966066) (lf 1138699)) (node (lf 1417261) (lf 94568469331996) (lf 1417261) (lf 1417261)) (node (lf 16443482329) (lf 963883575726948424) (lf 16443482329) (lf 16443482329)) (node (lf 13724936103172250681444) (lf 882780298319003656) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1243008891726479364) (lf 1008895937198424092) (lf 8560262125584258891826) (lf 1243008891726479364)) (node (lf 66524279136297) (lf 8264916056523206393896) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725987057693) (lf 1004413776705437704) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067245789) (lf 972870983906312204) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 51129505521677) (lf 15033720928) (lf 8560262143176444936274) (lf 51129505521677)) (node (lf 1581121) (lf 7084387488397454164012) (lf 1581121) (lf 1581121)) (node (lf 1990819) (lf 122610311200804) (lf 1990819) (lf 1990819)) (node (lf 3293443) (lf 107762072190996) (lf 3293443) (lf 3293443))) (node (node (lf 88255274378863047984037892) (lf 1135030264486920288) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12175328513094792527882) (lf 12483231802) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846250155) (lf 1004411580903374904) (lf 16846250155) (lf 16846250155)) (node (lf 3522875) (lf 972885277557686308) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 155653) (lf 3473729) (lf 972886377069330468) (lf 155653)) (node (lf 56628540203047) (lf 702640711539064848) (lf 56628540203047) (lf 56628540203047)) (node (lf 15772377291) (lf 119859653066816) (lf 15772377291) (lf 15772377291)) (node (lf 68727060930605) (lf 1044940129259290680) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13624270987) (lf 3260781) (lf 134152364916786) (lf 13624270987)) (node (lf 59927477723179) (lf 95667980976156) (lf 59927477723179) (lf 59927477723179)) (node (lf 16443482309) (lf 981902372551442504) (lf 16443482309) (lf 16443482309)) (node (lf 16980549875) (lf 91268592222216) (lf 16980549875) (lf 16980549875))) (node (node (lf 10537312389) (lf 878296496611885096) (lf 9002857885863061717048) (lf 10537312389)) (node (lf 12953526455) (lf 100066832859176) (lf 12953526455) (lf 12953526455)) (node (lf 15101305051) (lf 122604674187272) (lf 15101305051) (lf 15101305051)) (node (lf 141304224522429) (lf 13288128524) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 85835946946058649289785356) (lf 16107044931) (lf 9003002018643323879512) (lf 85835946946058649289785356)) (node (lf 11806492703664705568800) (lf 7896071249239915102252) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852597349) (lf 12819152934) (lf 7852597349) (lf 7852597349)) (node (lf 3227913) (lf 120956211920916) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597579) (lf 3424585) (lf 1044956066809085988) (lf 1597579)) (node (lf 1384489) (lf 774698308798349328) (lf 1384489) (lf 1384489)) (node (lf 16040714443) (lf 13825409102) (lf 16040714443) (lf 16040714443)) (node (lf 7449731119) (lf 1004421477447696454) (lf 7449731119) (lf 7449731119))) (node (node (lf 3154255887) (lf 3342709) (lf 127555966140476) (lf 3154255887)) (node (lf 131403384971431) (lf 819740902141902876) (lf 131403384971431) (lf 131403384971431)) (node (lf 103367511432038939215151126) (lf 8855401038958056620110) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1112522164304265398) (lf 127552476479496) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 14429642887) (lf 13087637548) (lf 945857084065988664) (lf 14429642887)) (node (lf 102816351084699) (lf 7084387486198430908456) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810589) (lf 115455096930316) (lf 1810589) (lf 1810589)) (node (lf 974943) (lf 945857082320945164) (lf 974943) (lf 974943))) (node (node (lf 778255) (lf 981886984287633466) (lf 778255) (lf 778255)) (node (lf 1728707) (lf 981879284820557868) (lf 1728707) (lf 1728707)) (node (lf 7047274567) (lf 1004410480452206634) (lf 7047274567) (lf 7047274567)) (node (lf 3277077) (lf 8560280123490093989908) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221666949) (lf 3293523) (lf 134151559610406) (lf 13221666949)) (node (lf 128105521160329) (lf 864770298124697616) (lf 128105521160329) (lf 128105521160329)) (node (lf 1728595) (lf 864791188845625398) (lf 1728595) (lf 1728595)) (node (lf 1657395039200723048) (lf 1004423677276291154) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 10035172900632860393480) (lf 3441023) (lf 134153707094086) (lf 10035172900632860393480)) (node (lf 837769598262853778) (lf 85769960620060) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1549291054346977352) (lf 1008926171352268890) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 2056315) (lf 8117477194329896861704) (lf 2056315) (lf 2056315))) (node (node (lf 14564139169) (lf 1080971124496269356) (lf 8560262131081817030716) (lf 14564139169)) (node (lf 68723839311917) (lf 963862687287787560) (lf 68723839311917) (lf 68723839311917)) (node (lf 12987084341976450695200) (lf 1004410478975811604) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1958079) (lf 1044943972181000204) (lf 1958079) (lf 1958079))) (node (node (lf 8191210140627507527822) (lf 123158389325896) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 98531217821732469624815622) (lf 7896071250339426730030) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454243881) (lf 13557555274) (lf 62129454243881) (lf 62129454243881)) (node (lf 3309861) (lf 13153894436) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13356032135) (lf 3375457) (lf 127554758180906) (lf 13356032135)) (node (lf 129205167038635) (lf 6346436651858344083484) (lf 129205167038635) (lf 129205167038635)) (node (lf 14832836819) (lf 7896134310629814681664) (lf 14832836819) (lf 14832836819)) (node (lf 16443662515) (lf 828737101985054728) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161191059) (lf 1134996725959720976) (lf 127558113624156) (lf 14161191059)) (node (lf 100617327796375) (lf 1080949680529866780) (lf 100617327796375) (lf 100617327796375)) (node (lf 120410684874907) (lf 105012487553032) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727732084829) (lf 115454224138252) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 12550643867) (lf 1335368) (lf 8560235114981610897478) (lf 12550643867)) (node (lf 9298023808194401632412) (lf 113261241024556) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1990885) (lf 1564708) (lf 1990885) (lf 1990885)) (node (lf 17249050817) (lf 1098999263142838284) (lf 17249050817) (lf 17249050817))) (node (node (lf 15101075617) (lf 1135024766928781398) (lf 15101075617) (lf 15101075617)) (node (lf 48933166948361) (lf 123157516910646) (lf 48933166948361) (lf 48933166948361)) (node (lf 131957033566376) (lf 16375513183) (lf 131957033566376) (lf 131957033566376)) (node (lf 3522863) (lf 891813885987192868) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 945866977925742628) (lf 77978150488493595035746308)) (node (lf 100617059377319) (lf 6346436645261274316816) (lf 100617059377319) (lf 100617059377319)) (node (lf 8634058124478159274122) (lf 138551351017536) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429788193594314407980) (lf 1004411581708681284) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 909820593553129611) (lf 3375473) (lf 111063023042616) (lf 909820593553129611)) (node (lf 59926403915789) (lf 102265050841116) (lf 59926403915789) (lf 59926403915789)) (node (lf 1098999269854691524) (lf 1135024762163740744) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 8121147507) (lf 7231889363602151653384) (lf 8121147507) (lf 8121147507))) (node (node (lf 1237015) (lf 13087604776) (lf 8560172056890246201400) (lf 1237015)) (node (lf 1531963) (lf 113260972589096) (lf 1531963) (lf 1531963)) (node (lf 16980353243) (lf 122606686879756) (lf 16980353243) (lf 16980353243)) (node (lf 9445872513900345000124) (lf 14764703756) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 121508719763613) (lf 983107) (lf 1099005860212736104) (lf 121508719763613)) (node (lf 1153027620231151800) (lf 9298023798844391161900) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315693637) (lf 1004410480183771174) (lf 7315693637) (lf 7315693637)) (node (lf 3178765) (lf 6936804515414115024916) (lf 3178765) (lf 3178765)))) (node (node (node (lf 872488965) (lf 3244363) (lf 1099005860212703268) (lf 872488965)) (node (lf 31338833174537) (lf 100065222246416) (lf 31338833174537) (lf 31338833174537)) (node (lf 131405532717255) (lf 14362280022) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194287) (lf 122608834936902) (lf 16175194287) (lf 16175194287))) (node (node (lf 5301985295) (lf 3449251) (lf 111063828348996) (lf 5301985295)) (node (lf 1071961176664260774) (lf 864776895194464284) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 135804250415303) (lf 8855419053356566134862) (lf 135804250415303) (lf 135804250415303)) (node (lf 70926621122665) (lf 7231952413996934955016) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14563860629) (lf 878304193461829676) (lf 990893080339775544) (lf 14563860629)) (node (lf 9224227824150620029098) (lf 864783492264230952) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 794719) (lf 14966161420) (lf 794719) (lf 794719)) (node (lf 2105591) (lf 101162317971468) (lf 2105591) (lf 2105591))) (node (node (lf 1319055) (lf 1135009371618508858) (lf 1319055) (lf 1319055)) (node (lf 11953940559313576148996) (lf 1080958476622889004) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040927463) (lf 990885382885965866) (lf 16040927463) (lf 16040927463)) (node (lf 3391773) (lf 846767993437601828) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2617319431) (lf 3539287) (lf 8117396146029278461990) (lf 2617319431)) (node (lf 1044936279962468488) (lf 963849490866438160) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12470512453668972421186) (lf 100063611781174) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 140753663541480) (lf 990910671653404760) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1224996691971768328) (lf 1597475) (lf 127556905664586) (lf 1224996691971768328)) (node (lf 8929061901273685835922) (lf 8265069172313467502620) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1777879) (lf 1080987063925211232) (lf 1777879) (lf 1777879)) (node (lf 8255135803) (lf 9932275724) (lf 8255135803) (lf 8255135803))) (node (node (lf 972878685320429716) (lf 1135014320024813612) (lf 9003002003250161090620) (lf 972878685320429716)) (node (lf 106115557187741) (lf 1080956277599633448) (lf 106115557187741) (lf 106115557187741)) (node (lf 15101272225) (lf 1004413777510744084) (lf 15101272225) (lf 15101272225)) (node (lf 8658067577) (lf 972888576092618764) (lf 8658067577) (lf 8658067577))) (node (node (lf 6509830173) (lf 138549404860488) (lf 6509830173) (lf 6509830173)) (node (lf 1035945575865442498) (lf 981880382318772270) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 66528037642281) (lf 14966997074) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227943) (lf 14496235556) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9740205152082650513412) (lf 3490145) (lf 8560172049193664806954) (lf 9740205152082650513412)) (node (lf 129204361715851) (lf 756690504137375772) (lf 129204361715851) (lf 129204361715851)) (node (lf 14832787653) (lf 9298140903429819285568) (lf 14832787653) (lf 14832787653)) (node (lf 16846315699) (lf 1044909887320064008) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161240211) (lf 837759151358033948) (lf 134155988795496) (lf 14161240211)) (node (lf 9076653869361651925158) (lf 94569274638376) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029675162) (lf 12818907144) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329366109) (lf 7248052236) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12550627467) (lf 13825761358) (lf 9003002008747719229510) (lf 12550627467)) (node (lf 516155) (lf 131952938975276) (lf 516155) (lf 516155)) (node (lf 1990887) (lf 122608700391460) (lf 1990887) (lf 1990887)) (node (lf 1157563658807279808) (lf 828743699055018004) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 352291) (lf 119854821228579) (lf 352291) (lf 352291)) (node (lf 99135754527523827993837576) (lf 105565599039546) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7315742763) (lf 1004411580500721714) (lf 7315742763) (lf 7315742763)) (node (lf 3359031) (lf 990893079265738788) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335429) (lf 3293509) (lf 1098989367538040868) (lf 1335429)) (node (lf 127005875314855) (lf 756683910288834576) (lf 127005875314855) (lf 127005875314855)) (node (lf 14765605060) (lf 15033172040) (lf 14765605060) (lf 14765605060)) (node (lf 7584211051) (lf 1004418178778546244) (lf 7584211051) (lf 7584211051))) (node (node (lf 24740957921293) (lf 3482023) (lf 127555697705016) (lf 24740957921293)) (node (lf 1417386) (lf 117658213859356) (lf 1417386) (lf 1417386)) (node (lf 1098999269451923604) (lf 1135026961187029064) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 7986896951) (lf 101164197019656) (lf 7986896951) (lf 7986896951))) (node (node (lf 5838921751) (lf 927848736896958504) (lf 8117459206319666413624) (lf 5838921751)) (node (lf 94905178124558541550665754) (lf 131952670539816) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053766813) (lf 778252) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056891) (lf 909824986230177804) (lf 1056891) (lf 1056891))) (node (node (lf 990895282853224602) (lf 837769597188259894) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1597507) (lf 1008900880974020652) (lf 1597507) (lf 1597507)) (node (lf 6778560549) (lf 1004421475300212774) (lf 6778560549) (lf 6778560549)) (node (lf 3293453) (lf 7453367392674450538516) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1409392645) (lf 3359055) (lf 103365233573926) (lf 1409392645)) (node (lf 57728185999397) (lf 117657408552976) (lf 57728185999397) (lf 57728185999397)) (node (lf 1695889) (lf 14630715482) (lf 1695889) (lf 1695889)) (node (lf 16040911023) (lf 1004418179181199434) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892722831) (lf 3187075) (lf 127556503011396) (lf 13892722831)) (node (lf 1466419) (lf 8265006121918684200988) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571222) (lf 8265123247394833252438) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 70926621024345) (lf 8560117987306438590472) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 10805747849) (lf 927836092177694764) (lf 7305793462074738245692) (lf 10805747849)) (node (lf 1548349) (lf 864783495485456424) (lf 1548349) (lf 1548349)) (node (lf 1843423) (lf 747678908379611156) (lf 1843423) (lf 1843423)) (node (lf 2056439) (lf 103361341259788) (lf 2056439) (lf 2056439))) (node (node (lf 1269903) (lf 981890282822516800) (lf 1269903) (lf 1269903)) (node (lf 1613957) (lf 11677532206) (lf 1613957) (lf 1613957)) (node (lf 16040911047) (lf 14966734898) (lf 16040911047) (lf 16040911047)) (node (lf 3359007) (lf 1044926379994693668) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9597689991) (lf 3391835) (lf 8560262118987189125158) (lf 9597689991)) (node (lf 32438747504683) (lf 79172890853392) (lf 32438747504683) (lf 32438747504683)) (node (lf 14698602707) (lf 9298023806540972556346) (lf 14698602707) (lf 14698602707)) (node (lf 7852679219) (lf 1099000919121363032) (lf 7852679219) (lf 7852679219))) (node (node (lf 1204243) (lf 9664225296) (lf 120960372670546) (lf 1204243)) (node (lf 65424767508519) (lf 963856090218020892) (lf 65424767508519) (lf 65424767508519)) (node (lf 51133398278219) (lf 122604673818632) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980598971) (lf 81371108376588) (lf 16980598971) (lf 16980598971))) (node (node (lf 1269787) (lf 12214255651) (lf 7748542345840383574084) (lf 1269787)) (node (lf 139100906021021) (lf 7084333445201925619756) (lf 139100906021021) (lf 139100906021021)) (node (lf 942181) (lf 1004421474092253204) (lf 942181) (lf 942181)) (node (lf 8658034801) (lf 115455969345548) (lf 8658034801) (lf 8658034801))) (node (node (lf 1319069) (lf 1008919577168183374) (lf 1319069) (lf 1319069)) (node (lf 8486466157489704943750) (lf 927837188803641390) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108807751456828358694338600) (lf 14764728412) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3162411) (lf 16375513124) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11342520453) (lf 3228003) (lf 972870985248866346) (lf 11342520453)) (node (lf 8633859947400709554314) (lf 756690507358601244) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14161584277) (lf 1080969471739166784) (lf 14161584277) (lf 14161584277)) (node (lf 68727597867123) (lf 9127100424) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1243008891726479364) (lf 963859940924637212) (lf 8117477217419641045042) (lf 1243008891726479364)) (node (lf 1515577) (lf 7600833269868454576168) (lf 1515577) (lf 1515577)) (node (lf 68725987057755) (lf 1004410478170505224) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672658419804) (lf 990883183660941324) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1286173) (lf 14631067738) (lf 972888577434910794) (lf 1286173)) (node (lf 1564859) (lf 7600878308063751618604) (lf 1564859) (lf 1564859)) (node (lf 1925315) (lf 122609640030244) (lf 1925315) (lf 1925315)) (node (lf 3219847) (lf 91269397528596) (lf 3219847) (lf 3219847))) (node (node (lf 1466531) (lf 123156242038880) (lf 1466531) (lf 1466531)) (node (lf 58829979639883) (lf 119859250413626) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943819) (lf 122607492759602) (lf 16040943819) (lf 16040943819)) (node (lf 3391803) (lf 972880879511109668) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335431) (lf 3260743) (lf 1098993765584617508) (lf 1335431)) (node (lf 8486322024707362447522) (lf 774698305577123856) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12322848423038629232654) (lf 117661569302606) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 7449960527) (lf 1099000917779185732) (lf 7449960527) (lf 7449960527))) (node (node (lf 9887652997285959254020) (lf 3178869) (lf 108864268189756) (lf 9887652997285959254020)) (node (lf 11142112669538808283150) (lf 10469965852) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 65426915254343) (lf 131949449314376) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880247) (lf 111059801817096) (lf 16577880247) (lf 16577880247))) (node (node (lf 1761431) (lf 878297596391964716) (lf 8560199078488010473528) (lf 1761431)) (node (lf 138001394393267) (lf 819747495990444072) (lf 138001394393267) (lf 138001394393267)) (node (lf 16980386013) (lf 122608700391436) (lf 16980386013) (lf 16980386013)) (node (lf 1007735) (lf 1098976173398310924) (lf 1007735) (lf 1007735))) (node (node (lf 270351) (lf 864793393975787578) (lf 270351) (lf 270351)) (node (lf 680003) (lf 8265069181109560524844) (lf 680003) (lf 680003)) (node (lf 134155989721284) (lf 1099000915765919782) (lf 134155989721284) (lf 134155989721284)) (node (lf 3457297) (lf 945837292856688660) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630683653) (lf 3490127) (lf 118758396592166) (lf 4630683653)) (node (lf 10920940896786378424328) (lf 9664659472) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1843345) (lf 138553498501216) (lf 1843345) (lf 1843345)) (node (lf 70926084186217) (lf 122609103372362) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13892706439) (lf 3539325) (lf 118760544075846) (lf 13892706439)) (node (lf 11289920815357025861650) (lf 963856087936204828) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 53332287348809) (lf 9298167937122211463254) (lf 53332287348809) (lf 53332287348809)) (node (lf 113643749955258445950812216) (lf 7969840191345168711688) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14563844233) (lf 981879287706239020) (lf 8117477222917199183932) (lf 14563844233)) (node (lf 33539064438813) (lf 1008898681950765096) (lf 33539064438813) (lf 33539064438813)) (node (lf 1843297) (lf 9932890132) (lf 1843297) (lf 1843297)) (node (lf 2023663) (lf 107759387836428) (lf 2023663) (lf 2023663))) (node (node (lf 1564823) (lf 117653516124195) (lf 1564823) (lf 1564823)) (node (lf 47834057990151) (lf 131953073193006) (lf 47834057990151) (lf 47834057990151)) (node (lf 15503777959) (lf 13154115652) (lf 15503777959) (lf 15503777959)) (node (lf 3178789) (lf 972870983906312228) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208351879) (lf 3277149) (lf 107763548586026) (lf 11208351879)) (node (lf 102816082665643) (lf 8265123208911926280208) (lf 102816082665643) (lf 102816082665643)) (node (lf 14698569875) (lf 1008911876090298432) (lf 14698569875) (lf 14698569875)) (node (lf 111830139851395719213236274) (lf 134155384815724) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 5570453523) (lf 927831143100301328) (lf 120960775323736) (lf 5570453523)) (node (lf 101717107957927) (lf 981870488727535644) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357961242) (lf 122610042732607) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250171) (lf 101158828146700) (lf 16846250171) (lf 16846250171))) (node (node (lf 6107127827) (lf 13087752250) (lf 1044942872938086468) (lf 6107127827)) (node (lf 139100905906333) (lf 100067101294636) (lf 139100905906333) (lf 139100905906333)) (node (lf 942115) (lf 122605479493652) (lf 942115) (lf 942115)) (node (lf 8657969217) (lf 118754504278028) (lf 8657969217) (lf 8657969217))) (node (node (lf 1319057) (lf 1008923975214694486) (lf 1319057) (lf 1319057)) (node (lf 57730333745223) (lf 12214403126) (lf 57730333745223) (lf 57730333745223)) (node (lf 1080992019110461608) (lf 1564780) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3359023) (lf 990889780730806308) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2885787659) (lf 3211625) (lf 118759201898546) (lf 2885787659)) (node (lf 33538124898341) (lf 6715389547731715719196) (lf 33538124898341) (lf 33538124898341)) (node (lf 14832836757) (lf 981897974504865864) (lf 14832836757) (lf 14832836757)) (node (lf 1675407239156768882) (lf 891787497707962376) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 151734483853316) (lf 1008913529384468508) (lf 8560280139982768406578) (lf 151734483853316)) (node (lf 66524816023593) (lf 8855211866882985787432) (lf 66524816023593) (lf 66524816023593)) (node (lf 1567320846489067610) (lf 1004418174752014344) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 139105067245757) (lf 11945787404) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 33537050976269) (lf 15033172035) (lf 972892975481421906) (lf 33537050976269)) (node (lf 11806208975238779568160) (lf 837764093523214380) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1597603) (lf 127556167467044) (lf 1597603) (lf 1597603)) (node (lf 3318163) (lf 108861583835156) (lf 3318163) (lf 3318163))) (node (node (lf 10773348921001831055364) (lf 6346382602065745772560) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12175328519691862294538) (lf 138550948364346) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 15772246187) (lf 1004413779926663224) (lf 15772246187) (lf 15772246187)) (node (lf 3350935) (lf 1044942872669356068) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155655) (lf 3506497) (lf 990900775847247908) (lf 155655)) (node (lf 88858040197222780681601030) (lf 8043483056850111528976) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14698504331) (lf 123158187999296) (lf 14698504331) (lf 14698504331)) (node (lf 13429788193594314408036) (lf 122607895412792) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11476885643) (lf 3309933) (lf 103366441533496) (lf 11476885643)) (node (lf 59926403964941) (lf 7084333436405832597532) (lf 59926403964941) (lf 59926403964941)) (node (lf 14832672917) (lf 1008923970718318664) (lf 14832672917) (lf 14832672917)) (node (lf 16980549861) (lf 6789149491433807593480) (lf 16980549861) (lf 16980549861))) (node (node (lf 1286293) (lf 11274616867) (lf 7305793459875714990136) (lf 1286293)) (node (lf 12416639145) (lf 102265856147496) (lf 12416639145) (lf 12416639145)) (node (lf 139103322218715) (lf 1099000913752653832) (lf 139103322218715) (lf 139103322218715)) (node (lf 139104664395965) (lf 13556596748) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 85837127663781805736280084) (lf 16107724912) (lf 9003056061838852423768) (lf 85837127663781805736280084)) (node (lf 106115557171361) (lf 8265006130714777223212) (lf 106115557171361) (lf 106115557171361)) (node (lf 7047258181) (lf 14966636582) (lf 7047258181) (lf 7047258181)) (node (lf 3260681) (lf 127553281785876) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335443) (lf 3457353) (lf 120953527566372) (lf 1335443)) (node (lf 31338833174565) (lf 9297933711458680799248) (lf 31338833174565) (lf 31338833174565)) (node (lf 13893197967) (lf 138552290541646) (lf 13893197967) (lf 13893197967)) (node (lf 16175194347) (lf 990900776048754758) (lf 16175194347) (lf 16175194347))) (node (node (lf 5301739535) (lf 3252619) (lf 12617351228) (lf 5301739535)) (node (lf 131403384971407) (lf 7084387479601361141788) (lf 131403384971407) (lf 131403384971407)) (node (lf 103367511432038939215052822) (lf 963883578008715342) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528440393833) (lf 9127690248) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14429905047) (lf 819749701120606252) (lf 8117540271112959230008) (lf 14429905047)) (node (lf 138001260109995) (lf 837761894499958824) (lf 138001260109995) (lf 138001260109995)) (node (lf 16980353181) (lf 122609640030220) (lf 16980353181) (lf 16980353181)) (node (lf 909407) (lf 972878680487821324) (lf 909407) (lf 909407))) (node (node (lf 86441664369572614215221262) (lf 1008908582051905594) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1613893) (lf 8855446056262632734764) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 1004411579963850794) (lf 7047274535) (lf 7047274535)) (node (lf 3293461) (lf 990873289130475540) (lf 3293461) (lf 3293461)))) (node (node (node (lf 107762072748165) (lf 3359063) (lf 6936804525309719674918) (lf 107762072748165)) (node (lf 101166412513416) (lf 8265006115321614434320) (lf 101166412513416) (lf 101166412513416)) (node (lf 63228026216531) (lf 8265006136212335362102) (lf 63228026216531) (lf 63228026216531)) (node (lf 1657395039200706664) (lf 115455969452114) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1224988445433233416) (lf 3506559) (lf 115462277578826) (lf 1224988445433233416)) (node (lf 1089973376620322978) (lf 1134992876326420508) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1549304248486510664) (lf 9298167939321234718810) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 8389615707) (lf 8560262102494514708488) (lf 8389615707) (lf 8389615707))) (node (node (lf 14564139145) (lf 94568939716652) (lf 972880880853516348) (lf 14564139145)) (node (lf 68723839311901) (lf 8265123222106065813544) (lf 68723839311901) (lf 68723839311901)) (node (lf 12987084341976450662432) (lf 891794096455729172) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1827007) (lf 108858899480588) (lf 1827007) (lf 1827007))) (node (node (lf 1318945) (lf 131952334995528) (lf 1318945) (lf 1318945)) (node (lf 98531217821735768159698950) (lf 864786794020339758) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642341) (lf 13556768842) (lf 66528037642341) (lf 66528037642341)) (node (lf 3326245) (lf 13288128548) (lf 3326245) (lf 3326245)))) (node (node (node (lf 7305658333200028598407) (lf 3408225) (lf 11409391658) (lf 7305658333200028598407)) (node (lf 129204227498123) (lf 92369446043676) (lf 129204227498123) (lf 129204227498123)) (node (lf 14564352197) (lf 8043708263219759530048) (lf 14564352197) (lf 14564352197)) (node (lf 16577880275) (lf 882780298318807048) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013723795) (lf 774708756574732316) (lf 14764834908) (lf 12013723795)) (node (lf 135801968418983) (lf 9298239962830412316700) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003407790235) (lf 122604673597448) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727732019293) (lf 118753161674764) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14698127515) (lf 589891) (lf 8117540278809540624454) (lf 14698127515)) (node (lf 1135011022429847708) (lf 117659287601196) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1876163) (lf 1826852) (lf 1876163) (lf 1876163)) (node (lf 17248952545) (lf 1099005860212703244) (lf 17248952545) (lf 17248952545))) (node (node (lf 1335331) (lf 1008926174237950042) (lf 1335331) (lf 1335331)) (node (lf 57729259970569) (lf 131953610063926) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925227) (lf 16376389748) (lf 1925227) (lf 1925227)) (node (lf 3162419) (lf 909828284765110308) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 972888576092618788) (lf 1106053)) (node (lf 96218610196615) (lf 92368640737296) (lf 96218610196615) (lf 96218610196615)) (node (lf 1663173) (lf 13825065032) (lf 1663173) (lf 1663173)) (node (lf 13429788191944845590572) (lf 909834883244310596) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 15944059559947) (lf 3408241) (lf 115461069619256) (lf 15944059559947)) (node (lf 59927477723149) (lf 105563585773596) (lf 59927477723149) (lf 59927477723149)) (node (lf 990910679371776148) (lf 1008926169741606984) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 8121147495) (lf 7305676339897124077576) (lf 8121147495) (lf 8121147495))) (node (node (lf 3691175955) (lf 819747502097350696) (lf 882806689282687032) (lf 3691175955)) (node (lf 33539064487979) (lf 117659019165736) (lf 33539064487979) (lf 33539064487979)) (node (lf 14832853149) (lf 105014769303564) (lf 14832853149) (lf 14832853149)) (node (lf 1153060609606779068) (lf 15570108428) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 846764701413228692) (lf 1597560) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 9445602264933595545760) (lf 927836086473392172) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7315693605) (lf 1004411579695415334) (lf 7315693605) (lf 7315693605)) (node (lf 3195149) (lf 8117396136133673811988) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1409359877) (lf 3260747) (lf 93469628776486) (lf 1409359877)) (node (lf 57728185999399) (lf 102264245534736) (lf 57728185999399) (lf 57728185999399)) (node (lf 8781650092016033906830) (lf 138552827412566) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943823) (lf 1098987173548294214) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731956875) (lf 3473785) (lf 115461874925636) (lf 9731956875)) (node (lf 1071961176664260750) (lf 7600923335263932383260) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804116164807) (lf 9298140911126400680014) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528306077785) (lf 7305739390291907379208) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12416376969) (lf 864785697394393132) (lf 9003002001051137835064) (lf 12416376969)) (node (lf 9224227824150620029082) (lf 7896071247040891846696) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778331) (lf 134155384815628) (lf 778331) (lf 778331)) (node (lf 2105583) (lf 1098979471933243404) (lf 2105583) (lf 2105583))) (node (node (lf 1564833) (lf 105564055601216) (lf 1564833) (lf 1564833)) (node (lf 11953940559313576148996) (lf 1135001672419835948) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577798375) (lf 122606955888682) (lf 16577798375) (lf 16577798375)) (node (lf 3473693) (lf 909818389160312868) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4764803079) (lf 3178841) (lf 8560118003799113007142) (lf 4764803079)) (node (lf 1044936279962468488) (lf 981863889644355600) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12470404365078690807826) (lf 8855401025763917086774) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 1990771) (lf 1004423677678944344) (lf 1990771) (lf 1990771))) (node (node (lf 9731956873) (lf 734172510832263184) (lf 13556875338) (lf 9731956873)) (node (lf 1499191) (lf 9298086840443081441308) (lf 1499191) (lf 1499191)) (node (lf 15101272279) (lf 9298240000213807661152) (lf 15101272279) (lf 15101272279)) (node (lf 16980599027) (lf 828743699054886924) (lf 16980599027) (lf 16980599027))) (node (node (lf 972878684649324680) (lf 11678277678) (lf 1044938474891575356) (lf 972878684649324680)) (node (lf 139101174472891) (lf 1134999473396580392) (lf 139101174472891) (lf 139101174472891)) (node (lf 9445746397716005191840) (lf 945837291984273428) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 8658067569) (lf 111057922768908) (lf 8658067569) (lf 8658067569))) (node (node (lf 4362346513) (lf 138551552344136) (lf 4362346513) (lf 4362346513)) (node (lf 963883583311200390) (lf 1008901980485648430) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 62129453998121) (lf 14497079384) (lf 62129453998121) (lf 62129453998121)) (node (lf 3309863) (lf 14764703780) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9731907719) (lf 3514795) (lf 882798992701292586) (lf 9731907719)) (node (lf 129205167022219) (lf 8043537106642709839900) (lf 129205167022219) (lf 129205167022219)) (node (lf 16443482323) (lf 8855446067257749012544) (lf 16443482323) (lf 16443482323)) (node (lf 16309182643) (lf 666607514057605128) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161436819) (lf 864780749122306076) (lf 16375513196) (lf 14161436819)) (node (lf 9076653869361651925142) (lf 6715389554328785485864) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029609626) (lf 14966390792) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329366077) (lf 134148203511820) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14698111115) (lf 13825065027) (lf 9003056051943247773766) (lf 14698111115)) (node (lf 516151) (lf 11543707692) (lf 516151) (lf 516151)) (node (lf 1892547) (lf 122608834625572) (lf 1892547) (lf 1892547)) (node (lf 3162371) (lf 945837291111481364) (lf 3162371) (lf 3162371))) (node (node (lf 417827) (lf 1135026963804553306) (lf 417827) (lf 417827)) (node (lf 12101532535098123534344) (lf 12482838586) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7449960523) (lf 1004413779524010034) (lf 7449960523) (lf 7449960523)) (node (lf 3424567) (lf 1044936275599491108) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 972892974139195428) (lf 1597573)) (node (lf 127004935774343) (lf 94567664025616) (lf 127004935774343) (lf 127004935774343)) (node (lf 1695823) (lf 16107044936) (lf 1695823) (lf 1695823)) (node (lf 7584211047) (lf 1004421477313478724) (lf 7584211047) (lf 7584211047))) (node (node (lf 80999653353768227677749252) (lf 3506545) (lf 12348915768) (lf 80999653353768227677749252)) (node (lf 12617883818) (lf 119857237147676) (lf 12617883818) (lf 12617883818)) (node (lf 1098999269854576788) (lf 1080987063388209224) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 7986798647) (lf 103363220307976) (lf 7986798647) (lf 7986798647))) (node (node (lf 1237139) (lf 1008898686447255592) (lf 8560181064089500958776) (lf 1237139)) (node (lf 94905178124558541550600218) (lf 11275272232) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1843421) (lf 1826828) (lf 1843421) (lf 1843421)) (node (lf 1056887) (lf 990889780730806284) (lf 1056887) (lf 1056887))) (node (node (lf 990895282651873428) (lf 864791194952532022) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 565315) (lf 1080958476085690412) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 1004423674323501094) (lf 16443580645) (lf 16443580645)) (node (lf 3326221) (lf 882786898073387028) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2483134469) (lf 3408207) (lf 107763280150566) (lf 2483134469)) (node (lf 57727112224777) (lf 119856431841296) (lf 57727112224777) (lf 57727112224777)) (node (lf 16175079631) (lf 138553095848026) (lf 16175079631) (lf 16175079631)) (node (lf 16040714415) (lf 972888576562495562) (lf 16040714415) (lf 16040714415))) (node (node (lf 11745222795) (lf 3219847) (lf 13154222148) (lf 11745222795)) (node (lf 63225878470707) (lf 864776898415689756) (lf 63225878470707) (lf 63225878470707)) (node (lf 9076798002144061472918) (lf 981902374564741206) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66527500640313) (lf 828737105475076104) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12416458901) (lf 927848737165393964) (lf 8560172059089269456956) (lf 12416458901)) (node (lf 35738222026797) (lf 9298023796645367906344) (lf 35738222026797) (lf 35738222026797)) (node (lf 1827035) (lf 1004393986301149204) (lf 1827035) (lf 1827035)) (node (lf 2056431) (lf 891820483057057804) (lf 2056431) (lf 2056431))) (node (node (lf 1564827) (lf 1008911880586788928) (lf 1564827) (lf 1564827)) (node (lf 1630279) (lf 113261375242286) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 12819300408) (lf 16040911015) (lf 16040911015)) (node (lf 3440927) (lf 91266713174052) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10134560903) (lf 3490139) (lf 1044926380263669798) (lf 10134560903)) (node (lf 58827831894059) (lf 1134986279256653840) (lf 58827831894059) (lf 58827831894059)) (node (lf 16309215443) (lf 7896134307331279798330) (lf 16309215443) (lf 16309215443)) (node (lf 7986896979) (lf 120953527591004) (lf 7986896979) (lf 7986896979))) (node (node (lf 3422724115) (lf 13087408144) (lf 127557442535506) (lf 3422724115)) (node (lf 65424767508503) (lf 9298122869240100470812) (lf 65424767508503) (lf 65424767508503)) (node (lf 67626206978123) (lf 122605479125012) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846315739) (lf 91262015537164) (lf 16846315739) (lf 16846315739))) (node (node (lf 3959660571) (lf 12214362166) (lf 9002920942854914785348) (lf 3959660571)) (node (lf 106115557073053) (lf 783720897994670124) (lf 106115557073053) (lf 106115557073053)) (node (lf 876647) (lf 1004423673115541524) (lf 876647) (lf 876647)) (node (lf 8658034785) (lf 1098993765584617484) (lf 8658034785) (lf 8658034785))) (node (node (lf 10805813393) (lf 1008919579315667022) (lf 10805813393) (lf 10805813393)) (node (lf 48933166964805) (lf 1008901982096457774) (lf 48933166964805) (lf 48933166964805)) (node (lf 132506789404841) (lf 14967079004) (lf 132506789404841) (lf 132506789404841)) (node (lf 3244331) (lf 909824986230177828) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11342585993) (lf 3260771) (lf 101167015591986) (lf 11342585993)) (node (lf 8633913990596238000266) (lf 9297915703657241051164) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16443400341) (lf 9298239982621621616704) (lf 16443400341) (lf 16443400341)) (node (lf 68727597867109) (lf 828737101985251336) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 151734483853330) (lf 981874339434151964) (lf 7969939293626715226162) (lf 151734483853330)) (node (lf 35737953558569) (lf 7895981175048344272936) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332555816989) (lf 891817738707189768) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672658288700) (lf 1098969576328445964) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51129237069845) (lf 14631329882) (lf 8560280153176907939914) (lf 51129237069845)) (node (lf 1564855) (lf 8264961094718503436332) (lf 1564855) (lf 1564855)) (node (lf 1925283) (lf 122610042732580) (lf 1925283) (lf 1925283)) (node (lf 3260675) (lf 101165002326036) (lf 3260675) (lf 3260675))) (node (node (lf 10773096719422698307588) (lf 123158389522528) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 12175328519692063694914) (lf 123157785346106) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040943787) (lf 1099000916571226162) (lf 16040943787) (lf 16040943787)) (node (lf 3473723) (lf 1044938474622779428) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1597575) (lf 3293511) (lf 990910671452045348) (lf 1597575)) (node (lf 8486285992611741450374) (lf 7895981161854204739600) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12322920488879339945998) (lf 119860592590926) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7449960495) (lf 1004413780866187334) (lf 7449960495) (lf 7449960495))) (node (node (lf 9887652997286160605188) (lf 3228021) (lf 111063291478076) (lf 9887652997286160605188)) (node (lf 11142328850567594852366) (lf 138548935098396) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48934106488855) (lf 138546787582024) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781975) (lf 115457848393736) (lf 16577781975) (lf 16577781975))) (node (node (lf 12282159251) (lf 11543085091) (lf 909828287046959160) (lf 12282159251)) (node (lf 103916399583387) (lf 7896026211044618059816) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101304989) (lf 122608834625548) (lf 15101304989) (lf 15101304989)) (node (lf 1007727) (lf 846777889042399244) (lf 1007727) (lf 1007727))) (node (node (lf 778273) (lf 102265520717882) (lf 778273) (lf 778273)) (node (lf 1614019) (lf 927836089292013612) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 12819185706) (lf 1892455) (lf 1892455)) (node (lf 3490065) (lf 8117540251321749930004) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630814725) (lf 3162451) (lf 120957419880486) (lf 4630814725)) (node (lf 101716168335497) (lf 138548129792016) (lf 101716168335497) (lf 101716168335497)) (node (lf 1974417) (lf 16107110512) (lf 1974417) (lf 1974417)) (node (lf 13577380161132323242088) (lf 1099000918181838922) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13892968591) (lf 3359103) (lf 120959567364166) (lf 13892968591)) (node (lf 102816619585683) (lf 981870486714122268) (lf 102816619585683) (lf 102816619585683)) (node (lf 66526963769431) (lf 1080981566367072342) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643491687329514818043960) (lf 8560136001704948105224) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14564139157) (lf 981891932693938220) (lf 8560199080687033729084) (lf 14564139157)) (node (lf 68723570860077) (lf 92367030386728) (lf 68723570860077) (lf 68723570860077)) (node (lf 70925010313249) (lf 14966489108) (lf 70925010313249) (lf 70925010313249)) (node (lf 2023647) (lf 945864778902454284) (lf 2023647) (lf 2023647))) (node (node (lf 1826967) (lf 117658683621448) (lf 1826967) (lf 1826967)) (node (lf 98531217821735768226848834) (lf 11677925422) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 9076870068535266164902) (lf 14966882372) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195173) (lf 11945787428) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355835527) (lf 3293533) (lf 108863060230186) (lf 13355835527)) (node (lf 96218878664843) (lf 9298140877041540218896) (lf 96218878664843) (lf 96218878664843)) (node (lf 16309182611) (lf 1080969471201968192) (lf 16309182611) (lf 16309182611)) (node (lf 16577896691) (lf 666607512983797768) (lf 16577896691) (lf 16577896691))) (node (node (lf 10134659219) (lf 963859940119330832) (lf 127557845188696) (lf 10134659219)) (node (lf 135802102669491) (lf 8855446047466539712540) (lf 135802102669491) (lf 135802102669491)) (node (lf 104576584825608357357895706) (lf 122604673400840) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846119099) (lf 107756703219724) (lf 16846119099) (lf 16846119099))) (node (node (lf 6107389979) (lf 12886237248) (lf 9003056050843736145988) (lf 6107389979)) (node (lf 864795044787617948) (lf 102266124582956) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 106994141370981130044981282) (lf 1099000914557960212) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8657838145) (lf 1098997064119549964) (lf 8657838145) (lf 8657838145))) (node (node (lf 1581217) (lf 1008923977362178134) (lf 1581217) (lf 1581217)) (node (lf 48933166964745) (lf 113261912113206) (lf 48933166964745) (lf 48933166964745)) (node (lf 1080992019110461608) (lf 884831) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3408175) (lf 97863783039012) (lf 3408175) (lf 3408175)))) (node (node (node (lf 5033271307) (lf 3309929) (lf 120958225186866) (lf 5033271307)) (node (lf 24741897609229) (lf 774704902646890524) (lf 24741897609229) (lf 24741897609229)) (node (lf 16443449541) (lf 1008919572671742024) (lf 16443449541) (lf 16443449541)) (node (lf 1675405039932162148) (lf 972852292208590856) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 10537312403) (lf 1134996726765027356) (lf 7969840217733447778360) (lf 10537312403)) (node (lf 1405189058262908968) (lf 774711502937882664) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 1567305453124927516) (lf 1004421473286946824) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 139105067049149) (lf 12348489740) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 51129237020685) (lf 15033983072) (lf 8560280157574954451026) (lf 51129237020685)) (node (lf 11806492703664705601592) (lf 9297996777246626889772) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8929278100447367282850) (lf 14966161444) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326211) (lf 111060607123476) (lf 3326211) (lf 3326211))) (node (node (lf 10773348923200854310916) (lf 85771570872336) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14698537163) (lf 12885491776) (lf 14698537163) (lf 14698537163)) (node (lf 1126030764498567338) (lf 1004418177973239864) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3375425) (lf 107759387836452) (lf 3375425) (lf 3375425)))))))
set_option maxRecDepth 524288 in
private def p35861 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdcc1c5454f8a6a153a278c53709e113b629b84ec89d714dc27544ef8a6e13ba94ec3a1258949ee0f9927a8afb15f494e525383b2494a8eec53923b9485e0fa9216a3db0ddc8f6461183e21842972c8bb11721bda971c5970d114b860d08184855f086c11085b7055d4b7e01e83aea5bb46ac1d752db81b24a9a3d3c8630f4e03e296cc56d0d111f4645687d0a5af0474951814a909721bc42547ef915a1fba96ad1c705754b4e316864ca5a305940c752cf8cfe0ebc40a88a2a59b035c95352cb83b20e42964c1df07214b1e92c88a285531d2415481c4a58b01942de83d4a58702ec05b802a875f0e5c1d752c18ade007c10f52bf8a5a1d7c2a152bd9f0a428c0be8f0ca577055c0c352b982de02bc0e247b3839a21c40c3880b0f654a860e992a0a56f07740a452b58daa0cb22a3c52d0a8d4ace2d985e0a56318a4313857ea55f0ddc08d82eaa55b21a4455c8ad11554aae2d985dca5531cb439a8708a54f0e5c01e80f923560eba952c7610e154a8e29c87cd25261a7c25b52a18a5a1d7c2a1921f07054a7e1d185fd0afd4a762b7801f04410cbe1ba832ea53706a40d98148a53317b403e855f04b221ec3edc7fd0fb54a5e0d881bf02914a56948929380b20882948c5bb0b6e1d2215dc1ef05754a3e0ea8148a51b0a3c76c528b8daa0cba90cc76124314a26036887f90fe1e264318788a50f07740a8528582360bc2941c3a10b620f428e2c1f10b6608723eed1c50fb94a0605282a086630dd4198527f86ea1b54198527d82ca065293dc5fd011609da158c379056149e61b981d9071549b69369158a4ef161c2ea5275855a49ce31a86310afd131e24d84c6a2b307b403e825aa2a749cc8ac83e122a51f5614387d4a4e70f9c1ed916887271dac1c9527187ce161c1d7526f884a1032936d1c30f1949ae3a786f6a4d3047425a51bf873617cc8df9262a4cf00e49305265835206cc0a5526383da020412d52618b1a0ec23eac58d0bda0e5c0f6807d0072096c3ea83b0902b218c40a525f835206cc0a8525d81b200ec8ef925ba3aa03e292cc8630f4d46ae40b87a98ffa1ea23ebc56b0ada1b823e6c5bd23551e762d986ce8d2b07443ad852d0c360dc4052830d10ca21ac46088950f6a1f7445f879d1126495415080c90196190c32282530b4e013403e802d0bda160c12d87d90fae218c453877b10ea1f34006855f0416043c34a81a70e5205543628330a4af1dac0f28390a4ab186c1b880a5053d494e1ad92518eca0e42927c61b0c0a190a926c7530701492e296875b0a8949260f18390a383162c8e052478caa035c07c82bb248b1f9c3d15161810209623f3c8b50fcd054e0a985930b1e45820a9cfff0b1640020a7c14f0356054a921c0ef08c5203e3c1880ea43b0dac90e43ad80660eb2920c3a100be02fc1ea523f8a7246cc0158161038948f63ff923b91821f7291ccf6b04523dd291bc8670f5b22ec3d6523583be48ce08e8150a4631d6c296861908421914917d1c510691b3e36886cf0afd48b62fa8638843f07c410f51ab83e246aa915c373072548a60d080c8a44f056426f52258c361912911c6d708b613b2910c52d03a648742a2921f900e21b6437886ca43b074c1c2521b86ea1b7490cc6270e91146e29a851b0a9d485e33780ef05914856059819983c6034a0cbc197035206628fdc55f23f6183a909c0d701f548462c481fca41f16ac02983c4a41b021c2b8856f0ad609e40b4802a916f1efc3c1c8b70f05482e027806ca4131b543a452078ec21c22902c60d2407220c3e05201846e07ea8ffc6ed0c1d47f63b8880ca3f7220445a8872a3f31bb434051f783d200dc14681fe8f4b17ac305477990261de43d280f4a3eb0c7c0e251f3875a47c630791eb9022220e45388828fab47ac3ea51ef8ef2228434051ed8d46049c177482b905647ae45a880ca3d320ac45a87bca3cf04d409481c4a3cb164401e83b0a3c719b436f82caa3c3036407d51df8b2607fa8eec6a3024e12d28edc1cd034e150c3da88c110c947661ce865301b2114a8ebc0fb23ab1f0c8e9c88b0f4947460d681ab05621cf417851cf8c5a0ac28e6c6d309d918462d9824105c20184110460d8c22154c30651cb826e04ac0e251c98bd6183a070c5570ba5037e07080df0389471e3f388b51139466e1bc82ae8e2714ec31b842e8e231c443958712903f07d48cd47cf8f9e218c40f51c59182223240cc8b510551dc63b88818a38722d43ea51c18dde183a43ec11d0389210e3bc88428eeb1dd443e51bf87f61df43ec48318c1e20ac45a88808f9722dc3e542ab86f20aaa3bec77d10611f2645a87c8a37b1f2445a87f0a377229c3eb51b98b4e17528dbc86b236b22543ce51b38242049401551b18246047c01551af8232045c015439186e60e428d6c0a5019546ae0328220a3530d340ec839087070dac1c151a781c60b228d2c7330e5e097c15751a39df20a3483351a19db23f4c1438fb8a33f07c41518270a33b0a34789519b81c619941645199835606cc0ca51978e621cbc1d083a3085d46560d681b503293b0e1ec83e707c63b0a0fdc1e903f50b060f8856d0582088a8c9c7330e5605941974ecb80ba01840e24e6f860e046c0a743ab872e0eaa72fd1931cbe00b40188eca9cbf464c73780371cbd464e0178035007639828c8c28505163ee28c7c1d30701) (ReplayFast.packedGroup 6 0x10f42188c3f147a30943a785cf0c32029c1dc8645245e1082991c3b907dd4c860d08316a6270e1c2928fce97d32fa45fd8b6f162e48540698bbf016202bc12a8203043609c48174439a5ae01e21c3cc43153a4c4c54e8c1918860e1c605836906c61d4c0e58438a607032c0538431184910e619a8383100e21b42a28c3b066a0e0c4028893100e1e7c9818439147a110643180cb177e0284053825d233618dc6124439962e110421c8c3f263f309498ec5cf26371864322530380d24c0a1c3c38725714c662a2931790da225a3d0c7a101954c56316919aa60b18dc8cd4387953a310c1c38c0b260a4c4e27984fb18764c460f0930ea60b0cd40e582f518861d4c1c0880710da1f4c2a28c3a8fa713443e953039f9e4c0c73a47d383c24c121c3ca9d18860e1c3e984f309f630ec987c4d10a9d4c3631282a0a60f03e43d487ba8fa72a749838c3b039a310c3a8830517d20e1c17a8c190fa612ec0a3854310d221247e78e750976133423c8c2d1f8a1a6408a83db094d1f4e0e68c430ea22fa460c8b171f9e3f3425e8c2d023a4c3473a91ff1f52080c5df930f047a1f4c4368544a61f2c5c2e783e307ba30fc7e28fc7239e010c02d80b300f14c367e6806907ca052c2438fc4a61716642d885e0a61321943f9833506962fec0ab86c9062e094c14a530789a20e1c982c5170a9d4c0e58b806b147a15247e6844107d20f947e88fc50b321792980d2fd03114bfe06587a10c894bf68da87aea5f7210c40952f98d8e137297bc1bb02a14bd637c88a110cd4bce96292f1a36e032a977c2311fa10e4e1b98392a5db029c61252eb902a1ee23edc7db0f754ba6080814ca5af015402b81c4a59f1dec3dc52b983be48aa951c1a710f54a6606486430f431e8444c52958b224b3a946c0a701954a165f48203177d4a067e285911fa949d63a884fb0a8549c67318ea7050e3a2a832cf0f21d60a1c832526f8c5a0ab23fdc7fb10e14986077866f0595497637b858b0df11a561ba869485530de4154524f83da4a62926c3a324dd476e29691daa3e70e5c8f942af83e20aba923c1f125ad489e1bb9284a4430de493a521983e24a52908c1ef248d47fe0f892a2a3f31d3c92751df8b1647e28e8c58b23fd46fe1b59220a31f14dc95c5161806649c2464c6d12431231e04091be918b0a2c94648c386e24a02460c36b249922fe0f4925c91770e5c93043ad872e0eb245cc5f322c122d62979226915b06bc8e848a78076477a44ac1e9242121be01e921283ef07a40fb438586d60e1214fc371053d096e0f6825a84b307b412c4863839e46b22a2c52d0a890efe1cc83be878b0e641e242db86de0b6a105c1eb041508260f58208840f07ac10342a186e20a8214ec37105390fee1cd83fa83fb07a40fe41f983d207e20ffc1e903fd0af60f782bc90af0dac8c7438186d60e021bfc36b06fd0df61b5837c901700f41d543a9872e0ea21d8c397076111461ce845087830e641e043c387320f0a1e3c399078d11361ce844c889f0e7422744db8a5e136a26fc52f09bd107e299841e8f6f202c3db4809901620223fdc80b0ff51f9640587e48f43202c3d041a790de069a3d8c86f0f6120f6437883c905321bc42b479f90de1e7a3fec86f105100363fe800c8f8f1ff43e347978ffa1e5a3c5c7fd0f151dee431877a90bf218c42f479590c61e52422c8631089224e44a88929077225441d4827912a209a3f0c8950fc121264568848904b22b4412465d91761972450c8bb1171215645d88548feb22ec3fa4877918221da3bfc8c10efd214e4608852908f23044234835918220d23f9c8c10fe51fb646087ec9117222c450485d91162172428c88b10a1216e453885a905b229c4164791914e1e42439c8b510e51dbe45a876e907f22d441f472991921ca244dc8c30e5121ee463872890f323143944877917e1ca232ec89b0cb9157e43b855e90eb21d42af487390e6157a3ddc87b0abd1ee643c855e834f1ee40d347b78f76069a3dac7b7034d1dfe3da81a6801b1dfc006477b8ef600323bbc77700191dce3b9800c8edf1dbc00652e78846103218ac36d06290c5e1b6831689bb14bc26e44a38a62128a252c5310949129e29884a6883b14cc20e441b8a66106a210c53308410fe61cd83f887fb0e6c1fe43f787360fda229c39d08a5150e29685428a8314b42a052bf83a64afa95ac3752569473629b91cc872707941c9529383e24a4a934c53924d14a7e0f9929ea5170dd494552c583a2492a90ec75f2439498e2f99262a48719bc92151e5872e47928fbc58f23ed146e0ed851aa3c707d48f1520f8732483a911c5372445473e1bc91ce855b0de415642b386f20aca217c53b085d09c60f9827084eb07cc13a427383e609ca274c53709d110361d1840ca34f07d48d342ed86ee0bb2178c37705e10bce1bb82f286670dd4199432d86ea0cb2195c375065508860f88220843b07c410e422383e2088a13bc1f304ed467e041919e858b07d416242c983ea0b22231c3a508c5086e0f8821a87a70e841e944b98a7212e225bc539096d12d629c84b485d70ddc17542ef86ee0bba8d2c0b7234946a61ba91a8859b07d416642c783ea0b1a165c1f5059509e60f9827887ab0e841ea43d187420f421e6c3a107990f3e1d083ce896314e425844b38a7212ca1c6c37307190e3e1b9838e8717)) (q (ReplayFast.packedGroup 6 0x14dc3699377245e4ac432692b30bc216bc3a4837906ee4a146c25301883630ec0e69309047a2c5c19a934118160d641a78b6f17f6055c21f8a3d012a4c04999537789e64c963428708a6134ddc20d8c3b2612302c0e98c43047a2c5c19a93352682201c27984f50f3e30d40b39325266628f2992c1d726494dde20d8c3b2612302c0e98c43066a2a749bac4fb26814dce0af84dea6e30afc175536f835a06ec0a5536d80b2087a9a5c281205d4c2620d8c3b18861d4411e8b17269628f40e89309153a07642198c19184a01ac05380cb236a21ac2a2936b89e613d461a810726d3059c0c8534fa5ea1512984c41b187607443a8833509f61514433886b0f5a46d49148095261148a69148188a69710fc11e53478b66087a2f4d3450705106e21d823d962e0cd461f823d0e964d1c61d85e90836302c3b681d307060d541ae88070ffe20145fd8b6f0f3e1fcc449934b269e28f29a5c41b268e4d2c61d441b8bd24d1c61d823d0e561d2c61f8b17066a1d941ab834d18862dbc5fd86050d9230642e78641112e223c41e88a10df213cc27a8c3502ce13b4277845507e60ffc6168c250772186420d536782ce13ba2f4d347187608f4395874b187e2c5c19a8a9d039a17a4605876d26a21c14403880510da224c60c85cf0c8a4d042a3861909ee12f46128c3526c730b41ff935f88aa13a29adc619083d17a69a38c3b153a073411e874b187e1d9462184fb0a8a4d7c2f45347847a1d2c58b83350ed6302c60c843d086228f461281cf00d64d1a9a4c15909f21ebe36384de8bd30cd49a6423d847a2c5c19a8c3f26b617a41ad835d18162dbc9a4875d1876074c1c18807100a1e7c44987af147a30642e7806b0c820a3406647af981630fc3ae931f162d17a658b8c3f26b608f419a8a9d0f5e302c0e5875d26a2201c402886d0f3e224c2f48c3b2682151c27984f7186a1b4c9b18a3d26ce30941ff84e908aa30b425e8c18a6cf029c30c80cb046e19129b1ca9d066a1ebc6058b17187e4d4440288930eba4c7a9b0c3ff09dd17a619a8c3f162e4d6c54e87af18164d444028893100e1e7c3ae81cb0dc608f421e8a3d1832173c03586450c8203342f493578b1e0a348fb9331a406183a3d7ca9d162e30fc9ad823d066a0d641a78b6f17f6055c9b08c3b0eb607343d78a3d012a2fa427984f7186a1b4c60c85cf00d60334998935697d307345f447af987e0cd458b823d26b60d645b7834f17f64d8461d8c19039a1d6c98f889710da151429187af09ee30d29b0c157087a28f460c85cf26ba01ac3cc879f26b21fcc44b8715062e0a04320535b987e2c5c19a8c4326b64d8461d93631816074c9b2d341265713cc9955363962e30fc621823d26b64d8461d874f066a0d5c1a68b6f17f618143649321177e30642e78641112e2234447879f0fe6228437c84f309ea30d40b39363147a074403580cb019a068413f8316a6c7076490a8191027648aa990c6c923f2186c12a888d24761fcc990829ea6c31d3c19a81db0a3e4d242a78c0b087a10c41ab8a3d184a30645b786190b9e181431f8897107a133c9978c2ca6b730fc621874f066a2a749ad8c3b09f607342a29341269a302c9afc60526134c245b7535d887a28f40e4806b26054d6e54e8c3f18861d3c58b843d147a30642e7806b26b30724218930326af30943cf8619112e19129aac14724554d4e1ff864782e21b7c27746418c8e1c64320535183960e1a9a6c86710d6228444986f90e3e190a1c3c75d070508f658b8335070e08f41ad8c0b269230ec3af81d30706201c3cf934d147a4d44999cc1900d6032c0539332a6a34d3451e8387047a0d6c6058335162e0d745b793491876074c3af8383100a224c3ff87f3100e1e7c1aa8bfb187e4d3e60c806b0b9e033406586450c8e0a1c0d0871f062d4d361c3823d06b6302c19a8b17269230ec21f934b98160cd40e98b170ebe0e0c4028893187e4c7e21a931f18314d2621e843b0862306451e8c3f184a01ac0e7875d268f029c1c180cb268b1e7c40353438166466a99ac75f07054cc63ad83ff09de13a40da8455185a12f42a3886910d6209444983ef0c8a0edc309842e847b0e1c11e84f3153a4cc461d84f7186a1b4c9178537131e262c99a87090d0a4ac432685e10b5e35943a45335962e0e1c11e84f3153a4cc461d84f7186a1b4c9178c3f183217942e78fd0a45f1a1c38447af8b9e1d6c3698435245e309425d84bd0c3230b4322811d08aa225c27484b3107a0fcc1db841a847b2a749988c3b070e08f43d78a3c97d34b1491b81888f5f073419a934118160d641a78b6f17f602540ab81890f5e1eb48da886701924b140539334847b30641c38a9d2662077461d81cd066a4d046058359069e48ac17a8305047a10fc61f423d839a4d046058b170b9e1d6c2a288690fa208f40348be8a6831d7c99e8382a67f053c08d830aa67b487c2a2533b814e107a917c43f086a30fc61285cf0eb618649178644a673165c2f053379126191299acc3f266710cc6125331953a07841c38b17087a28f40e4851d0a9e3064267806b185a4c0c3cc8835265f10c421d8c25187e029c996c61907721082989c809113148be98b8546870f4c4c2798387188648bc61d932b89ea30d4994c167264f0754992c107032148be98984f3070e30646218b1703b6153c2678c2d0876) (q (ReplayFast.packedGroup 6 0x219491d80a50c36489446182310195095e51e823d04ae262492b8c0a931310ec61f81c9047a1d74981838706720d1c5fd8c430daa1d8c28e870e8d2b0d1c2204257987628f412b8c0b0ebe08940e4823d26ea310c34a8761131a15144c48bfb0daa148c387498d847a13cc27b870f0da630d24c4c339039221c440493348d2b30ec51e81c9047a26344c48c3f26c60d0c19c8b6f17f64eec5df80a50d2a4b140c184f7019230d43cc8171247649fe93f825324a94eee12e8296a6c728f461f8c3b0ebe07249a0838709e613dc4038c3510da4d8c2a3537583920d1c9ba425783be095a9dcc25d26f64ede39b8330a75f08f49d7834906822dbc5fd829704ba094c92a8bbea75f08f45f48b6f052e094c92a8bbf04ba2fec0ab93a78d920c5a12bc23d06120e2a11ec257087e08f243ec53910f94e863a993a4847b4e8411e53a587061be44508800a74310ec12b5399904e21aa9c7c10501fe00aa11eca3d047a30ea995c255062d08f611e8c0b0ebe074419a932b266908f612b939104794e1e43c93839092129a97ac4cf2465095e97a8c3f04ae0cd49c1835b087a302c51e875d039e4e1a9c1d2f5270610f451e5383a5ea08f49c181cf2702302a9c1cc3f18861d3c97a8335271e4e0c97a478f813a17543ba878ea71f302c9c3c387260720144498807107a1e7c98152f5987e30ec3ad825725ea0d6c60581d3066a0e1c995c80710da151c9a084f326554d86369816726c14cae25d8257047a263c4c58107264e05840b1926500ea01c401552f5988630ec61f92f504ae4e1c9958c0b03a64e629c3c25706ae2dbc1a68bfb047a0cd4990938ea5eb310c61f8c3b04ae0cd451e81d125ea4d946055363983212ec61d9363097a1cd4616845524d14bd612b823d066a263c4c58357069a07645b78bfb0c0a1b249908bbf25ea13cc27a8c3502ce4d7c980872b0e5e13bc276927b08ba4b0c8cd535f8216064297ac75b25ea4b12976c3f3083d48be04a93ae84af4bb49d28257187e10fc976463185560ac4318827686031b4c9af4257953a073412b8301066a4e1c605835f26821b5427984f7245e30d29c3d3b7153a073418083350e0a1d94605934109ee4e8461a52eda70e30fc97693a6a70f28f49768c3b066a4ee49c38c0aa7730c049768c3b0ec64eda976ca3d25da30fc2198c25014e0c049768c3f0ec22a7412b8b6f012a072411e8335019246d440293352602302a976ca9d04ae2dbc04a81c906020cd434b875b09e613dc61a86d32772302c1af937d26ee4bb29dcca9d066a095c5b7869709ee30d427993a1276f4c0411e53b58b2a00fc1d481fd27671f1c40b53b1a36e151a9d7c0a504aa032492a93ada4761e629d0c3010da62a7412b83350eca302c1af922f98324ddc9d04257a45e28f421f8256a75701dc0ee9389275306ec0a4522f84ae48bc9d3c43b18754e6e0f0854ea45f0c041ac8c0b0ebe095c54e81cb066a4cd49a0880709e613dc436879f107a30d42198547184a029c0658c1907be48bc2108625177d095e12b939b274b10f461d53a3a3620bc29cdc257153a0c041ac8c3f273613dc61a84f318160cd421a8c19274330949cfc6190eba072c9a88807100a21b441e88930a8e191491783dd177e4e760568420a737302c0e5939884af30fc180835918160cd451e8257270f2a749a888051126201c41e879f0eba072c981d3872605095e19a8c3f153a0c041ac8c0b147a4d44403886d0eba072c1a98bfb04f61b8c11e822518764d042a384f309ee30d412b8bbf183248be36984bb097a30b408e8455239a13a425a81b50e5a1cf434d869f245e4a7c8cd5363987612f49b1844284af4d4440288930ffe48ec403879f0eba072c052861b053e0a849bc937f10c6191412b8093009a160c1f4860f00da1e2c4444be989f61a5a220c1cb26e90c066218a9d047a110461d830116de0da45f48c3f27231da4980534d8dbe13c2980c1df26012fa619a84fb0c0a1d440e6934d0a891a5e0e68095258a2fa443581a1236a0322180c301153a310c2208c3b09f6073434b9390a7330cd49a05397897a4e561dc93938d320454253469784f613ec3a881cd066a26344c4834b17f61514311c6c902ae0db427d8751039a14b443288670fe61eb44508317062a061c0c486f90dee497403e85ed0caa035c305888123861f9c439825905761a5c311887686032a746218441187613ec0e6830127230cd49a08c0aa71f2efc9c6c0b3271301dc3f8c1dd01a50c061a58bfb0d92055c1b6837b09f61d440e6852d047a089419a898d1312151443288670fe61eb44508317062a061c37c926b24ba17b432a80d706124e243f8880d23ca0c04849841321114e2e08d82eea7131f9c43982bb0d2e185c43b4441888210ec61f4441847a11049c083688883310c3a78a9d066a4e0c6058363039610f451e9351100e20143cf883d11264e1c220533b8c324cea9c3c4311832309430c9385814e10841f08644a70708f49c0c76b03ca4c029bfc0a526fb0e0c9a280c8a6f3186c9bc537b84ba466a9bcd3512626190a9bbc3ff261305c42775301861248aa942c15f0d9a0c5a77dcefb051a41d220dc18925fa032211ec23d2612106c61d8b17066a4a1454e835b1816074c99a843f100e28f43cf9332a50b4c2411e8761083630ec58b898f13164c0427984f7186a) (ReplayFast.packedGroup 6 0x46dc06453fb8176086415853f98202042401553f788aa12d29f6d3ed02d60b129fac04d04154f6631b93d8a7e706ec17953eda42e4fb416353f18bf609da9f7c6c70df14e7e9cf8186a7db19b4276483b907621aa93ec35124f94fae175869d05954fa60b0810303214f9e07182c4a7cb049c25b53e3823a12da28dc4d10a352f5605380a517a94f860838192a69f1d449a753dfa5860ac29eec3a5074613aa9edc52506ae4f0a9ecc0bf05614dae12a925526d60c5a9e8c52503664c9a9e7c40702de13ba974d2e902a2053c08491aea5d301c403a91af25d200aa94cc74f0392181404a9298a7074e0c41c53cd822a1a6495153c782d607129dec4cd096d4e9e181922b263f1cb4397931ea73f1ec43fc536b8fea1f7a987c517261d4d9612f919aa66720a43fc5309841a0ab4155873d26114656285872f0e5602fc1ff82b1085e13a4108820f23294c7e10682b1261306ec1785305a4b21f62981c45523b948c62de806507a5465622a83d29887056c18a4c3f86964ef261dc25d186b02fc9824c2d8f2e205a3bdc77b0fb1309603482010b82093a60cc04125ae00aa605c44509252fee3d68188977f074c9a04b6f84ea09c42fe9308962f21544334a9d870606243d88806931f029c064498b8ed24b2212bc1ad072108f612b843f04ae10f411e454182ae262a14bc16102c600aa11ecc3b187e0a5c0ce81c7039a074c54e8c0b04ae10d46128c190eb608f493c925307220c24621872d162e4dac2e7931f2462225c1db83b910da30b42a0811d097612da14bc2971875262e1a093a6852f095c21a8c25187e0a5c05080ad177e262c54e825703ae08f44c78c0b186a2dbc9ec927d17f64f3c19b8f00986b302c11e93c6931f095c0eb80d30eb608f493c92530722310c397936b0562151411f886b162e224c98f498b84ae10d46128c19187e262c605930316de0d0c9a084f309f613dc61a8c4293174f4412b4297987e4d9412b81d7183210d4612939f0eb608f49e68c0b266a0a5c5b793d926650a5e12b81d7047a263c4c58297032e46540ca80d302c2058c020935d80de00aa14bc257086a309411e84f30a521514621829710ca4d74129923b051e2efa9e6c25703ae1d6c11e927924a6310c9b593cd0a894e7e30c875b100e2014436883d1126151c21083dd0c894d9661f9365153a095c21a8c25183208f49818b6f27b6310c9288c0b06864d0427b8c35a73e30d2928c1e324a14f6e27d834921454f463ad823d2492078c3b2838b18864d8c9e6c86b11264c7c9e6536584ae10d4612861918321d6c27984130a8a2194435883511261084322931f07b20f8458b80771d31466642a8836947b173c03592fe8f3b1cb439a870e85071e5c4444257847a0a0c12b851f27850a0e11e825705064f546058c3b147a46644c7898b27a22dbc9ec919526ca310c3b087110e1e1cdc36886d50c9a2fec2cb833727b61e748e753db97f62dbc11e8bbf04e6095482d53d989e614a49a0834518854f5e34d8748883f189420f53d38cd21d229e8d3d127a54f560ec93c0a7a708f49e18256a7a308f4141829704a628f42198c25014e30ec8cc825709e614a462187510a8a219491d81d5051e2efc9ae8c0b27831da41c8428f8c4a0a7a141cc3f051e0a0c12b8b6f2782310c9298c0b0a5208f4780833717f6075493e53c18c0a3c42141c2831886095c11e93c485070a3c61d8a3d23320a0c12b93c1181607649b585251e190a3e11e930316de0a3c9e882891fa54f4611e90a6851f0a341478fc2a79f2dbc11e8337214e0a347e15365868a4d929e6c309162d4f2e2ea93c98eea1efa9e3d3c118864f1629493c3820e065a9e0c23d26ba46549bb8bfb06764d929dcc80710da151a9bbc16527714d7611e84f326820a5c19d825d17f54c0e11e8298a33308f40e781d11816495c61d4283977e30fc11e828324ae302c8cc8b6f0eba095c0ed8a3d047a4c0c28f8383266749f419b8bfaa333095c5df828303b608f48cc8c430ec614840ca927d02c60a5c38785fb04f1466661f823d0506495c8cc8c0aa3f31b7419851998eba095c0ed8a3d047a4c0c28f838324fa0cec5fd4283987e28f4052825718761d6c8fc8c0b05060324999937f0f3248ec92a828523322dba141d1f918161d6c30d919916de4d74321888d113248ec404925505064cd29aec28f050e4cd491e9254a33347e4605875b014a08f49bb92c50a8e13cc8cc935d09761f8c91d879f0ffe032c90e806905ea07540a853af88aa13b439a84b4a3f3494c62181d9047a4dac962886b26ee224c8fc8b6ea6ef219491d935da4aa094c14b53598ede1ef40ff5333814a186c94c532f868e1d4c1c152ed904a0fba4c6c1c926c6188e1a08622931302940644257947a2a7412b8b17131a10ec4c48c3f1832302c2e7806b0ed607949ae93590f321d3c41a8c43265e147461684cf0a9d263661d8a9d04ae28f40e4823d25da4ccc8da886b26c6310c3b0898d0a8a1d7c9df8c0aa6c713ec3a88544a6674ccc58b52ed98762a7412b8b17147a072411e8c3f0eb64ebc62193bf18164d8c1a1833916de2fec9dd86d5177e029430d9375258a13cc0c184f7019230d43cc817126ee13bc41a92ed18494efe3b292c8a75f1d6c0e484fb0a8a219491d87f3275d4ef6964825d0e561cbc19881b526f54dd64358893236a)))) (q (q (ReplayFast.packedGroup 6 0xfea8acc5ed050e4562a87c2dd04414fd62d393f4aa1b16941f085d4aa170b741645509a4b647daa0dc6a32835541e01f81fe906301fc2f5883107f5541601b80311ccd540e3e587beaa031f1440a94ff807e16541d854fd898608f2a7dc14b048a0532714c75f0a8936ee6dd8d6529f6165471454fb9aca36ec2ca803f1b8a0ddc1b981fd044a0c2a54ec1cb153953e606e865b08a553dea5b887aa9eb37140ff54f38bda183aa78c33b16c122ce40488b2a9df1d641c24b7f868e2dfaa76c591007a53b440b83b0a9db035ca75c7a901f153a626a8452a9cf1f2410454e58cfe4b1c07d54d78bda182a714ce291c4700fc7114e299c5233aaa5ac3b123d6182aa52d2fb08a1517e6e281faa81f0dd41bb93e69c53089c6db4e239b8a07f26e9c3e707593716a5287c49b830a340fd4d9f8bda47426c2c07f09aa0ff2687c1f91a03480c3054ceb99d6388c6b28d85044a08dc6804ceb9c46343ca728d650b1207ec3de87c50f8220643ca88831bba343c67594e51aca388c2c48d13081e104c6e28dd3239217aca074d0f9a1e361413d94b11aca09fc6cf4ceb99d636ea67bd4d70f8933ae67594e51aca388c2c48cf7046e517c7144cf799d653946b28e230b12361467b81fb044a3406a368cec99ef359471185891b0a52d43e28815075e0f646e04ceba9ca36146dd8ceb28da08946b28e230b123614a5a8dc107b20ebc9d9889499d753946dd8d8504f652c46b28e230b1252d467b83af29ce33ac1408d00a9cf205c3e394e51aca388c11b88949a1f361413d94b11aca343c1408ddca9cb359401b8d12a9c701fc1fd4e299aca00c471483ae9c47388c6ec54dd87c2482a3ecc7d90f2a5222714ce231b0a52d41f383db1c51536e06c80f89c470ddc6c28379238a090c0de81af048205241bb8d8506f247141218ced1c4635942c983771b0a0de48e28225006207f46b2803129ba36141bb83790b66088c02491c5044a52d43e2878929b636eaa70c24302a1537e37694aca9bb36141bb8379090206bc8e28243048206f40a84e2f8dda47ca711c3771b0a0de48e28241037a06bc12194931b7636141bb8379238a090c6768d85296a53741ed83e51c46120c71754dd9aca16541bb8d8506f2471412194dd0b66088c02482252981537601f803319c9536e03683db1b81498e2f987db24c553663c5920a99ef0f641f38cf6a9630dd41bb837904e652c413854d78f12482aa6ac0e3059949de01f927703f9534e358823ca9a300ec119944aa99f15cc34454cd809e5306a6083aea9970ddc1b9830aa4ef1efc3ba9276a99301f404c54c78eea174aa62c37506f2530e2fe808b04f1530640b878b00d952fe0188894a97b17b443954a18b0a528240ec843103952ee45b806ca97322dc0fd54b78a6602b40d3547f81ae51faa50c655294152d61bb8379296716f40328222a96315aca57c019044552b62c781ff24064722a07c07f281e0272a4fc07f293d0efe2d283bea957016c1e954a9810217cc1fe54a780fe0272a52c8150761528e92d81fea9431abc33f549f8f8a1e5404e467b8f86222c33d549d86ea0ddca4dc0ef0cde0b32304c8830c115266a438098a92f1f9439447eb8caa035c3f582fb292b03e4963867ea92712040a854918cca0b1aa47c33917f952368e8948b85060272a44c07d0139521e3c887c0a90b2a3c546833b153d520e357823ca90300eca3fc0f923aa2252a3ec3e10b4a013c1e2547781b251daa3ac03b28e949de1ec85a524ed51ee359823ca8f3196c06e8450a8ef00ec2c99475a4b607f2a39c1ff0cfe51c644587c28fd70aec3d387eaa8df195433f546d86ee0de4a35c059043551a630d8642a8cf0db43648876a8cb2ffc19d8beea8c71d749bec1cf26f9518601f83a928bf4ecc0fd545d83e607c415653d38cda4f4aa2dc6c90df14d9601592c326c9516601d81f6a8af1a1434392728423466c1588261042215faa2ac1e1023a153c39684b6a8a71a4426086b8883f02b420f5451823a052aa27c72d0e7a1932a26c1df0715512e03688b703f9203e026803300da0eae40783aaa89305c436f84eca88f02bc058802aa88b058c0b0935d80e64d729a2d3450709510e0ab86c90629510635082f2a87f1d4427a8544a87b076c2a7543b8ebe50daa1cc3570721263e0e8898ea86f07442a354358d32045416d51a9856218c439791a8a8671f1c3dd5431a1820f6c85a542f84663f42a16c595075d50ae7e9823521d550a674a9095046e3f028c6d41d231a509435b94279e1e0a347e854259dfe0a347e0518da1d61adc84b5133a26644c4359918ca2671abc35b9132a847231487554218b962d22769c18103063b4a98dc5cd2635507ea0f9421097e324c27a8c9ea8432af427d8c8ca83f130c25e8cb709ea3302a0ecfcd21c20a34785541b824e12e29a7c6c7269d46767ea919d21dd506634886bca82f03b407481c4a82b173c1f754138976115425854118e5e48aaa07c4f907f950361ba81650389502e0b28330a7d3041c0a5535f8a4a4d7c9f4802aa0b73f0c780827f20b5502619b940784aa4a1299ac255066e1b340af9335062e1fd44005405a47a0a7a9b9c1d326694dae3669372a6c314449b04b6fa79e05c45b783308bcb1b349b545e38bc615842f2522983921e7c3d89228a807103420a5401814e07249ffd36327fb) (ReplayFast.packedGroup 6 0x520471e83dd0b0e0ebc40b87a9101a1dc466485350a7214dca5e8c85190e0f1427b94bf800e03d2a5ece3d07ba161c29c85370936364c1d29243259a3622569c4f915a5520601f8d60a8e300041d7544b9b1252846ce446d9c7a0f7407985350a7206c40dc853708da365c686819102fe2af45608abf097e5592236ce3d07ba12ec29c84852402322c236849b1b254b5606b865525aa5282900cd9d0d5e365271ec5390a76370c94e8d869c5f03cc0df81b1029536be8ea8cd69b4308dc2c49481000e53426abc5390a764a746e14cc98b4a167c6644d21827e34fa688d47103f9335e01d80f89993370c29c853b079932de11b94be95cf08fc94949ed846e33ba43cc1bf0e7e207c09d82f0909b120c69f484b8f1620823eac04d28951b9624d8cb68d5b0b7416346a7807e0eba33fcd512a7235022f8c3dd07b2385a2f7cd112ac234822d1c1ed0b0652f22adce3d09aa392229fc6b115d10eb62ad8ae681b7359c06d8ddb0a7e35742d1956107ea00dc2c485ef1a0a0ef43e28815075a17c22f7c5892ac20fd42d180370bde07ec3e28815075e17c62078e1a8bdf08d409d8e068b47555c71683e107ba341409e8e528a7f34fc29f85ed01b655841fa80371bb616242d18dcd08ea11ac2388dbf08ee37446eb8de707c638ba2d1c1e90b1200dc2d195571b85168e1ce85ed0b4a103c2088dbf1bae0f648f983af0dda20343ea8de710e60c34abc865b1b69156e66484f7199d14fe06d95611b410fd6146827f1b5d036e06d8d3f1ace00dc6ed858903d237246f0828d0a7e17ac238848709120fd229fcdc1077a08d4677813b1b7112961d8844b985a027220cc49b19150fd61cd87bd0f8a20541d88e151c3a1b94329887287872064a8942098b4e01341188208877b1624900417b8ede112c43941118c76110a06dcddb0a7206c40dc853b2ae6168c6ab8d4d0322357c2c289ed1a8a00e41d888170f16125c06d8d49253a55a469b8ce3009a0f9c118806c81b7357c6ab8d450b0a00e41d8880d103201fc0d881b9032212ec1e183fd0be217bc2ad855907f20e6c29c853707b210640888c850b0a00e41d8880d077a036c3b74111888a125206dc1110b0a00e41d8881310ba222c66b85390a5614dc6a883a52486350406d817b0d2219fa0bdc4a5109a21243db887902f614fc27f43c3aafe161401c83b11026222c40687710736335c29c852b0a6e135426b8d51074a490c6a081ef0caa51bc35386ad10e617bc1fa887b1096561425184a507b201441e155858a6a14e429d8ca309ee2b22abfc5390a76169c2d28d37253a35224f6cd5f1bb614d44f68d550d5e5534ab283e907ba338cab48d48aacb2b1427b8c98aa9b14d429c8537198a37f665b84bd192527b62c284671aa2194c6fe8d490b4a27b26fec5390a760f342cf89ed801617ac6ae45a3aae6375c20a8dfd2a9a120423a8ddb0b4611d44f684d52a460fa41ee8cdd99fa55a471049ed8a6a14e429b8cc5196e12f4a9145a38a5614dc66e8e551c8213544f695650b4555366eb9573082a37f423a8ddb090255342c286af1c82194c6ed95872afe169cac255878b4a561600595658bd6394aaa6c5350a7214dc72a8e4b09aa5534ab28cb4aa9b14e429b84bf2a99560eac186b10d5e380aac1ce550d6e38226fecddb1c7e560c35886af1bfa04fc71c55839bb6560c2408e38ab07548c1f483dd2b0333ecab48e1eaa4714d429b8c93193213dc0838ac4a76315642ab9522a70f029c0e886e9a762032a005c4d507363614417877d10861ee400584528dcb14e429d85a70b4a363494e8e0c8b471354329858507363614417877d1116210c3dc8679089a114c2d085a30b4a1b943748111270d1dde1cd957b01ba1ddaabfc5390a76365494e8e24aafb08dc905553d8a7214dca9e5573aae634faabdc4d529f155e6332957781c60b2aab9cddb091611dc2419572aaeb0b7440f55738a6e36fc6e68dc91ba2375c1f184d51825541e2ca9506aa2b1994a8a5571850e522461688baa58f014c2d583c295a3194c96391e0959713545658ad107722afa3bbc8430eed55be95686c0aadb21243da556b905622eaab4c5390a7650f2ab3d1ef102555962608c8e9b3f0a1c6cf55638ae6118aa75d4eb102d558629b853b2abf022c2fe840caabb199416540ab806a03641ce877924cd02a605480ab0edd556e18c8360aab314e429b9538aaaf14e429b853b079a0f3c2b580190819555618c835ea8bf00fca2f55538452203aaa8c0f9258f4b1c340428f815a0a3aaa7d539092955362618c84aa970734aa4d3170a89551e29c853709ea13ec5685405815a1894a0255458eba18640e79543a66e0e12aa0c75b258a4c5e98b8644aa7f1d741bf5337a66e2012a9ec0e508c554ee29c853701aa036406b8d271a3219bc2315539874a490aa1ec05b079d14863b1852128790cc636f817106614e963a986c7274954de2f594b58b1a52d2904c761241154d618382f0aa67035c32a80f9248a0af2a98c6b7045e1752a97c053041154b614688a6aa571564229551f8512547a3c9d1d30f2554a68eb91f6aa4f1ea407a552586320b74162552388a2001c1e255218da613a2a8fc17d23ae07faa8ec2750ad6087aa8dd3c903f5546603f8098aa2f051409981c4aa2b0c64165551380fe0feaa88c5a507c2013c1e143fb8bd6)) (q (ReplayFast.packedGroup 6 0x30247fd8c389d833b1c7618ec0abdb06d4af682aaabeb0c6c16555f38a1611542464fe580b2015c1794fe39fc63f9473b55f1848a178aaecc3090bc54bb68f588ba9ff330b46cc4e7d85c20882423c8471ff239ec1eb8e7c9ff30f7c1f28ff89ff7074caec4e7f899e4f8a41cd2ed1071211e73f8ffb07b64012411c84710453f961ed8fe4abd32bd4af48af2a7334e642a355ef8d82209e41388aeabdb0c7c0438630abd70c7c13b55e987722bdaaf3c517278d57960e995d0abc70734ae855e18772129aaefc1d309865762aeec1bb01a5576e95f921f10ad57663af93b910ad575e0f1922aabab148c38455d3a82e118aae8c4c32adf55bc2a355cf841a541204fc6930d81026e04f80030135573606c876ea5d74bac8f255cb80b64a0a956d2ad0a8d57264558890ab8f02cc15555c58b962d8aadbd5b715f907be03f81eeab8706a40da80d2ab83016c1e855bf8fce0af2adec6372b1556ee1848b88ab7310a4ac555b795fe172c57955b581f6002404e55b381ae34aaad8c01904e956be15282728eef058407841ef83de1dda687c58f1a1d54a601b9528aa1300dca8452638736498a9b2d45d26c908469398210a49f0a1c927524d8bea49328f9c58d23e556160e79584ab5b00f41d8551f806e547a9a7c4f5269d51862ca9460a8ff00eca3f55aba84e43aa5b7c6df16dd4de63ae9378a6430cfc990537f839e4dfa90cd46d243152060e894809cb313dc72c4dc1806e3702ad4c03b03f92b2e2c38acaa4130dd4904552d83d254b2ad3c039076152de1b894b6a6ef0d449bb55a5839e26225f4c34917d14d060e893408d4f1654353559f850e567aacdc2432b3554d63b4922a877b00c41de53f584624fd2a82c11b2a69515601f9504a887133ca2a53638682510a997c1cb265d4bd60e69362a4cf078497a4d99872e499a45cc1ed1171229e0f488a690af1d7c42b405180a23662ad1c3692b4305941994dd38b0e374a9d8c5952761567e03e85ed04b156763188270a7cb1a8c9f2559b8b2e4acaaccc5ad0b5e1d22a1cc1d92871565628795948663097419855978a8a20ec210559588aa564e0b384eca7d307549f446718e7a1cdc33892b0ab2315bc2b385daab1f018c1e7558d836606ac0c8558b8b6a0f42ac4c05f038950be11c942eab0f029c20e558586fa48f4461557f81ae1ad2702cceb0456089c702557d99d608a46765573a7a60b2aa95c53b016a07126c8c4bf1b21548e28094f590b62102a74c3391531534619c8a94a70b18640538807100a1e7c41e8893270a032aa5ec35924a15296317857ea90302949fe92c4a37f1d7c8df544b814e186421053c783ca1dac2a753b1807e53d293bc72f0e6e1c22921c1dd231e4d7429b93c6a40307641c751618c32550272cc1591b61393e0e681869c8b0744a1f4db1839a06226c8c7572831362e01d8ad09af738fcab08db09a57195415d4c8b8a6a14dc6478abf09f63252565c3d925bd11b671e81b1037217042368c8b08e634ac6948e4101b603cc24281910b82036c727817f0a7214dc29d840f159638e2695cc8b08e6362c69584851c8934ae645848b191634fc06c84851a7e362c6958d7b006a542472c4d8b9c7a0f746458d8b093613cc29c81b10372364455e848b0321364624d85350a7214dc64284f7190d362e64584731b99362606c94e8991711b42e08d8901b634a46c58d891a7e11dc2368dbf0b82036c69f8e3d0be20e64645813b22c235a46ba8d910936196c06e94a4a3af20fc22851618b0e00fc1d7880d102e20fc3c5957d19fa33c46cbc49b28f136468b08ce69b1717046c48d3f08ee11b471e80db00a2207c16e8c8b8be234a464586b71a35322e29c8c8b0936349a6c4cdbf0b0e11b471e85f1254e035406c8cd91b99360e06c80d71be1336629c853713db198c23149bd8a723042426c6650d111ad601d91d703f911b6236847f1b7d168e685817f1af511b62d1813f1a7e38f401e83d90b0e0ebc40b878b1ace051c4f6846c8b47168c6dc82351acd168e71e83d90b0e168c69f803d075e205c3e381fd1acd168e1ec85870b460ea440b878b027a339c019920a8b470f642c3803f075e205c3c5813d08db482c67740518b4611b4028884d1b29168e0288d9508da34fc6b085891c7a367409f8d8b046a1ac493b84811b1911b66cd846d1b2638f435a8d8d07b252042c383af101a01446ca89bd1b2e11ec6ce86530b4636441cc8cc90bd621cc0f48d608b4738f41cc8cc92ac2360c2d18d9a937b11b46c986b51b1a520471e83d90b0e0ebc4068819107e205c3cb94d11a1a05fc43c8d912ac2360ca44827f1ac121e626a952b1b091ad62368d9300a23654664847f08f236746cb85850ca634342078d911b36131e2f5800a88db01446ca8e3d08ce36342c383d908ce3634a6892a680a317040288d8d08da036c68640519c7a0f7425d8cc90b0e52040288d3f1ac207a42638d9308e211dc6cb92012a45131e1cc849b075e20343b8883f27620f14439804f0ca6196c6748d9d10f23622028d4810b0e38f41ee8cd90732332429a85390a5614ec1d7880d102e204c3b8883f0f52222c42894bd1b2e53449218d930936113c4de8c7b190e0f14054805107ba03d426386b502b207343bf88650a89490e29c8537074a490c237944aa9a314e429b80d901ae364ca9c8d88a97b) (q (ReplayFast.packedGroup 6 0x29b2967d2cf070d311e63882fb188d2c865988b2105f22d2a9d9c1d3039a29aa736d09521120f9c74a4e699cd20f6473652cfa6265ac2827ced91ed605fc7e74fb580a64b3a744c1f3052522de45b81f69d0f16448164e8585fa0bec5b94e8384663a12353d50727661a9a73bc59321dd39ce7da8e871d0639cc1178e769d0f3a1c11a82271d113a1e7438eb49f6b3eac11c822d04663ed27d5d04f1f5608c47f7504f846e08a482756d58b1a161c815515d8b12163c2ca915cada716dc10f4e8784563a1a940d2810b26165485c56cf8caa1a02977d2ef1d4a5b3c73a52efada64bbc7d456d3846e08a482056d19d4a08d473a56cf846e08ac74256cd8ca61a02b65ce7505023a2ab64c2291f995b1e85e90b107b63a82b62d0bd1d420f8486f5549a16a4ec47e85431a8623a9474d83d91d3150c6a1883e107ce42aa594cb3114e20ce4594522d8eb655225a2cb3f167a12fc59c4b43968a13042618b429df70a0477d50618bd64182216c42d24595b0e8d78150ad8300f494a56bf851a4cc2b5ec58f03f94cde01d94ac82a716340a95191a112422c1ed8e94a0b742dc86183db1d4d3b0e761905b21820f5c85a505b87ba0f8c8554ec3a17a42c41ec90de84fb09f482d4ec19d823b0c833cea507ca42d2761c3e91d863a6282fd05d05023f12629c28120bd1fde3fb8aad17020cf4629427da322419c13e8fd296fb1d6c98b4aa98eba4cdc9a847f78fee0d0c19c8b7c8fef29fc19b8aa88fc31fdc3f0828ead773ccc1468ff694831d645208384ad73589c2e59316ad6f172c3224e4f82b213dc727560d9e16437c7e690630b125832b5ac75d07095ace78786b11e255ac63ae8642ad5f4ee490e56ada122437c35890e29e8b0f6c7a2521f83a61d7c2a3921f26e506163d88184ad574c4c1c3471d8e3a0c5ab06c27f2c19128e34884a2ad53097c14a56a78d8e056427c84dca74f1ff43fc47fba5ea1fec2a052ad8d8613349d34d918eae12fc9568d90ad4b280452556898e8a1d0c2fb82792d12020c0e24a4191661afa501c053041528065008a0306822902b51c1ab0a9d2f4e05380a517a5280619d8347140150664599418956713d455956a183a6151ab4fc251049201c4111556f8eae1a4425f956ead3b141c384569b946208f417c8a2cabcb1a4c17c95e4ad331a4c17c95f6ac3b014cb0e55978ea2565ab4bc1d12c0157963ac95e4ad2b28fc1a389fea97352e403656938bd647eab48c50b08c6124ab47d2612af2123a992c7370e5e4c92b46d11322520f64884568b84c60232b44c0872d054e669cc83ee8c7315c42bb863887031d641c05687acde3022637c7570eb231baafbc7592bed5a1660d8c1509ea304ab41c5f704f15a062cb963eacff1664b1f55dd83ae034a636c02105952f2e2da83cc95ab06acaee49f78e6e1cbc342870a93972ae427b8c6c938b07cc14a49c19396271456a84bf1381272e4e589f695ab130c4e249e3898612fc5e549df897a2b524e5c9e3097a272a4e2c9df09822712b3ec4c3097e316ab3dc4bd18d559e66208347153559de3439276aceb1a445f0567397c22f7c1dc8bdcace32a141a38bc0acdf2a6c19c8bf8993b1d1439b87430e5e3272b11c7450e860a941539622a3eb1d143a1965f2c6647d2b36c00f00220302b35c0eb06360b128a9c05f07a1129e34883b922a6129a5a2cb4b097a2d1265fc0870389327694882229913322465f84bd1939322626184bf1911476e25f811523b559a616582f28cc7123c24b86630d11599e3589184abfb07cc0fa89b52bfa2672b32c50b09d1598e08682f2a3b713dc0ac91daacc3142ca24565f8bee09cab2ec019017618c2b2dc369065d596649989310afd595e1dc854710764e72b2ac01d07a1594e0f88246aca315b42b98638ac9f29ec19c8b5e82470bbc1768123043d575634287370e5e5752b26c783144d592e22b84b4ac9306a41c8564783664732b22c525032d590e0f881f505d959062d685dcac7f16b42ed54a58c665292361c4cd0d854e9e9d3857e9cff39fcae09266ac7b1e3404e563b896a12c409283d0a74f0e941d084b092930c0c9d3820d1159251e4a389490afd250e4a089430afd2e8eb1d8ba9097a2e8ab1dc4c309822e82b1cc0a726792bf62e585d115f91c5e0f981f12b8d1b0e22b92688d7f1b0c38b86be981703cc60556378a2213ba9dec11d277958d608e84cd27ed578e3ab95e2ac67020c13a5631815a4cf608a83b90d324cf2b17c0d90d694d9e1a38a808a2b14549b3562d8eae151ab15c02100360302b14c12705e5576e18c82c68f671ecc2a25383835213b299ed38308411e0e27d83472bb51dce3c1877290af1d7c99e8856ac4f1d6c2a3562589a214642a7515383461082760d1531d81588eaf681c4ac4300fc1d8561f8e8a1d0c39e82f3064a0712413c82707e158762d583c6ac37194c8ef5619824e0bc2b0bc03f03f9539ea7387bcac2b05d41b446098c121f02a97c5ab2a5d1fb63f682daabeb03acafa561383960d1c460561190aa2002b07c525264d583601b960d2991026e01b809b2c1b521c0fd560ba3d20ff2af3c4d12bcd582626593c6ac0f0f4405d82aaab7b57ec03295bcac0b01841105603a4c20bcab00c7572ba157fe2888708abfb05c419955fb80ca087a73ec0611cf957e63979300abef0e0445986c09d8f) (ReplayFast.packedGroup 6 0x3cf2bc5c4232b955e262c78d011b8158c62d385d28fdb1894b18419b89861d5c2e882fb0406027cae888a903361fb2bc3c2f7040640cabc2d22b0ed2178ab7ed6fd1d9a0604780428385065222bc1c79301f13ed60f58fb4af0314e429d977caa1b126ca3e4d118b263444b6654e78ca6114a9e4c589046e0ef49e4950c8ef7539c0fd42598ef60962bbfc7690c995df62d883cc8d3705bc34d577b86ae4f02bbcc11d2eef07540a556e9add213fabbac1e307155dce2cb85daaee31cb4934525ba8b200ec06b925aaedf16c4a55576d91661aea34dc16b00551186230869b2c7559962029664aed718acb1f44f1836a13c29a6c17126995da628695208daf1b5c36d857eaecf16bc34d857e908b211445143f98a6614bc1fc576589fa3752bb1c52f0a62194c22654f58a5e14c432984fd29ea113227ec52f0a5a13f2bb0c52f0a62194cbb088ba89fb1bb427e5761a5f611321fbc5330a5e17ac1fb43bf8a6614c41df575f846a56a21fcc07f07f15d760bf975929ea13fabadc17f09fd5d66297853101b2113ababc3f910322162072c0e500550aee32d82baaeab1d941c6528780de4a1a836c5eb07f917ce0f685f290af074c42b506b8eba147a2dec0650b793b2e76582229d1b41ac83683e11d193ce679c8f4107b23d6aba9c5032ea313449e345bd8b7a0f42ba7c69f096d4fc619093f0ae9b18b48e7973fae7e0ab2ba5c56b0ac61782ba4d3d3058d5d1e1eb8e9aa6674ccc2a054738b2651ca9cfc157273e1502ba2cc95077232ba567c3b9159d5d0e33586670e915d0634d87490cd612e2b9fc0b704ed528e06b94a2ae7b4a0c2d8915300ca473ab9dc5b30441197e330865f0e915cde12092b2a833073c3ac941907095cd60e48349012a0622986c6d50665380e0e78345070502b6056930c9c03380c70081c4ae47189410188c2ae231d74b57c1d32d5d4d160e79344ab935724a4b52ff839e029c3ae861925fd4d169a280caa47f1d6ca1b46b98eaa50dc434886b1156224c35c90678e46191228fc61b014a28f228dd0671d42437c1f390b0820b147c0ed97370a36047426794432e6a06dc0b184312caa041491f93e8a0cf419c1f483e31d3148fe1d0805b00ea48fa082c1db0a3e146c267854f0e5a4f1c29a9737023a5034a21843d2e46580c1859267029a0414b885055a0aa56f6ade8235045e3ea2290c1471d85146e28d84d10a4150e61e68bcb278716e43a4527dab32176a28dc51f0a363f960b293268ed75c742f1451babce146c28f83612785146e28d876b2871146e28f851b09a2076c08397388a37147cb9b973b02c2058c0b381b303b649f4b91851b09a2041c396814d13da0ed4b9e829500e209e4185857305963f92b9ec39f138a0a5ab9dc1db0a6a06448f3813d0e66153ab9cd26503215cde28f81b5264d5cd628f9326ae67424c84b86ed2131129e26084a6ae47041cb915731a4620ac431b8bcaae5f50c4488572383b6147c0c8972309a24992b91c51f03b6146c26895e7020e4c9c3978763032e56340da816502ce058c218843d029a0ac48cd823f00b201e41da972306c15cb6a2e802b25860164158572b8b962c52b94c1f105655c9e0e792ceae4b0e8c1cf8414ae470984a0149ed892e27b42475721839e0e0ab5bc1cf0eba4e141c147dd8c360a843ee94978eaa5ada448c53306e21894a4b82a0894f18643aa85cb0c8a224444b8849094d5c7e08d8148894f20f4253571d848e16cc2ed571b8b961b02b2ac5712ca95c665b18bff068a306aaf0c691098257822f4c5e901995c5e0539462ae2b24c4499802aae2715b48a95055a12a41547e056fbadf61912a78cb5f29e22dc2b88c05b00f15c3e85983e71d4549261ab9248ae1b0d649df570b8e6e1cac32657098a461c42b5cc7552d71580e09393e523ba57ecb0156098a3258229dcc75903a6487426193b8ae0f046c1795705851e107c41e87e2ae07175c2ec86cea80b50149b940fd88da376a07bc0d928e9001607e800501ed5c062d885deadff09042f1554b8eb6552ab7ec17f03063de2667ca6b166e0d045924adf9986333c27c8adeadf7572435c4d8b8b26362a99ac1d326695b562ca96d4ac971a6cb254c6f8eaa31bab12c1e12c494e76312939cab5f17dcad74dc18b1e370228ac6d30a291b0e34d86c2ac331a8cb0c55fb8b7a57ea0bdc39d02f55b9e84a908907b2422a5becb7d2c4d56f682082271fa13116b7396fb05f60bf46224b458b6e56f25a1cb431689412e8948feb0456412ab7dcc4d05ee3182648c5cd0ba2325c64884f71585415611590329f63415411a822f1f614156810822720a9468eb5686b30d6e43b28d0d1a12dc2468c13f8f10adf308ac82156f78b5a16642ef56f584761f4440156f380b6562ab78c12f03895bbe3af8b34addb3f3486f822b20795b4e02c96d2add706cc27656e990b6204298cc08909ca05ca83acf0f04563bc277dd0a51f8608ac81a4c519df641d2623cc4705ee0bf462848b98166034a3edc5b7043917ce2f987db1171190e3ad93190c855b9e5968b3f05f22c727d5cfab1d295b965c091bf17295b8e5788aff05f22bbab70d1a10502468ab6fd0eb1d4e08dc7e94fbd81ae542277dcefb1f7a0a1c7735075a0ea3d7413f9022adbb2b5494356db83ba5b6656a814aadaf2cc4538834315f55ac65968af30686))))) (q (q (q (ReplayFast.packedGroup 6 0xe7c2b783a5056e1a249c6822105621cbcaeb92150717051c09d849283c7078c9c8830900ee564412841e38b8a4d0c05982b10a22078c00f856f04420c1415b8319071518c647c89f1120117160f1872f2bae0e442e29623025e48522e2c72f2bae02cc1bc801f0ade0aacafc82af2a1e0ada288c1e3004a15d41b382772f7a0e42278c41b021a2584bb49251069e00942ba94bd04ee4d0c3a180b30c621d94aeb81e306f200a42b78173038a4c0473e44b98a46105220dc10d12c25c949ed84b91292075c059801f004a15d42b791a909e24d0c13b834d0836543c1c544f183ae1cf439787430e6e575c96582e103160aa225cc0b30af200a401285750ade0b2425c91a9083609dc9a1872f2bae2b9c90a44b981664924aee92790e5e2b9c158410dae4a043429288ea88370d348c943958726110a086c9612e4a106c46b97dd021a029c4b8410d89e230fc46b84f3021a15e401482cb12b20ade0ef830502365b54177410dafba0adc61f810d02ae257215bc3a1074a14b4298853313ae274426797e2821b0b3c61f81c9003e15bc4658871056e043408a8395097208842e243958a224bd44bf42b786de1dfc0d387ab0ff225744c988bd06de5f7414d83950d920d04bd2854126c60adc4b8823d0e9a1a4ca2d925d0e52188492748cb86de07243db810d022a232a47ec73d0559232e4b983a1074a1a5e26684b28b8b007c2b3856f002e246c03c85e125dd144608a810d12e60e841d284cf096512e61d083a513ca12e498044f191ae0724bee85790ace15d42b783a1074a13c449b894d0a66029c288894912520dbc9c0894325ea21942e2877f021a0454980893b09731cb425c45c587460e940ac8157127e4d34496451191ae5f742788937014e25340e485790ace15d42b789050a222414bee8937014e072497a886b236a032c03589328a23250c21d89450c321d3c51e893289e3235cbee84f1087614444bf8095002e007c03c85c51cc61a5ca0089ce8d2f025403594011235171648a97df137514469c884f191ae02544c38f110c0a264a20dc9612e4a5fb446b851d02ea13c43b297dd26021d9496486e309e60cd41a7841b0a2217144a289eb13b202544c785c9a5fa39622e2c52d03920e543ad8697258a232c49b893f125a241443280a70c3245840ac86cd06da21dc32185c90b8a466458b86572d25106e0e485790ace15d42b7894313ae26a404a80a702ae106a2bec765257113c6012857509e254d4bd181ad069e09dc98a44f18eca15e4014857509e2252416488fd13f513c63b280250aea0e8c1d2857d07220d3c37f82772c9213c498a457d8c5a0de40d681b12fca473c3a482e30af95fb6b868960afd70d3c9df57e9a3425c524fdd2d304825d324f8c9fb09ee27c2bf3d25708855f9601285750e6e1b5413b919aac9300a400f80250aea15bcba6827702e6088498a81ad038606ec91582e3055127a631192f491fb1d941a79649251523e647c84f909f627a247cc8fd09ea23e28ccd35b233222d2bf1c11d09655f8612987faafbf01ac73156b989865ae2a2dc34128b55da61d183a52ed14f7628993dcafbb18dc1d083a3017e10ba9eec16727b95f6e9d6828e8e2702fc3895193a3264b2abecc3472909523ea479484afaf077c3b4830524554da60ea9368afab10cc2de57d38a4a0642be8c0130022062c0b9558ba7b2562c15857cfa9861052be6c35125a15f2e17897c98b721a8ca55483990724e72be3c1472dd95f1618292ae83371a4c0cd568b82da5a2a3d9c1cd09ee1eca9ccc4c30ba24e62be1c4cd24d15f06044840caf7f17ec1908278ade718acb7952bf8c464afab6ac72d2455533e2b194cea2bb4fc41c487489fff4574b6a8fff0b063ff293cc35724f1531e3df8557298d5ef63979342af77116424957b980720ebab48c523092d54462b995109fe75a4424b4f739fde1abc7f94eeb9dd605fc7b957b7a4c247b2bdac0b3056120ee05384bd265a20ec91f57b3839a13dc2a2562785f62f6aa0ad62710d22094a0a562d83a258b2bd8c76125a558a608d9604a5bb4b7400248c5918a3f4c1448f10aa631a8cb1447d98fb2456236ec2650dba0ccaa88c2612441146628c87630a9d51f62d395308f9f01343e74449809e0e743b8876f089251f23e7c22d00d90826a8887cf04115ebe21185bc9097212c90557ad8ada15942ed57ab8442471402e919aaf531dc4a8845e9839e0d0c04a85e8ae371a44260971aaf4f0c24a26535186724d42bd2c1570682062258bc1cd09ee492c58b84dcaef700f4a75535583be4d529ebc53927ad59862b685650bc1525622a9660a0ef0764bbd430f8ca60364a4a419d82d6117427540e5a0b241dc1879086819b010407240c7818e067406650678eaa200c40288ab1126419c36046f58cee180c37a44df8a8a2c5c26f51db8eae476abd1c76907195e861ac9754af3f16f49f2579d8ed2575a31ac0b32b8e466c0e286352c0932fe1388083197d487617e921caf37089c1148e949d073a0c81953178c361d6c98b923ea45f072491742bb81ba0aeabccc73d2da60bc2a43c5710ad2176a743c5871d0d025e01b81ff290e025abcbc56b0ac61772bcac5710ad21772bc9c56b0ac6176ab94c1f32e515e469f295fb2c315e3e1bc87670c5a1d22bc6c297031d41be958864c9e7b417c8378fff04fe) (ReplayFast.packedGroup 6 0x181e2c68606a333253c4ad85e584aa24820afc15f0bc9465e0e78799236a48ec40288c30e320e128c9c2f9047945a69b9923d054144de3ac89f4a1e714b44a7837103ea07c43af9373100e1ffc0d390f310ed22d627b88b49d1344dc27d8e88a26f23dc27a88fa9d1313e44f3497f92fe3a2216cc7ff2476201c1b880a5039e230c16c81a69d133a24490511382ce143c99350f38d16598a838c1d527c141a641e841ea0a307d40f897c4930f08a474b494f929e07c40f995c7130d412e7d8904a9fd7173432242578e5e095a7dac1f125dd264e24e88de930f253c4c98987088607c40f9926e9f334c341af4e038ea6380a79cc0a726893ae6828913104563fc2741c1f503e656823b9c1cf0eba1dca58bc5cb1551291e053896894070bf42e688cc93af073c4eb49c186765c824c9c0bf0c6e5ca22bbc5771271261e4a7945d03e607c415581ad130d15de2bd85690aee15c449a8927267a59624c3c72f261d25fe0f9827c92ef07d40f98353256925ce27c818692e315ec2b486888dbf05c436f49698eb24d124b0c35d032d128e251943a92bb1d5c04f49598b66090c9494953895248c24a3cc9b158213e464749458c5a5e620c9c355032517562d38589045617523bcc03d0ef1250e7c490eb20863f4c841893f845651fa3bcc779075d24ce0218078924b16ac7da49199232239403589cc923b5bf495e490d86823032482c1cd0396072452346df83ea07cc36f833291d7005c0dd80b9017a0544066814c919b1d74aa148c191823ae41f0913691830f6c1ec8ebe8ee74e14b5a46bd8b220eba32bc3e1220d18c679583d91e45188641f8d888af31d7cb5745759d5e0f6475a456f87b60f9c88b4567812a095477c4543af363a0a278c3e720e1128e8db8862874b00cca6043a38cee19d497543a18daa0d4c952439fa60a03e21c5c77300d90dae0ea818e84170be49dc41e3907e51e2086c5d105f65a5a00bc017073e0e8c25c40298ec65892012c7652bad005e4c98943002e09ec10585790ace1a24014823d0e9a24fc268897312fe25a41c589532fba04344b881d30a8e21a4424939712b2009417a82fd09e22432012d7dd12e20ee408681d312861d342a38865106a21a442495e1034610749cb8959004a14c40f1836b10ee18842518871101222ac466827b074223046c895d10cae0cec33b85d112ba498c486825d060e41a21c5c27b127e25cc2988943041625a4268897f03c600943a6836b0d7a23ac27d81cd13e2150c4b8886510ee186c219898683c70e8c1d286c90d8e25749a68976804b0e841d286910d2624ca00fd0591f8209fc77f4017802e00942ba801f021a09d44b083350af200a4492833f06922574475816528160cac39582c9060a480200fc3451249005e2bc85670d120e7c1d28b170716078c4b08905004a15d40f1810d04ea007c2b7801704465a7c82a8630802f078c4b081df021a005c96096d5244d005e2bc85670d12280c0148b1703c625840128575021a09d400b801f0ade01dc9c889c108864d5412491a1232e08044a3891d128a02843ee97149cfb07449784b1783c62584482839f074250c44b446bd820e0e7c1d286bc920b159c2b785e12722176a318d1a11209078e2bc85670d12280c0f193dd0c612a76246813f092918c64a1897f11d613ec95041e38af2159c344839f074a2a7427981e30c612a764a192a112fd280e1cf83a509a2145c24649fb8c365ae24f8c6252cad24fe266893e93d70d0495d49e582ba4be235ec5250929195e32b86750d79276631294f69383250c628820a928712ec49f89c1074a12ec4a1839f091a15e42b381e10a321a224ebc619259d250e28b8943138127467e094612111273e0d9814c937709d48d049a985320a541a58278929b1d743224943897624fa0c3c1cb02b2061a1b5c36b06e204344a9493f87420e94bf1493b812a2a7249bc1b90e9124ce4ac941b12e5244e7e6822720791fa62ca96168f970b4415d87e90f961a5a1d5c82b2a25082e4b4820b122624cc79383ab073e0e841228f38926724cc1cf83a11e7124ce2b3856f0bc1244e105891312d20eac00f85670ade005c1d0893b1fd624cc1228936927725a4489893f07b2082c1d583a3128645cc88d82451275250e489859500720eac00f801700fe250c1128079018602643cb88172b4d250e489859500721dfc3e288152b4d24fe489803904160eac2bc8029003e005c1d083a322c64014889807f127e026406180790276089418382451f320b248b4947f21e524fe48983a1200a1654105911307561e5c40b95ad02763e62105c969073e0e847618913075615e401483a11f9a42f42ca803f1276089412181fb207a1ef402985ab0f92082c16782d1059241f249dc3ab003e159c2b78017126f01e421f85de926740141ec9020925b07a401b807f26b124a60f4858f0bd650cc0ff491b8b2a517a48ac2c9059e082a489c39f21612406bec948e91f3478c27448d78a4a1232465c0310b1e34040fd48bd89261c1c24747ab891210521d5c39f07425b1c75087ab044a42c401990bd0756482a3d5c56712263f34b648237207a4acc86f477f8b2a07ea34bc5ab1405171639a870a8a23047434b44f1841a4c24957825d0595106e0e893fd0a89078e0838494821b043420d84f112c215e401481e3187e0b2c059801f0ace)) (q (ReplayFast.packedGroup 6 0x20600689830102253c0f988f30ace24d2040c97f061a0d7c4a791a901021f8c05693911206080c8288926810307443cf928d126201ac9c88902801b260c328897f129e05741ab834d06b60034472894b135a276c4fc825503a20a3c3f1879f251a4e4448c400d82ba1944011894f0536007406088d312f625fc1a6835703b20dcc0ba81f503e200344d0815b134654c44ca81e701021a4c4d541e78d8e26940b3887c82b725fc1a6835702ea00344d08751129e07444f8899e8103253c312875103a214b41b888770e5221ec43287990fca20f4722898f01024a32006c96d129e00343f185e5051d00364a786250d921d440e8852d014a0dc4436879f107a3914a1b898f251a107c9ce802d009e0f7c006815b093a1ca43f2808082b7483c1e285a9112100361cd807f12fe0cd44a781e71042206c3cb800d105a02740ad94a90fc24caa0aec65112fe0cd44a7815d11ba238c46d85330c4a1d7c90f9373177e201c3ff84f3107a107c9ce83f305b2239427a88e102ce1b7c27588d908aa264ca3342d992fe253c1aa835d0a2a2364468933511c105764bf894f0dee265c0ae89f913aa0d541ae89a712820954b82828f07e61f7c28a87f52812279a0aec97f03e605744ed835d234224d20aec94f12fe0cd43af937f26e6201c3cf8863005a1ffc91d883d177e487c0ba8625083e4e7414780ad00fe057426b808082bb0f7c027839b12fe0cd49b988090ebe0744296894f014a0dc40f38729093a483c410881b001a20b4a54815d21e60b644cc499792fe0cd44a789b113720d541ae899d125e0954b82828f07e61f7c28a87f5280e26d237bc94f03ea07c437b899b03a21d444e189b1132e54c44d989f1135d270e3a8817512fe0cd44a79373177e4dfc40387ff09ea1e7c41e923b10c6274c040c02d129e07cc20f828f010252a44198797234202724cdc97f066a253c0fa81f1136e27544cd87532a625c844ee8807107a4e741dc89c28def25fc19a894f06e21bdc4db89d50ea614cc312937f2e42201c3ff8801107a48ec450841f051e27d44d383511d061b7c4a086c513ce0a1c43b93ef09b20b624fad4670d2627d237bc94f12fe0cd43a886f7243e4dcc5df937f100e1ffc27a879f107a48ec431802d274a274e88989d2a74b107c9ce828f2e460f7ca5494d910651bde0e8897f066a253c4d886f7133a0d4436f892f136a50fc9a7886510d648ec8da828f050e263a37bc30d0dc625fc4e283608ca3528c4c141ed929e189429988e9039226444bf833506e20da41b1895f04f60c3436f8753265e25d440387ff10021b1c27c93a5105220f491d887711421bdc2c59349273a0a3c2d4865103d9528e3b387d2a91f0414471545f820a26da990d321134d515e8d7814aa8a71174081848ea88f018cac45445812a4df260ccc19032150ee0eb852528670a5c0c8541b811617f413a53fd82ca064a9fcc1d52536063a9f0c201252216cc07e53df817a00aa9eec343177d0e0617c8380a0e3143c0b39070a78711549fb850d2c8d4e8e0ac92f92c22584a26fc159039a137a979c1d125e50006000800701f1114e06c8452a72f15c42b485e0956315c42d985b100ce00aa191c32306c52abe5d98bff18022f6c3f68c02950f2a1c5508aaf0fda2ac29c7c4cd24654e362bf88c90bb54e1628184cb0a9e06ac9fb47a18f42525a9b2c02f00d94d7e2da93c288bf117c33280f0802f005c9ef535d802e5442066c01701991b5e00b86d6a6b3005cbb3506f802e41ba34dc0170d354d3600b978ca67b005cb964297802e0a5a987c0172e054c3600b93a2a613005cb615305802e5292921c017248519c600b8670a5fb005ca2b52f1802e4d72975c01728894ba600b9364a5ab005ca234211802e0842965c017271d4b0e00b93f8a57b005c9af5273802e49ca60cc01718314ac600b92e8a443005c95851b3802e4882367c0170d9d46c600b91b0a35f005c8d75041802e46ca015c017005515fe00b857e8cd7172ca2944e18cd6138423150318dda18324a1c94303e24bbc82a903102764b0a818c1f125de415409d8f74928707c497790552f8e250c4a781f52062080c820803b0456420490890eca08307d47e88fbf25aa3f52818c94f03ea07c40f98fa9208240c481790450076195406b94a10d5e4af444e82552b7d250e0f892ef20aa08944bf894f03e625c40a380292dda250c7dc8fa904064b2c185834f06b2265412a8926a59707d40f89531137d250e0f8905525de04ec0fa89430b1e4b2c978903125d63dd2978c1f120aa4bbc09d81f504564b0c84092eb8076528a965c1f103e64194140822b205d4b0e7b5822b1f0d4b064bf897706ba23b295ec65528e527268e68362937f27844e489c3097e26fa4f0d2bd098612f44f052bd93ea13044ee4333929e0a6c0fa81f10ae207cc175812303661cd419952bb8ba2578a6becceb1afa08bc6b54937836e24da4e0c7531381253630d894c821b1a4c086490186f6240295cc7552e3511862b68460a56b1b4caff506b839e41aa8dbd623236d4a8625e87ec8eff00fc3bf52878ebe5a82931d57d1ac9494636996369d0f165474352498b125d7a91ec119250d48060e796b4a3eb14d4bc751e3802e0a6c4a792c2a3470bd48d151b78bee47d24f8c4bd13e107b60f692628a87150c7d48fc1045a39d28d4c1f32341) (q (ReplayFast.packedGroup 6 0x6e429b88e71936325427b960f158d239e29a853b097a23961dc8cb291c7237c29a8539193e330425e8cd091bf14e446f88e1898612fc64648df8a6a14e465e84c11935236e46d8d811ac235fc2c581eb0dda237c2f788e11ae655846b195571ade0e642d591fb050e342a470cd810bde07ac6bf88e311c117be32986550bde35d2471c5390a76167c2d583cd1add23861cd88df1b02162c439889d23bd237e2f585ed1ae655846b148dd8b1e164c72e48db9bce236c22280d90ca622fc66b84538f4620fc1fa845291b7378437688db23be156432a93571a4e556468c48db9146229492c87c723ee54ec66b48d98a7214dc6f795391c69234e451925901ae335a468c0d728e9233e29c85371bea54e4724428b851607e43e187c11116220c3408559238117beaac8d6880a301446ed85a90a7214dc6b38d170456036c0bf86b501ae03642f78db49137282c50384f5141122462e585cf14e9206e2c395ac8feb19548ef47e983d619541cc85ab0b161bb4b4947e18f5222223efd77b23c91e6e0df81b102a11e3ea8087e88b47168c69946f7aa7237fa372ce551aee37cc2c9803b01ae1954a7246df9be2126c6f645efaa7237321fac5ef0dbe55841fa8d7f050e358a36fc55b051a1b7a2f7cd2d1a16349c14084d50bdd197632e889a8dbf35cc26a8d748d9b38e426a8e408d531bb45684651abde0faa31cc01900f1189624b953d0919179629c853709aa1b922e4c15d187916a62c285891b0115de7028d7c8acf49cc00b45218a425b9a2a2c08702825bc228ed5fb27c9145605c80bd258512ae06c845084ab16443769567117507b62cb884c82bb2a6427c8c30801b234c0ae800d12fe07cc4e28921132207b44af834f06b6466447480951df107b60f68759047907b6490894f014a25fc19a97210ffe1fcc0f6944511d107b6490894f12fe0d544ad940926c225d2011c80511261d3c30d869528d2008c322415d801a10cc21888d30dc612ac0e881cf039207b40ae8254895712ac4c14507812a4ffa255c97b129e186c4b296b90479107e43582d9a36a46b212ac1d128bd07b60e881c911f5079e0ea9327020e273a0aec15d13e5057e0e880c882b71d6c3224111814a4bca00ac4f92745003600a800d0a7a0442040c4550965008e30186050c360744052875b0a5a0dc440387ff10da1e7c91d923f0a8a032c064925505421b9c01683e9046201f42d388770d521e3a00ac94f001a186c4bf833502b600540408023136e27e4b938605138a2502040c01501020034011815d92fe253c4fc88fb06ae0d3499089408047020408288e8802b253c0ad80a5001a020414d863b0c7225fc19a801506e60d6c1ac834f0eca23ec47988e711da14d40af825511ee5c1492a86d30a0e0fcc3f18749278e13a441e84ab11ea4cb44784015929e056c00680810c3625fc19a81f3002a23cc4d8835d2e4e5b8449a401582b60034040897f066a005447796b711e10056371800d12fe0cd4013801d004607cc00a835d132e5adcbf4415b8102523c467408191a6056c0068081138a05740f6894f014a186c00e857103ce0f4416c89410a3a4f1c25d9051288615da16cc1c9129e029404a922f1312269c4d08799106a4cb4b0489a283db253c497922f1339079e0e4894f014a079c0648799247649544a781ed04aa267a0f6c027003a008c00a971483cf009c00e8023002a0254b8a415d929e02944bf8335004e007401180150eba51140f3893482b700340ad815d270225ea0aec63b02ba579c48b415daf2a250a0adc08102ea0d8c4bf4081801a25fc19a808102b605741a589771372276cb5b89cc82bb0034040815b12fe0cd4013801d004600540ae893512960d3c49781e7ad6e5c520aec00d0102056c4a780a512fe0cd404a946302ba27e4af389b882bb25fc1a7895e82b725fc19a894f03e623941a9834f11a2236cb7093788103234c3718175129e003430d80a5253224844bf834b03da25b2006c6511306003404088d302b625ec4bf815d03ce0b641a5895a85b326c44ce897703d9079e4bf8335129e2efc9b984f309f613dc403883d03ce26844d689a5083e1d8436992b507e6105423984e883cf1b7c4bb89ee82bb25fc19a88ed25821b7c1a588ff11de3a245df415b929e234c0528081001a19444bf833502ba0b640e8815b11e623bc90f9373100e1e7c41e80cb273a0f7c478415b83a225fc19a894f02b6079c04a8989236a21ac40292f526e626e44ce86d52bf9056e4bf833509ee056c5df892e85b3253c052897f066a250447d89b7226e51120aec8d301020034328897f129e05744a089a711f6025436f834f039226244f389f90f360564744828f8f5a5cd20aec00d11a602044c1897f066a07cc0e8815d11ce23b436f834f11ee23fcb70934e82bb07443b4894f02ba079c04a89890f321e6c8da88350f5a21ac97a828f134226b44d2841f0da60fcc16c84f309d24ad4239841485b31b4c4bf83351b620554b1b428f92fe1b7c1a789ee83cf24ac36f893c82bb24840adc1d112fe0cd44a780950b922622040c9c501020034328897f066a253c46788dd11c623440e6815704aa5c1414783f30fc61f7c436883d296e1fd49ce932b0e2a1b1436685450a8e2384279849f09d2115446f4081801a19444a7808113aa250447d82550392025414793ad1311) (ReplayFast.packedGroup 6 0x165cb9b446d87665cda0a9c05100b208fc054820109e6170423685f107ba12444999559087e359c6ed85a91a7e02a429a85371be634a40a980d702fe324435a43f587ba0f8467f43c58a7214ec5678ad6832756cc8e3825482ef558c20640a9828e014410080a91bb638f404d81770902119c0c983e109e61ce439881b10372064415ac70911bd064e6648d0719fa16143298cdf081e34142638cfa82ef014410080a91bb638f40bb81930152014404d8d2109e603cc24a95591b6a376c2c38de70752204c44588170f521954437868102ea1b8c46f41938152376c02882011c7a05dc67a804f1ada376c11b8031297622520bbc3e107b233d2054c051013613cc29c85370a76090409f92b32cc25d2c2cc849508c60084a01409b84021d1c39c873127c203f4120933880a3359c028809b1bb65e0415a80a902ee064c241847f08d235146c68e0d19ea385401d80d90452482c3c391d319ad064e0bb8193015201440df81b11c2e122c0a5417782ee064e05482b50136376cbc0805109760f1424e84731b86373429c85370936321426a8192878b12ec0df85350a7206c429b814b27d211dc2458e151c1a126c6428c8709ee2af2054c2b500a2026c6ed8597037e06c41d38595075200fc40688170ee21e2c1fa80a9097612740a5847711da013c9059553044a364c2f0849b0b3e0f1224ec4f30a7214dc122813b0bc627b40bcc013003610fc03c40a9815205de0a38dd081530fd415a805101360bd46e88673090611a46c385950752205c3d4880d0ee200fc1cb81e90a6a14ac29b920f258e554c66a8ce319fa127406c84a102ea05dc0bc80a90f6a22ac35f88fa87eb0ad404d8ddb2f02363c1fa8e25028e127a1fac5950752205c3d483a709760fd409d849faaa633e21fac4f30a7214dc4f68d4901aa335a15ac09b1bb65e0415a83f51b7e0f5c6e143f5856a36fc04d8ddb1ba2051cbc083f51b1e0f6c67443f59ba2051c1fa878e893b338c8f08cfc87eb08a467742b580a211fc6e8809b1bb65e0402884730a6a14e429b819307ea388426a954d09820ad21facdcd0a6a14e429b849b09aa179415ac4c31969064e2078dc881370144236822b11fe23c423f847301360ad41ee83e919ba064c2079580832738bcab48e2d0326347a15ace41081e394c6948e39032717ac6e091e91b09026e02888ff11e211fc07981bf0362064c479809a832714dc609409b80a223fc47886df0cca0ecc0fa87430b821cfc2df857f0bce0ad4239847f007603cc2c4846d045633242798535036206e4295853b11d2064c4108cdb1c42014c24e849f081e236426b84d9119e349c1fa819102fe026cbc4877b15822aec0e8863d13b120861ce805111fe23c436f8665076607d43a185c10e7e16fc2bf85e708e600ec079858908da08ac66481e90326111c43987bd07ea07ea0c9c4f30a6a14e40d881b9190e2ce427a84f7060e238c55e8193058d1b7e239847f007603cc23685350a7214dc6c1893f1be6245436f8ded190a321c90784f72a4e208248ac1bf036223ceab4814a91e323fc079805108da13cc48a88f1091e5564479891984564ed2478c91500a211b4115814711e236fa48ac8ff0b120144236822b123211a40a3893f122a03dc70a49158b1211b41158cc90a7214ec1ec962107ce203467c8cf10f920f3c33280490036245248cc5891c46245e2f885390a76385c70683e9287a33d247fc0510b8234fc241846d045614d429c8dd1168604ec12548fbaaca324a47bc4f514dd23d601e92dc91e735b449f8dea91e3203c67748ed99fe33a467e88e78936483a46fc5350a6e251c64584f709ea2b1a46dc03728e5227e29a853b08851b965b48b6b09ea2dc2366d66108c5054e27984912ab23554694817f0dc9014602885390a76054c366977d1c611b360a98d6711b61cc439c84f30e1201442c986cd11ce5e046a48e2d08ea12043768e211c4a194c46f8679113a227c40c883f110623b470f84d511df41b400494e691db55846d38d9f1a3d239e29c853b2efa3832366c15300a214e429d86cd0dda5df471646cd9ace164cb10881311160e9c0a9805109e6095454e85390a765564bbe8dec84ab164cb6741539ace236c279855b0d9a054c2c98255027e351424a96212ab2239c32a8d4084ab0e6427986250c9e23b42d58d9b1b1a00fc12a48ed8b2607a447396211c361a0444e88730bd617b470895611b49239e2c9956682a7236c6b3855b073207a42798d9d1abe397470e85ab02a65884406813f0c4a193c47346cd91b623b43668d5e91db236c3768d5d0d9b04fc46d8d670ab60e640f484f30c4a193c36681530dda367470e85ab2c422034473c8730bd617b46bd46cd91b6359c2ad8d9b1cba386c2c98e23045204ec682455b8e621ce427987090d9a357423a84811c92394c24d88e711da103c2ad46cd873207a4398873909e61c2429c85370a76163c366848108ce357c69b8d510dda16ac32988ef2e8a32e2477cd5109aa3534ab088ef1a711b36398873909e61c243668d5f1caa11d44738e4b093623b426a840f1c7d23b629a85390a6e32d408395468d9b0e6429b853b0dda239c6ca8d550b5611d4720865311da5d1436695611b5623be1fa85ed23f523b629c8537197223a620786cc91cf14d429c81b90a6e239c65c8cbd09ee583c56b48e78a6a)))) (q (q (ReplayFast.packedGroup 6 0x1f1c8fb8d6e8b53016412193468ab70d1c42b44d989ae0f5c4de44d789b236fa04bc17d0512025a229d1f7006e52621e2c56d0bb9070e60a84bf182106e625f89e30406312a048c09105ea0f120a9c5ef2d8102466b381b902a633bc2ad8d17027e114c0e1813f072e00c40f480511bae5e046e1804f08ca50b4353880d102e0a343d48d3f09ae392404895cc88a70e9c0288dd707ce0f6c6ed847b08ca5e042298e210b5235222adc1b902a6348467781b90b7e156c68e45bf8b7e156c70d45bf80a2375c23c91f70f8a496401880511bae1194a6d8e1489af478472441c38386376a0dcc1b91ba1070e11b93b4837306e42df80511bae06fc0d884d7038633d226bc3a707ae135a0f1c1e30f4518f60ac87b28bbb15942ee46258a7214dc33f41b9837216fe29a85391822305425f823c8387121c0a541b980a2375c1ef841309ad054e0df81b102a601446eb81c3037e06c40dc8d430b7e11f470045f1806208a43ea45e58b224b321e2c0511bae06fc0d883c5252d16fe0df81b1097605422d4c0d90fbd168e60183b91801156e02884791bad135e26b8ddb2f0233e41f28e0c89b301442098dd689af0f8c48b44c7851a5182250c031009a08a4036449d859e0b1a236c02104ed02a61ef80a888a7341c70e83db1c610f1623e8150859b014423d8dd6856b014423e8dd68137301460384f51819014602882b51ace026c6ed82cd01fa08ac1e2947f1bd2162429b85392a7203dc6ff43c5856a014404d80db1a350ad604d82cd01fa376c6b3822b078a34fc2458483056a114635b823c878b014439f81bf01360b3407e820105e2376c6b3822b0b1256a4a3a87c501aa496466c8d830cca135a166c09b1bb6359c2638235059a162471194d31c390b366b38051078a34fc2288e091a360b348e987c32a5a381a228c09b078a34fc6ed8d670b1208d4924947f28ea1f143e180d924b2222c002817f1a5e1ac434186ed119d0f1604d80511bb61204ac1823c859b014429c853702fe00d407a828101b21bdc6f4428b88fe0532140c0d701f1054e0798148813701440df81b10136054c24081490136054c23382811aea0f14140c09b02a60ecc24e8467090211fcbc08051050237ec7188d491c42363c01d8453044e3442140c15307661274250828108a6114423642818076014439f81bf05e2026c0a9846708fe37fc7258d931c92164c11386ed03fa0a2c3e287c30f82382c92c888b11061a0412a82810c9e37c46d48cd70632035416644a18136054c1d9849d08fe156a24ec2432565114624e809b02a611fc398873909e61c242288d7b0bda4d5c697445181b214d429d86531b16477c0ba889d11be20fca73845109ee239224ec09b02a611fc398873909e61c2424097810a7214dc29d84d5195e325465c83b91c6235243298d89108a477a1e2c09b02a611fc398873909e61c24229809b02a61204bc084f3036206e46b781910b460f1446f446d88a6026c0a9848108fe39746ae8d7f1b1605fc696445388da1bb42298d7e88db114c04d815308fe3602229c09b02a611fc46e809b02a6120423f83b300a2114c7048d5f01b251d4112822725663672229c15307660144376846d01b2114ca3a8d1b044a089c9598d0c88db026c0a984811ab9114e01b86530136054c23380d9117e114c07c43f5903220fc43c415d82ba13ec27a8a9682a736fc04d83f50906054c26c849d08da12841ed8ce68a5700cca6644d98b2a388c263823319de127604d813d07eb054c27983f5092a36fc24e84d9007a55642958df70b520ec42ca8d808b53035ca75452baab214e429b859129da1f7c06a84630ada15942f082251c4635a226cc1bf00a21cfcaac82ef12b2350c6af8d411a6e164416884d92c4234ca26cc5390a6e20343e487e70d2e34ac11280d50d9912760df8051036205221fac3f5093a351401d8d6c893b00f401f8d3287eb0fd46b683f51a8a026c2348e1501b201446fc929719ae566c8e98d8d0f86089cb5e8e1a87eb0fd42ca96211c46205c3d482250136165c2348051037e1cfc959966105e2127426bccd701aa0b246c143f5813611a46ba8d3301b203e48e9881307e90a0614094f2893b350c1138d3687eb0ec445d85951afd054ebc08d6f2f0238342ca8e2300a2026cbc08dfb09e606fc29c873f0a6e089c1198d8f19f2566c4ac82ef027a553a054c49b11ce2074a3c409b80a206fc0a997810362053407984c7013638946bb8913093a39542c98e230ab6385a04dd7811b8602a421f800d0e62131c02881b1037e0534915873f02a60bc404d84f30e72135c384868509160fd462285d7256215fc204841489af01440d881bf029a041c29a85390a6e507c0ae88e287eb11dc245881f07e9131e0288db8893f0a6414a826506c502a605485e300ee227a24ec48b05690fd629c83d71b1a37ac70a82d109362f8215ac78f1c2d054e02881bf0362538404d92b2815301443cd409b8b2e1272028c09b1aae014204dc0a900a213cc39c81bf0e62054c09d809b093e376c1fa93e90569128608388de893b13cc2b2849c893f0144120809b015213cc9599661093b16643124153815206fc0d88153029511b627987390e621c220a9c0a900a2080427987390e6214d429b846d01fa054c384968482a706c42798051015211b46ed81b90322054a236c46d092e) (q (ReplayFast.packedGroup 6 0x3c2c86e892d2191276606b907a93ab1bb499b49d3852a0c7c14c417b82f6091402b417b82f6089402b49cda24605fc792417b881e104c0bd8991139a3f024e7c07f0bd652324e6d08d0076424c84b86ed284a52b24e1c5932b5105ee4dc840f02f526f6aaf929f2892488ca6185db036a473a4ddcaf515ee4a8457549b98b66090c46c417b9322572c209909908e642347e08eff02f626dea12909682f701fc01d817b224a44b406c817f07ea58f20bdc07f007607a42c785eb1b821ef43e288190f2a41b404e817f222a413489180530b5605ea4cdc27b2342266c93d49b5a40640c24d9c819107e41b4004844e9323015c03b8990936310240154453851a114a4d5cfc71f5216ac4b24991932210ec4d54991ab96015c1128245081e104c12184430c7626c4240848b132126c67b58ecd1f1226b47bf4991936226447d48f6b08ea25942d58fc6932326bca3d899093633ddc23a855e935f434478990ef135b0a342f597888abf422c819909703d616ac84c855f212526ae02b89a5048a0e4c28b800d2b9616642e0804300e21344a2187d303c200a439587332562176c2b680e98d1203a24d3c5eb2c1503a62b6800d00d203a409489ab036248344d349ab8106269e14a91a116da2d845b292ff142d26960068243048a010c26887d303c21cbc9588021002d268e04480850bdd26863b49354933f473cb7b82b0933b293452884bf14a9266ea24955e933314ec164493da44e16bc2f044e789ce264a13fc93d18a63d1c13f9072932717e42064915922a285a4c4c32904ed260eb7a8384925b01fc0bf8035013a1e4e3c98004922f0b4490848ef865209e202bc413132e103c47780572b96245c09e848b1331245e4cd89890826265c22188ef00b201548e7864b081e015cae58599125a11fc4c19661047a1a243718993122e070a4c9d0e11e1643247e680372959260e00c827b23425d2c13a492d80b2006c00c80490922051c9aa85e12cc25d2c2cf85af12ca489c1648993133a24b413d89ba925b0e6c2c9899f13063c447c490d901b224b24cfd0d5117e3e124ced08d2072089c3c3499b8826265c20788ef00ae572c23984671333264448b8994932f10ec2f14995838608f24c9cf8b21de3c4c7de908493234384a0e8f0b219243747e690e3006e537a4c7c64706c5157e846855f211d03ee06c817f006a0fd43d180fa931301bc477445380fe114a4c1c1e90dda157c2f593571e1125967ea8fc91fa63ea47e78fcb03d6157a477c965126521d62f781b1026212422afc58b0bd60e6c26a865310ea157c416884311dd25ee01a97832a31070e4ba81c292ef05745b849758986130461440db81b612424b6c3730ed217724b2c43f0bc5257e0df870906ea0d8a4adc107287503a6248814d01d2118c0d991af080e13ba4a5cedd1fda05fc7b64941880e13aa49ecee120160a1c7dd492f81e24b52495d1a1124f2e8c5cc8b91097e2e52490c4fb09ea2afa48cc16d02d200aa411c5991046010c2078435085e02f403c48238c5659021f6c3b9272a208c1f64917ae9e236248acb6b16ba04345b149138c36525a47fc1d500de4bac0d880af25960642479c1ad275123c61bb811b036123b6ad1832c83af075c29c48e98eae0744035939891cb077405981b091c713349f248df88aa599246ec26902da4edc8cd48d98b321782467c2a30361232618c9260822b14cc1b784c1022a55b49ca489f899a4c0a159d1e3056521e6211929c90df018402e81b08cdf03bc337950a8957194c25548578b0a46e2422c59525991af643791ab0d791c3636a834f0e1920864629086903b021c0b947eb810e06c23efc1d902ca0d340c747d59faa43b411b8ea88f6b164c01d946f0fd622943e395a88f67192c0df479b8b1e07e23c3cb05047a0be4584405180a2511a3bdc05126bd151602885448e93014460c474780a24e323a1c0512e911cfe028915c8e730144a8b473180a232fa31ac0510c691bde02897408dbf0144ab946cd80a249f235ac0512e85197e028865e8cff0144a1c462580a23b2a21cc051087117be02891e68bbb0144acc45bf80a2482229dc05127a514e6028940c8a6f0144a0b453580a24b5a154c0510551136602888c889af014494842cd80a2486215ac0512435071602891ca81bf014406f41bf80a21d220d8c0510389054ea1796d081fb0754ac6814c81b70144ba195d281230144a2383d080a301446b38d17051a3782028c4d701220ad416680db276201446eb84111ae5036e26b80fd2762342c26b8ff901b503f626b8d2d1aba397406d8c2d23c9036e26b93b100fe00e429a853b0132030c221863b2a6e35fa048cdd101b6135c2df83d709b2126c6e680fd09ae01446eb846f08e2024425d81bf0a7206c429b814d048a598423180d5254e16342c88e5c81fb135c0288dd71b9a11bc23885351a12357c31280390caa4a5425f8c1481b716fc26c849b00a2375c07e8d3f01b611c469340fd89ae16fc1eb84d9093603f46ed8acb1026222c2f785dd1b021abc0a945dd89ae16fc56588170f8e47dc6f384d70b7e2b2c409888b09b2126ca5088ce81fb376c0288dd708de03f42ee8d748bdf01446eb8d2708de556469794a11a3116fe2df80912ad2376c26b83e31c7a35bc2eec91909ad16fe26b80910a76572c68f8e2d1b32024429d95cb102e) (ReplayFast.packedGroup 6 0x9d40b4862d26792aae19b8345155531561a18349067a3152673ce751f8e0f6c7e24ce3918a3f0c780828d214d337e2c38583216d337601e8f6a99b7163c73b4cd983be54d266ac9a5271533260838368991704f46454611837618441584cc1810e57aa65fd3f3239d32e608283688a0b1414aaf4cb384d60c644d282f293b71334352865f13b5324e0b283609923481c1b44c8d8bfe15fa645c13f048d321e9e8928e98e3021c13b4c6d88b212ca629d2b32881312e2cb86fd0d9930b62cb865f0d112b6e0128366875b0eb427d84f515b51b662d8974e856b0dd40df82b50db130662ff935897c31cd45f04c11a21e3adc1ed9118905b20b43984ab389f62aca255d2fb09552b5e2fd8ad697c317fc4d24bd58ec2193259cc16515a12b5e190827295a3051409f8190959f06bc0e080d295975edc8ee4abb9eb61ac47af4a9d90de086a537c2df037d26e637f89b88c4b52c40d696330ad6189252dc9a5037d293639a831d05dd1b5e00c86d693f327e473483e71e89292602883ce94572cb47fd8b3c940f07740598379063e26440d8807315a927e679b8f3b07c2399a4fac2e3037d27ce078802a8db31b642bf46d7801e1b5a4f7d3d70d3e15fa4eec57304ed276e35a849493ab4d0c39795d6939f557c25c49b98e0a06fa4d7cf270d5e3caa4d5c77b07a12696350869d0afd264614d894f06f209a418f91af036124a637e81be924b1a6c27749178bf206fa460c3b5005522769eb929e90670c7c1af482d863e06c23fac04d03dd1c3e987870e8fd3399479083db1e451f2604180c08dcf1b9c3e491510d6645123e4c6b10d6e4522278ce8d0f9213c474747c987b20f6c74847b589a205323d9c3d922311c6604a8aac8dd704b409c81b08d53230435491348dcf441488186af21fd1b5e00d933c8d2f1b5c34b8aac8daf0d141a18ac68d5344ec1f38eba8d2f0d24631454581061512334c141025e06c232ec143026206c22d5c29703610b0e071802a82f71bb437990a881d349b4a6440578d9e1c22029c573058d000e02b80e92722264407989b902f6000c02b80e900ee00342eb863b044a0bd4ae585990086014c1bc926f0c5a473c00b81b5035a06ec02a8083257a4ac423384d101e216ac32e8573058609da32ec57f0bf61eca2d5c46708f211fc25d800d0e6a19a495484ed0afe4a7c13585ab12ee2d845b88b6b14f6247c49192bf16bd16ae23c869680a703a4324864b081e26e40bd800300ae01dc00685d705ea1664021807100a60ddc95795050a761cd42bf85ff053e31b4138429f857e09bc015405381d210ec2078413132226e40bd800300ae01dc31d82252b9601a402991a1118a094c2d5829f149231c45e38c6903a25f6c8d6429f8cba073c5ea80cb0f3246d491d88052e424dcc38c829f17ad19765158a5b280a29822d5c057044a05ec4dc89912b961a5ca0e86b3233a11cc32e85aa8d2f11fc23389ab0cbb12742a9460b96ba464c5b0439d9b5e5162029c39d13b6249cbf186c308e611641648052873b11fc23389ab13ba26bc45f839c872b286c50c82f9144903a61ca85990bb615c42b6805702f60bd4ae585c1008601dc03884130886279ca2187d303c200a44d292b10e561ccc07445ab9f923f3c7e580fb1db1154e87390cf1e2203ec86c449d8b1e0a34a3a80d91e110e5602b807702f60bd41ca449b8d3613b2227d3e3124d07debce85e283d71b5c27441e9822e03c2001c40f05320a5413d817b13722644ae5841300ae0894001847308ce2324029c05313ea07ac7b28ee903d23c5a0f5c1eb007607dc3e2925919ae035c78e8f1b29be3c520f5ceed1dae3b847778ee30fd23b6a029c05303d605fc1fe87c5114651647eb90150fea404a1fec03524b21e54ada41eba02245c48bc90f503d31acc3da4053806a24b402981f70f8a0ff406b907e80a700d47ee81eb122e40a2001c413000611fc0f4839d006a014c80e9019201a406c0bf89ce873b27cc7aa8f571ea6275477241e98826000c23f81e913e60e7422787bd113a5164776961b1ddd113e26a80d90f9220fca73957b1b123bdc7a48f1d0c9e1a5c18c849c873b0e747b28ee91ec63d0c77a8653007616ac49441e981b200d40f48daf03ed0ff692c8cd683d300d40f49011202a404c0bf86a883d300d406c839d00fe03ec8149027200e3ecc329858b0bd62492001c0f3092219cc00181e9007607dc168c7c524b2036466b41e9807607dc3e088830f7a1f240f4805313e63d547a98f3f1de6348c692839b295a163c2f585ab2a5e1a5c37586e70c1621cc30d82d105aa1972029c03b03ee1f143ca92592b6a05fc86a400380064064772892d2019000e06c805313e63b9c7748eed1dc2135424d85eb089e26cc42087a3105a536c00183fc80a707ac0299007125a400a0f5cfaf125a3eca029c03500a6281c4fc85531065014e02981eb006a03641ce864f0cb6536c3d187c90ede1a5c03f82cf2bb63f5a419c9ef201e407c4198d8493f316ac0f5803513f2281c80785eb2045281e06c94db0936475c3d149f9806a0e7443987a329b527be01a87a90f2e1f1cada81f713dd27d67af8f4d1eb23d744ea8ee693e73d2c7718f4f01b2163ca3a49ef82fe407a354c58b0d51279e268844293bb27748738fcf21aa278e06c950893bb24b40bf90cf218e3f2406c952893b7))) (q (ReplayFast.packedGroup 6 0x3806a328c1a9a4738046914bd397a64d12747d0170cb63f6a00aca991862301c00a8c3c9c03008474781b0880f101c6c140978b26025a0c6c1b31c01062e0c6818b036139e624b8e790925345e68b90429dc31bf42ee4edb83ea0a5a76bce1d04792f8639e8be09da3158496c4ecb8596594436f4ec992862422075c0e701d53afe39a95949d7730c461e8a9917ee056499992f89c1b306c5f787fb15212cce7068b329d6f3914b464eab86ae065a5cbcaf3173217345cb4e918b124f2c0fd4e5d852a397414c4e8f85e605b4aae4e8d961215e45894e8b982a15e45ff4e899c0e571a742c64724c13a0e11e8e831616173460b4e838ba25caa73cc4e308c539de7e38fcb1b2e3efa734d1a10632338a733d59306c5245e14a829906a6530a2fac5f5122d387e13d8e1e9c2f385c01e80391d9917562ea85892a35399611590449cbb09741b14e55adda5832729c34906863032725cdaf059539262a98f889c8b391488683d7222d39161ee83e3220d38c601f8e309c1b17447068c74966738345994e418e3e4e826a1cd431701296e1bb8a5a9c7f3d640be8f9e9c7b4c8c9d385409c7330d493d87129c2b00fc70a4e358d424db2718c03700763b42717d09d07ba4292716c05b2b713896b7c8fd29c47557c20a4e21881e13a270fd41b2341116e22d81ea9c1307cc077949b04c600aa572d03f21ca08ac7e74a739c1242d2448c89115ca17445394e1da3465ab484a86af2131386e93982b09c2f3c0c01a8f7a9c2b00e476c4e11a7f64ba2706c5cf0b962cd2705cfc30d4e426a704d03704563f1235ec6bd1f7d381ea36805928d602cc15742899f9a3c2c14490a09c0b29ec5b8834116bd38060d5818e875b14f41d6429f83e60a7a6ffc3432889137e27b84de9bf7046cb3448eb835a23aa6fcc97f26993496692964e8c4b0a8c31246bd807a1af2287c50f28a519ae3aa866a802f517400b4df78ac64d726fac75d263937ce01c957084231c5c1084df18e2e46ca6c9cd931b6d25060e6927491bf1b6c46f48239046000a0b7c16f1281237605b88dc91cb0de4472411f823e4dc2386c7650e1937be21f800c8e2f1c5c00644d78402135a39fc531279915761b9873e88931574224463586f218d26f6c755263524ee1a1893a8fb30a1c3ec46f58eaa1bd26f5c36f23b517ce146978887370e6c2f94de98d46580a6f3c341273d37860ea97389bbb42243538fc09bb735445c54dd79f8a42dc1468f029ba33dac7c4828d1d992f4621f800d17a1373604180870bdd18e600886389b932dac6e1c4c316c536fe61e8c07068e2a626dcd2b50a1a11dc2744bc78c92192c49b4bc5978a55bc5e342ef85de590c8d84db592fe4b2c1b54c5398a617826d8c29504f236be14a8319053136aeb21930c9b530d4c93088bc9b4f0f7c8834da5a2b645b41ed8ec89b3b1ad425a4d9b86a609e26cac267052903ae07581b09b2733ac1138d649b1f29b45a0834716592a8655b82fb15412cae3c38b2596263fec58446f7823a4f8c3a086f696372c9458d82f91655363660394e917ed362e0e596992bee1a4458f4d89a42e12526c3d68300323272486c90d17d936162b985fb19de06fa646d0410969313622a84ea97a3488464641b9898606e2101cbd1040631326c1c48f0a6e27b26c0ca9117fe0d1c60d4ccf9202333a6bfd689052935f698781be9af70f6489540d181a2033c0d849ef93de06fa6bbd2d510f935365b88d4d16c11e0e3c18b6a9aeb58a40ee886f11ca087a4c3cfc3130e40d26a2cd45170d35ce5ca8579170135be31687da9adb249c227873513dd35ae85886a71f9935a69f2830a9acf21bc10f4d639ed608ac7ba4d619f864ec484d4d5fa1624ec47e641d786d2075c1b04d5d86d2421a6abc1cb07092dee1a08b7a9aab0bf411e4d5195060d1c5d74b7f86722dfa6a6c34714f535262bc8ba89a8b4d9c5d54d4397360d1c53f42399a8608e47fb82331d7d08e611a82391cf1350e8818fe1046e3aaa697cd2f1fc23eb41178ff69a5f34bc11a822720a535063ac837e98331cd460c4d3f82d24bc23c1cb6116e21e0c53d444f8976113a679cf9906d133966758cf3045a089c6724b799d0a2e2c17b8b789a5b0dd46964cf399d633cc1148d6a9a7359dc69c44d799d6135a69cd325244134de5b5857916c12e865c08ffb17292e765bb8ba10fda2e7206dc37701b6147628e9530958f41741f38e8a928f251c4908ac709ee3252699cb41167a13ec5364d2fa08e08ac8814d2d92321972695c69b09d534a60d9808d2361349e5478345153d0cf619e8a8e9a4b0cdc1a18a8c9a470ddc8d8802b036203ac1794d2187d23a6a68fc1532851347675183e1217d1bde37b974f0afd31b601f8edc824304846364d1b8c5a5b4a535d0751db129a653a8a6905f229aa031c063023a0f5268cc0df0a6e124a68bd34b1f513436043865c9a1700bc1874d09a08246c46774c559a12000a55cd1af0056037c0a64aab8bf609ca553cc5515562a9c19f8ab89a134c2c4114d07965a487c59e4d05965a15e459e4cffa1360f9474b4cfd961e2c145808b1325422c3267dcd131bba0a346b2432986ee049c35181b1065206fa59bd79f2a611e1e3c3823d05fa589a591cb23166e0be45a74cf9899a514267ac3e71d4d33c613f905b20be0f6cb654cef8b5e1a92674c08704ee) (q (ReplayFast.packedGroup 6 0x2b8e35986b71ecd284e5098c7306922ad2509c34506862b8a283c1d10a0d274638c8bbf1e5d082e5098af2840b082c1278cd9289e489c3c3820b049e081421d8cd9097639b2105c20b020e321c10547e9847a301c17c8be48417091c105827b19b2170431d82052cc212ec81183352052150c4e886e306a655dc9578787202a2cfc6088fe31e2e1fa259fca2b14da2cb48068b3ea07f425c8448fc1098e3bfa4e8d023040a082c66c8363202a150c13d89d11b5e4aba4e8c78723222742770cee1267140a62a19023066a081425d8cd92052150cb8f81e120732c4c90f8b08a0531e1c19a84bb09a22c92595d2af1655408e14c820aa02b133480a420b9a16408c8148cd906be082c81c8e69255d40e666c82470f0d40a667190238a86091c5764b77970e2ea417c8b76a03b1b3c385420b99b2150c123820b255e3d24576420b936e10ec105501588665df2809c0510362024405c802a9a17075468550118ec21c3a806d2671b15402e4d29226a00f4bb430647eb81061faa5eec23d17ba0be45ff479b8c1a480c3cd500395da08f417d8b5c9a8758cc4164d0b820e4f440a4469781c61b7a32bc6b10b0a342a2bac6971a8515be32b856f0ae93fe637686069fc3073cb4c470f887e00343874fdb8b5a17827d5d30f240d39b67d58e6c9f77006c06080ea9f670fcc38947198e3229125d5cb8d0af22eaa370c3270dc13ebe57d857915e13eb6a0d84149e872c645838b13120e242c7a18a669f3342a485386ed21453d7e2f68d009eb33c3c1f38e628c0f181c45d4f53a76a3b62736ce6d1a093ac6b4a8a309d5b286c2bc8a228caf443432b8eac9b3b00e4a5a4d29837634a25a7c6d506bd2c76578921f15f52276a62889c8c0f47ac3034b0389f2331247bc4fb11ed29d623d870a840b33647ac8b4f2e16513c102820119d6497c53a8b4f289e081458e8b0294eb1d9c0f091f514e92c76bea93e29607347c5a14205969e513c66c92270f0e3c548e78b4f289e489c1028d9d22523ac41f39108840b3eac31d8b03163a422474a9033212a08143418033009a4a242e94eb58d0a1a1c2bf422d918608b40654d9d9b3a44341f48eac9b3b0f8c1f28eb4969f10ec5a746d98db215fc9ac8d9c9a03163c68081fe9e2f48146e04b4f829e3d4c66c8185021204047b18f170f0e3d7cafd8b4f2d8e3d325a7c185029e04240808cd91e2e1e1c7af8b4e9e2f3d4c78b8f638b324aca78bc18504f63c5a7afc62d1c213c5e78b8ddc9ea733647b185991ebe3d4c3c34f5f9ebe42427b1cf5f19b23d6684887871e9a3d64b634f5f8a8610fc0068f631ebe166498586490c965d2c7b6c6f716853d969f18b429ec73c548e78cd9169d3d7e2a18f1716153abe5898b1914ce1fec5834da79d5e369c7564f5988662852081c10325d13d5e31680169ea74acc49e4f4d99ca2c2a5a7c7872f2226524dac58f136a07ea5a6c5eb1195182630481fa830b2d3c5a68d1f15e606141c98af115fe499c92f8f1503c223c457b8aef09820be48484f2380363c8a79bd11d0d5e44825bccb792dc53c6e2e78bac9e2f3a5484483e52121359e20993c6969f06141c9925f1e2a07844788f4c969b265c0c24a139426025453646e18bf61b8253ac4d71acd28562de8f368dcf041c0a745bb8dce08f20c2c14f020e06120e3c26f25850616b6e8b4d1eae0cd478d85bb029e0da40c28afb15fe29945788a0d1c3a4d0438384f706be3c5c57c4185969a053c7ab83351e363c542dd80f324be26dc3c388f1038e2d3c5a58b3514ea28543af93731bfe025440381a103092d3ead586b728392d367a98f1b1e2a16ec3f881df24561d94576918d169629d45a68a1517d22d3a4c8c99106cd36e63698db89eaf16ec6718aec9ea710cc78d944f19b216ec7ab85bd27c62d0ca0e8f529eaf489c7a6820a9ea757a485e47ab89161eaa105cafb15fe2bc4577820b15e5341eb588d069e9f04749f2974f04413d1e1e997312b613d162d8842e9e37178c2dd8f1b1e8a2d0ca0e8aec9e8b5e449f284332e793c6e78d85c10b763d3457d8aff15e22bccaf28aee9e37077cbc24f15835a4bda2ddc5bb1a3d33966aa8bfe8b7733942f18f150a8616cc95996290b2e16640a881ad03aa077c324864b0b763c6c49391ed0d464774bc881bf24c20c9c98a4f1b8a863c544db8f49233a3d148f686b31e8e48c44238f1a8b77178c324814f0a8616ccb14815103aa077c95985971e2a5984ba5925f0f9a5cec7938019003609dc7a68927089e16ec39a82c92cb53d363c389b69e9735545b04f4999c639a41af4f4784660a347534f459cc608cc76c4f438c46250278acf1521213cfe2ee857e9e7726941784f37ac320f34ac785b905e13cbe528809515813c9e2d997aa9e4b06fc3bd86a49e4700640b9886e8247048c8e24f219bae0f9478ecea71cea0a347314f1ba33a375c70a92950caa3efc1198e928d07161c2c691308cfb0c940b945bba7ca16ecb028471255212da2aac6830aaa19f210ec805112608724d7c9af1e5d3c5e23b94489e2b3a841198fcc9df313e452e4ef7a46216ee8ee87cd096212cc2dd96049d5f0f941eb8eae843b18143204125af22086cafd821d024a5d3a77ac0eb05953bce6378ccc9ddf2fdc19d8c3c9dd3035c06c90f69ccf51247334ee7ad76453a62fcc610b9a317a771d4211695) (ReplayFast.packedGroup 6 0x1dc15d848508e60e9c01281dd029a053c03b843d023a06f40d9807300d219cc21f8ed10d1235d4911882702de0af47d88b1311ee2c62413c99513bd208e21f859b08fe122c0f1814f00ee0aec21e882282df04744df87a302de46ba411c1dd029a046c08e814f00ee10fc3c38e83132a44a215dd7011045078e23f848509160aec6f082bb03c6121424581dd00de01cc4b894328fcf05b469f466186ea274c06844bd8b92251c8af809b075a12f4b88457ba27e453c7fb84531e65126e14c8ce3124d0aee23f848b0576078c2cd86890d8611fc2428473091610f421f859b0d1219842bd82f50ce60e9cb6d806900de01cc24d899505791e8e4a38add283e130465e8ad319690af64ef894715ba172441383ac83c711fc24284730916077428c81e3057a01dc6f042bda4a625840ee843f0bc60c2c797811b02960af41bb89bf11fd0af66e788ff03e6250c628890283c711fc24581e3057701dc9b7938883c70af415d81dd08fe14642428473087e178c3d181e31e5e437465d90e483c71e8c21f81dd08fe1464342848508e6122c3f381e313bd32ee5a18c850b9a313a0f1c5e31d0626547d2917f204a43f424c80d903c6335a4efc5e31d0646023d1c48b08e611fc0ee8519057a0aec21f89df0f45321664b8cbb09823332627c5cf1931277e0ee89df13291e8e2f18e8315323e840bf8f5a857b121423986d31c410aee0ee847f0a321a142428473091610fc1da82bb060a0c24aec82bd0f45277ebe197e3189e51423f3c30513bd1e8e21f8e83047a3e948bf90252302036466b84bf0f4620fc4ef947921f90af621f848b08e611fc34281dd0a320ed415d95d906120c14741823d057a196e2618c1309ee2a4215ed4bd1f4245ec81080d919ae1e8c3f3883f13be43ec32d82bd2af653e4186917309ee49ec6288a7a989f1a7c21a95c093bf5fac16346c18d82277a15dc1dd087e5b6c097806f00ee31541858f2f059e313c74189951f4245ec81090fb1dd2335c92282ba989f0c2c0fa82dd05be033c1bb8d22904f172c41386be8d83130c25f86c0963f59f4b3d8c6093bf37f4ab284f713bd1b0655e84f71909056e2a3956f10d221ac4558893013e1b04627872302b525762a3956f10d22c7c455895c956706ec0789022943f099414949cb9566272a4feca1f13f9394e202857e9a4f008422c8c8c99d308349ec4a239ca6349a510cf531e05266688b89988d7b1af47e28f7b2afe41e235ed3b50d7a3f5250fca191442288c50f8deb144927ce67489f29d9f2d844938ca39ff62daa35ed3b50d7a3daa463c52d0a6214cc65140e5a11a416407288c69c3703c40d4814c9bef449c6034dcd9b9a4b0a6c2c2a30f91112e22597b8800f1e24003806c9a1b31cc9564cb38a4e4032625c7171c3518960da862493b71c5c6fb44e78112139a161c1f50585271e006843f138d26f639689da8747165c4de4397872e0e8a60cc73d183117de2fb8d84988f1c0c6254b2183e632ca290c52128611cfe1b7873e9607311c5904ae18106343256ecb0315c22ba427a8adc83073c7c0c181811d9d44065aa857916b1065614b81949f1b025454c4ccb96e229ec27d8b6a8f071e0c7c68d2696072c0c27d84f719953e3672987829e3f3e34880817f1e3d0cf66928bed067a2d828b6d61f1de936ae106961884334fec10c873d1b5531d6666857918e944bebd4880c98e71cb4639444b8072112a893c1d11461446e68f92ab0a85085e10b80669e6f1cb4b514a439e6e446a505d12f224e1abc8954a0181d60b1219cd6a51402290c19c8a0aa2bf0574617515d80b224ca486c7cd0e2624328add5f5032145465f994d11805452610792e8a2774ba411149a5934a0c2a89bc37706154006a85856d2a1d3ff62a5876c9e975a242174e879e963a1c80085851ff944d60e88d90a24751b410d82a30a6e4ba2890d0b528c23f4288ccfcf123642ca88bc375058935ae22b84928bcb35ac2f2823d0d5e42e43538fd48bcb42d47c390ed0bca4202191c36306ea0c8a33dce832a9107e633d81f8949354ac5244f599eb23c0a887cdf129654426b63910907ca5d1a886c6932ce9442674c83df2155441e7b593b11ef5441612092aa9e473c8c10f432383620c8c0df4df1986a37c287fd731017602fc1e750f7ae1e43926f8cdf10b7a1584b0342aba6b24f8a12bc2ab04ae0ab2755c5251d5543d602f80c099a33ea47e2880f1ce92c0e5818cd0a1e707342a350c7a4820ac2085d3d90885040e0858102a17f0734547508f97de2ffc19c8a90a10b48c48ee94b2a0ff092c18394b2931f263c4a349a5934a3d9a6f8cc350b7a37c4b8982aaa0f73b64a308f02a0eb06d4839c1ad031d417e4ca8d6aa0bb478c8cd505bad160d8a829cfcf21ca08dc751504da5aa1fc2486d5fb04361f6c02e842e920324044869484a08f2c4c27d8a66a083207c90b848ea053186c43d502381724f7a806c10712c13f8e05780b125853d9eb83830a8cdb4f9c8d3866d28153d2e74385930b12457a643cc872d693cbe8ee830a9ddf3bbc6034f178b9a1902736c5cd244935160769318990f4c4c3204c738e6a1cf43a089ee9823041c9474b419e962bb2593cb0714ce0ce45844989810e2622550cb3d164e2d043fd8a6c94d32a845344b3f99b21e1a552d44f244d2a8655082fd05ee2a92509ca131a89)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x178c26884bb05ea01ec0bb830528623a2a0bbc21b25de23da0b7c08909ca05da07ec4d1099a12ec17a807b03ba10fc184830701fa5e4c06995c3015e02cc13a816f0a461e0c8d08ece82df125490b8cf304fa0cac19e8ece81fb0c1c18484350266134426684bb05ea01ec0ee80d3159e570c12580b31492189407e866f092a148c3c1836923421aa45b140fd99e62abc13e832b1a4a328a03dc07b01fa05bc15dc52503cd05be21f81dd00f603f40b78077057601cc037810708f23b24a19416f820e253c0a784792b19056e667833281fb0c6c0ad8487139601bc07e8299052a27146e683730e821ccc3a2873b12bd056e0ad807b03ba053408d811d01fa10fc4e58077057610f418d807300de104c14a84911c1216dc82a816e82b703f403d89cb063611e426684d10902119c098843f00ee0aec1d380cf086a103c330815b05310cce21f893f16362c8c53487fb1605056e039806f138a34ac19a8295097601dc0ee843f02b60fb4500857706650fb61bb88f101d619f2199ca0106e60cca0adc07300de2714695829504a650f425d827b00ee01a421f80c307da15dc570802b01aa3a0c11e815b097a057422982fb1aaa1a7c15b85a319c91a7e3c3802517d5114e7c88fef1e56542489843ed866a114c1b18aa1056e3a0c5828b0f07da2c32229d2a92e1a4e2c199c787127d05be5a1816f208e095218dc43f139601dc15d80fd03ba033c209843d081e0ccc0d981bd023a04a4098811b10ea485c4ca831b283a277c9288cca866710f421a84131396033c21f8077057601ec07e81dd01860ccc0a684750abe5f8c22989bf06e600940d8869f06cd114e24d8452937f0774061835f06ea06c434fc7e7063e07c44df8e548abf50f4ae0869f2f850cce207843d086a104c4e580cf087e01dc15d807300de01ec07e84cd08ce50f4199855f15b60d7a2afc43f0186338cb848e831996056a199cd2d03e607c419991a12006157a4e5c1dd00f62b544a749c9a89227224adc6b72ccd253e0a88481029124e66a8834506862ba249ad21f139524c68958eb307c2445203dc93100e601ec037843f00ee0aec764895a920746844a18902926301ec08396db00f611e4ae18ad08fdb336c7e985831fa101ee03d813b020204243f6897f20991fb603d8109020228ac3f6490f9d4a0f7c86047ed80f611d409d8101021204fc0ee843f01a6570c82680b503e6253c4e29655234233ccbf18931126a24e421e8305061257647da89e10fda243a515c13b03ea41324b8cb431d1919f6043867c82b7056c7b046dba89249ec13b86db09d1114e144871116e2332c8c191850dde450a0add0252312114c8bb407b80f6051c0ee843f02b608942f18971060a4bbc1b995c3242a2a724b8c15b044a10fc03d85e308ce051c099830b25de07c416e83b5209a570c078492f844a25c42bc8a7082b701ec233814702661344266847901fa07740ad8a2b060a22e406995c3015e0ed44e28053125d28ae07e807b08f21334268846702b6051c09981dd087e034cae188b9015e0ed44e292d501e20a6426884cd09760bd419a8827060e014e6d780531b61056e0a384bb03ba034c05980b502b60c1418488f682b70bd40ad871119c61e0c767415b83ba034c05a80b3015e0bd421f833502b6209e5698a2a82b70bd4183836924ee4aa41af86d512be1d2c41385c12f2609d48d08b6302b62a1a413c24b0c4a46844134ad395a62d2c5988b491a822cbe2e59066950f2e74880415b8af22a1c0e6815b178a312463587ed18d124fe515893f15a74ecc7fd8ad292bb257468396d7276615e4569cb2f166a2cccab7493f927e2cf2538cb3318bd25c64b88c4f18e925c62e885cd192d2576683895d127e31bcb77495d9a0e24fc9d98ffb1666257459a493f969629c45988b490b96362a47bccfd1615234e2bc8ee2904f2db453d8b6316c22d4411e861b0b96072c4664823865e0cf2386ce8320ca2bb203dc1dd00f65b6228ecaff15f6130c58e44bda2de45947cd88bf20110aee2cc82ba88b31f9c068407b882601ea22bc37301a10af603b830a812f01dc04b41939f9a41f449f8f8282df2d0c7cf901f230251fc87c4097a8d64a4c70388e50ad631c203dc0fd092201dc097843f0186315415e897f03260dcc18293c702de485c741823d0636265422c92f100f6025c38889470986172204bd14b1f4a40948c580971ec10c6e4ef815d04a9064e15e897f00ee03f4248812f05ea0c2c89b82cf02da064c18d416d80ee01cc0ee845927ca4b54978887d02da021c6f88de8863703f4248897f02de01dc21e843f097a208a15ec07718aa03f424881dd087e0af4371851906361c341ac926104aa3a0c11e95ab1b91095674191871f42408487d88d304a90c6e15e807701fa1244039812f061644dc167819308ae116418d851d2a6223940f892f12d5205b41af431b83ba07d4165831b1aed064e0ee85190dc601dc62a80fd092210fc0f18e83132a461c7d09021032643ea411c43f104d0af603b8c5501fa12440ee843f057a0c149e3882308aa491c4b88add11ee251a4b8ce8321c923de2e4815d09865bb458c45b7a52616dc8918e0690474f1c03b843f132a3a0c86f42bd825e0d8c330836883c707d4a9c816f83ba11748c792f081fb122c242847f03c603f4411843f0b3611fc24581e3029e) (ReplayFast.packedGroup 6 0x743f88077087e034205ac02519c607743f8807700e6056c4bf801d087e05348d780b528d62bb45ae8b612f0e2d4205ac8dd01690346a358ce3124e03420fbc7f100ee007401281dd03ee0474671820283ef007401287f100ee056c03d81dd19c607dc0948203840606c46c98aec84070094671897f00f61f9c19e8d6083ef053424b84930366045c5768b5d16c2485c270882305ee421a0f1ca231a9906e63c385e31d0642520adc15b004a0a620adc7f100ee01cc012897f00de34b400e843f2eea034e2f18e83067a429205ac7870bc63a0c05a40d18bc6338c82a8b7912b902d619e9102804b10f401280d3016a00740ee80d1037223c4069807700de009400e80d10372056c05a81dd06e606c408b80732bae1cbc974821b03ee21f421a81e2837301bc0ee81bb015e05344e292c282b7009403d81dd02b60de43a087330e8a06f419189170971056e0ee8025138a0344069807300de02d400e807b0bde21f455c815b20b61044203415b8a46101c25c40d181a602d4098815b06ee03420adc0b501a604c422b80d3019e01ec00e80d300ee10fc2f180b50cba0dd426684bb0372094ca6285770972056a0dcc295004b034c03980b5003a06e418d802503ba046c82888f106660532012c1b901a601cc00e81dd019e0094101899113a9080e05a81b906e6034c03b831b003a0774067887d00de086c0fb8069087e10d482a8b43283a080a18dc1b906e6034c05a813101a1080e15e831a8373034c05a81b906ee046c06841b981a6033c22c807700e601bc05a801d00f6077421f8453086a034443e943d03721c5c31a91af140e022c25c83648373178c10d8ec3188a424484a9033168632ec0dc820288b3034c05a813101a2114e1ba835e81a7007406984d12db9034e0ee801d271e02d421f88b908a62b540698acf029254ac05780b102124b0c16185e303e239cc95788f688a707749d580d32ca63f8a199c10125a902d621e80b486372bac57a8af32bd220e215ed5b7172e2bf478d4255a856425a0f1d05511ed02d605a95c300ee01bc0db81b50366007403d81dd087e07dc012843503c609ec4e2829513a6490c1298dcd010e557c0a692f1082a133423d846501aa03aca1e82b71d5e08f47418453097a0becb3941e380ee0d9c3f3831f120502d6ae18077087e178c21a95c300ee06dc0da81b3066a01ec04b87e724860d7c1b189cf0529025e0f98943138a24448d0851c803b025c14c843d016a0dcc00e812f01a2025c21f807b016a0a5412989c5069652f400e95d9060a0dcc037814705ea07740da808725e2346476894cf15ce26a4ac5852102db383460a40b5816a01ec04b801d025e271414a816d11ca078c1b1837508b1078e1a987072f9d05b604b807b052a271400e813b028e07740da81b713a6021c1b192f10a6e22f205ac01d027601ec0a38493012e0a5424b80b5025e077406780d10e821ccc3a294c509720c8a05ac29513a6138c076881c812f02d40b69257016a05b4964872f060a007404b93bf1da22b9cbda843f19c61cb44bf95d906e601dc097813b028e077406883330fce1cc40f196ed0e19078e49397c308de24720b6c01d087e02d4aec807702da066e0f9890282db02d404b8373003a04bc09d814700f603443f38367117a1c1c6a28414812f007403b80b5087e051c09d807b012e3a0c0978373092e57649df897f0186034420887e72b5638142bd4097816a00740a3843f2bb20dcc03b812f03ba3b2404b851902d9025e00e812f016a0dcc09d8147060a10fcaec809702db11641b3409780f61674249921700ee01cc21f86e3069e095404b89952f7635ac11e8e830ace56ac5a88b6b16ba2d8c0cd8aec816b10f400e8077087e178c00e812f057a0ddc068831b12fe0af400e8147027604bc0f1807700e601bc17a843f036a1f9c34d816d08de3cbc6718927016a437a0b6c37700f60774247816d1b05078e1bb897f00ee01ec21f84931d0e05b40f18e83132a3e848a28f5b21f6408406b951e866729e45328a7f15022a0c0cd8a7c8637007403b843f0bc60da4291801d00f6051c09d8369092e1c0c00e8147057a0da41af86d506ee01bc09780cf086a26fc4d593e4857b0af400ec31b003a04040848309087e4134bca8fb512110c6e00e81010212570c82681f303ea25fc14a8cf283331cb439a879d09121c2a0bbcf3d20ca49c413f912f1ba503f66038b6b06862a6205ac92f104e341459485791665014e20684b8803b0774b6c81dd003a22e403d8133008e02d41828199086a570c4e28295209a02bc07e805301e102d60ee801d117201ec099804701a6570c4e28295209a0a6405a80fd01e236bc1b1816fa98612e207ec46508ba388a059c4e7299e399cbe0401d899a01ec21f80b30ae20074a4383d301fa0c247da972e81fb02cc4bf81f503e6570c67940e981da05ba059c13309a2133425d807b008e077421f80fd08f611a407485e301a62b3cae1904d014202cc524845f01e205dc18282dd25de50c46834177953a0b1c97794491cd229945778af715fe2bec6f58af881d303f4234847b086a04cc2668e5f00f6011c0ee830701a62b3cae1904d015e02cc524845f01e20b1ca24830d087e030c20a8e69283610345b185e72f2627e407484f081fb10d407e8acf0266077426695c31492034c05980b1087e)) (q (ReplayFast.packedGroup 6 0x375c555830d1c2a5f5c23691a10d520ec46e88ac3902e54cc3e38fbf210654b477e4aa18b322a842f0896d0642468255bc23d2fae2d7421f8a1727222adc5764ab3847a4e44beb843f2e1a2acc5768a1716ba2ade5b1810d08762daa559ccd913165c349c881df2e960d3c1b9864923422aae13982770c221faa550d74b0b321784959896d2e9a2aac8d046a98202042466c812b1316077c1b986a91eae350a54eca7d16c52a1e4808d6095075c74128418383063c7c794817d1f1d0a7691d829c8b7312d425985b907a12a060ea943294ff29fc3ab875918b929fe64c875f18c129f65198095152129e614c8d9b052929de124807894eb4bbc1258af294e308f417d8be4889700d41d788170f52112c00480f494db01342c683e704620e924d3c28d12350cce03f8dc1134e17ac14688ef09f20cca3e7c3e928fa21fc3e74a69808601e2532c6d700f129262088712945710cc0014a238492135cb4f4a199dd64092503d0b30f1e3f3a500c1b5035a06424fccb610c16328a4afc19714f50eb61d68ade855f4c54157895f044527d627d8ef888af58fc7a285da82f73e640bd845693df349c39a873d0bfe31ca4f0d0351d2e013474b90a72136034c2c683a493bf12d4797872d259127760de81af29251b2e7e78f0d051a439a15cc6cb0572310a4eacc39087e28e24e7c23d17d60be460644a5842a402a19fc0390949063e638818e866f0cfc6068b71066e2ff219fc6e329e20cfc1a28bec9397198c16449c58f4a19b603f948a86570594336832a84ff419413f83d91e7906de0d981b7105926fe12681848bab08ac2ea46e98eae130c03586e8937700a449349ab835a06ec0a64993820e4f44bbb4991ac96249a159c021002209a4159495f8bae09424aecd2917c20bc24a7c5e3256608124a6c593006208cc0fe494380b201e249fc23707c2013c33e4791a3aa001204ec07d23761e444419159013a0d04a79408981121972497ca67068e2c2217bc9ef05ed24a63318998922f2fb49b58c048eef0ddc5ea40ff81fe1dda2e2c72d0b89244638086fb0cbe3cfa487c7590d75242602682290cf91f6e3ed91c50c9918262c786089207456c0cb48d396822d9411e8a1716c2234c52348ff998206423f3c7e7076123de218955e91df00dca4f869a91cb00dc0188e6291bb1da496948d3942e2d8c0358aec919f3dcc35b86b3205922f6128818489cb065c2728a7a9173485ca2493ec90eb4f64b9e48559dea0b2c01080c0907308049ec4827965e4802411c2010539207642a92f88fef12fcb16446da34239a423682c48fe30b14163802113b9096e2f6825a8fcf38c466e47839b2e4beca7f4745ad5625320fcc59303f11d0e14a829904c60d8a39dd68106ed1cde844891b1f811be63a986f88e1b42e448d8fd48e170fcc99d46f1887e283a370c019002201e600e80788d5333040958137119e350a352c50308aa4e142a787352705194626086910772194234fc1bf05be1d0a34dc03703f519f601894b88ccf295404a8ac48cc7004c00d80788cc32d4c5b984a31431030602a80c08c6b420474982371f7d16de0da8ab28b6b34447844193a07a064c86f43c9879234322d1ced91cc608dc78745378a6e2e9a2bdd3d90c6e27d22bbc6a71fa115c685c8ea907ce43b22b4c5290e2114de7fd8b8889e333d485b44e7a3e63f4a272c4e51da638fa272cf931e6205fc8a144e38e4658021a4c93918f20d2455b44e195ae46dc0df442d8b6a10b225ec18d0e62063429c445f9a922e2a22ec6ed2d99116648783dd1a4105ee378817b21dd115e87386ef21d1114e29d86e1037d056e0ad8f7a887b2dec5c644078b16160c87643d589724ad44c9870886f312bc2dc86670d49077649781dd1a090dde39787370e150bae1758e3527150cce2c796bf1b810c6e84e909b07ae428217bc77b07a50a46a98944107a9086e04389370bf623ba101c07f20d90776599892f11a5075e4488a6d158a173456140af815e2bea0cdc7031251033e3028a76812f07c4032802a80f71c245a7871080ef39cc579407385f22e0a037c6932575007600e807b057610fc10180770bc604c426884bb003a025c03781dd020e01cc6fc8357066a01ec067819b25d63b6c0f889431655066e47881b10f0e36da04bc20300ee10fc2f1819b040601bc00e810700e650ea03dc20300e601bc00e810700f62714a1d407b840601bc0ee801d020e01cc6fc8077087e033c03d85e3012d01ee101812f028e0074083807b06e6494c0c588ff0ad2198a04bc01d040604bc067806f03ba041c0398df900ee075c0838df9066a00a429380972865080e00e95c32c1d07de396873514ea1e720dcc5211615056e7c383e71ce103963fb928b0ae9034e67f90a081a3464c5f340b5899a02c608e814c815f26ec5774025a4625df4125401d803a00944bf80b5037602bc05892c3019e4ada05ac02512fe00740ee815b247a1fc403980b501a20ddc4788ab9010e0a42068c01d004a51343f8801d00ee10fc0dc40b5804a0074a26802512fe02d40ee87f111e21f9c03b843f01a502d600e8025289a1fc403b801d02b648f4012897f03ba07dc05a811d029a4b0c23b881f2f865f8c3a0855f0f0e21f46e684171042022407240b5804a1fc400e815b247a25fc05a8203087a0342101c07706f2373474440d1804a) (q (ReplayFast.packedGroup 6 0x13cc3bcd3c7088515de2f2819b044a4bbc82a8f670e5a1cf43268779002e010c53989332b5615da499c2251d051de697782250bca066c82a8f670e7a1b5c185812f28821a7446d80d50ef22c842c0859b254e29ca3bcc0d500264bbc82a813b003a00343bc870715020d7c4ed8eb48337031497790550282199418c82c71dea0b2c18282df054e03540cd877991b61a241b185810b3605d43bc8a728bcb4f6411292ef20aa56f400e80690cc6179418c82c5060a24ca20cc6af083124ce00e8c0f146608f45238bfe8bcb29ac4ba893304f64bbc112801d0cc64f6482a81470bca010c5328f570e7a110c6b38f668bcb4bbc82a813b028e1792499c22525de007451988db2cba2d8c49980950fda23d45394975803a097418f8b632c1e29f246dd2ef20aa04ec6b18f868f6b07843da48d1a9863d2a3d7c1750ef11d060ea8df88e1f01bc185444b82fe112a1e1c3c30f790d0e5b18bff06862a42086c0c502191be603881488ccf2a2c5ed834717d5137627c86c702b2072c40388010f6220a4450818703121ebc26e86f901b218144bd420b857a075c04a820b0e1e199a399c3712051164e0388075123115562c7858921d5153e112951d25dd057e052815e86e749243e1888b0d621bb42aa42d18d623e2a145c593000d06f62c785f0835f103c21740c5818a378c6dd81bd0e6606bc3a0823d08fe373c24284730a9e12d40e141c1848a3152062c1c11b96527467582d10516373c0628db704021d041b9814704963d9a0e0cceb1aca0b446ec822b038251dc69d42d19aca070469d859305a10a2e6b281c11a76164c1458dd905a3236c4e182d11b9652744688db291b736ec1128c5524c50a2e6b281c11a7600ec675822b112a1f0c168888b1b965284a4e8db2838326846f18d6519f607046ec8d13018a36dca078db30caa04fc6e786af11b507060628db703820a2c1228cec851736ec2408dcf1a2633ac39981af0e8211d4243848b2f86372c2a78de30ca6164c46d89751211070606294cb1b6d03166dd82f5051637640628c5513ba2832062cdbb19d608040e080c5048d283617a8dbb037a06bc62a81489343122c6dd428b9b760a2c24589a08517268417a8dbb037a06bc14549a1a9a6378a4c6c01d0885262e0388075005525f600e969a824716cc091496d8eba355a42bc04d10fe1abc42b4955803a283a43fc3e926c9215e43f885692871ea400248a98c96192461648578462215a30ec02f0c3921de20a84332abd1d360e594ee8e1f173452944bda0ea12f2179d7c905e51bc630d82a08d8b1d547f54317a022176448883168d5308943548e7118aa1bc2354c70f044a1aa43628f868d531aa47b5470f8b321bc67b586a91f0d1b1695992388d53089411b822b1ce23dd4352c043128519c67b586a5044a19c462a8f868d4b11fc7c584791f0a119c7c086a5006e3b32352cd110dda3e22338c235028e3dda328c01b002601e2003c03b138651d400387c48c4708cca3a461d81ae1954aa843338b1e0cca0dbc1b5036d13860098d2686df15b41b7416d8ec605b207fc11701fd11b626586a488b70a946c3445980ba3612202c1d3217d0fc613d8f488743089488d43758e063b821b7c56508b50c5e4bf901c84b3007450641b98afe10145e84195942a4f920b6c6d32d3904562ec837506a60e843878a1f1221044e26892b0821b1fac13a40c58b3228ac001840f08ad02be4bf81d50329027eb85843f001a1d84384868520dd01be21f837303be3364beb898b272201bcbbf8d6f013e268409d812f1c5a02bc02184392cd610ecbbf944f0ed24b4c1b9810d09c2064c8d0844e815f01bc04f8cd9025e26844c581df2efe38b4a27876925a60dcc08684e11d8646845b1409fafae4e44037977f1ade4bbc21d81df2fae262c9c8806f013e018c66c8133015e027c037977f0c562f2c66c939105ea06e2057d77f1ade18ac313876925a610fc00683b308fe119c338810d08da02bc53a406380de5f5c9c8977f1ade4bbc314862b03be03140a580631616043e22c96c4818b027cbeb939100de262c66c81df02565dfc6b7862b0c261da49698373018a04361a58d7e818b4bbc378944f25a613848d08aff15de2bd457b80c5098229d2062cfcd207a3a8486f96390b12242204fc06f2efe189c314944f03be10fc0068d0d099a5f0c9f18e2d19f211d423b859c80df2acc03793912cc24b8a037c6a920ee262c1a5827b156608f42e0833519b20bd49c897d7087e18ec21d80c5074e166498585e1052a16bc4b682530d8a1f5c757816d086601bc0868c3d12fa2f944bc8c2115322fdc3a68651013e504c61440c58d5241dc4c5834b04f62acc21f863b018a306c4b38a3312c62fbc548898d18290316354907713160d2c13d8ab3047a4e4431d80c51626130c7a140c5887e5f5c9c88cd905ea08f43549077086601bc4c5834b04f62acc2e083350c76043461e897d17ca25e46108a9917ee1d3405381c902ae1b2408a8c29013e12ecaf9829502ba094c6f38c0b1d75027e0ab81c9014e14cc349836f00d6027c45888a90ffa1e7c0d3923b0fe621dc1f880c50226043cb9183170c3a00e40478258821b23a408684c32c5a0e645f58bd915162554311406f93fe28b4507806f14711aa63248cd913162acc9c8966125c62adc55092812e96077c1b991a1233a) (ReplayFast.packedGroup 6 0x16e40248609219e18847ef8eed204e07bc80d4621a106496c76a8fa703de3e72304c60d0c122204443883f24b224b4a3c86211fad24b67b78ee51fb224b49094621907e51e44d984d51fb903ee07d860d0c1222047b8900f1d1e407c3109016934726843b082990dfa15142cc83070bc103ee7ae917d1f46460c07d917493431c7414c497b8b1e4cc40fd49759f9a438478590dd066643224b0c6db02e5257e123818492673f9c7f484d51fd924b680c817f1edd24465198bff182e5c5c607431582ae0c5247ace95212a0f8484548db94f6072c0e48a1a918b28cc6078bff2a8a305a454ccb7006233da448c7eb27e121f6b5b8b0c845f08bc113823520ad08be815822f1f6d21be3398710818b03145554855818a22a2334c0c50cd120b60628c2c855f03141574811818a268a044c0c501111fae06287ea8fdb031448842f7818a0bda3d7c0c510a91a7e062869e8af703142bd4797818a37323c9c0c51e451a5e06286968db3031436c4375818a0dd23bdc0c520251de60628d428e9303147924747818a3bd2075c0c501d5062e062818a8beb03142fa45f7818a17da39cc0c51ad91cc606289b88e3b03146234701818a26f2375c0c50dd51976062865c8dbf03144374091818a0242028c0c500a11b3e062877a8d9b03143a446b5818a1d1a33fc0c50e71197e06287308bdf031436f45e5818a1b322eec0c50d6916ae062865e8aef031433f4439818a10e22b3c0c510f9156e06285ee8a8b03142ee453b818a14ea29ac0c50a69136606284d8838b03140e240df818a037a0dfc0c5037d06c606281b08a334fdc22a96ea8a1f031421f800d240e136475a44e389f6073497a92372f49132611e8b6316da2d942538b66897b031476580211f7507960f284d10a31114e06287eb04f1112eb9f8c4a887b338c6b04391853e47e2192caa706490cf61ff8712864b29ec5bf843c862f5ae42e584e2861f0044010801685b7200c3ff87ef0fe61c7416d426b84d60d8a179c0c50fd62ae2153c0c503aa16aa089c1e10225005e8a48016852313ec2ad426b818a1d846be864c83db03142eb843f001a1d8426c83168337338c48e895e822b03142eb843f001a07b433286cf0ec2488408a869e8303060404c8fd120ca066c9d88a72833702640c0906511b6104c2078ae50bca29aa04cc26b25de415403481472dda236c0c08a6b14e63ffc1f18035075e2044441881310a2205c3cb880d2386066c03e91a11c4a112cacf94d7013202942e692f3099109ae46d8a6b006a06040cd841315ca05fc8d087932911066e817822b1f710606535819b25de41540a396ed11b6060413594831fa243ac7de908084d73f5473290ec833729ac46d92ef20aa56f41358efb02fa066c062801d028204ec034921724c20c1419292d1047a2a3c33489ff0eb202849a2426b9192066e46d8a6b006a06049779055028e5bb43f6826b033643b486b95ab117d066e1159045033640ea135cfd11faa3f2c0cdc6af061d0606062818103363bec977905511b6050409d826b14d612f40be88c514f509ae0cd829883af59c45d9418183363bec46d822520aa56f40c0848514e63ffc1358561052208f40eb830b1ece54c439a873d289e431c1588521036a4a9c47a832f01ae05d4b4385cd21010a4613585650ac20894977905511b6066c0c0848514e63ffc77d801d2b7a0a4418289ca852312140978141028e0c2c16f8291054e1c0423789df218e1484179825d2e310bceaae890101aa1eba153c0c5037e0c9c37d955d1202143c2294291818a0a9c8b6426b818a06040cd9055044a0074006826b0cca213493993bf0e021bec537830a84d706040cd8efb20aa089400e800d03ae26944ed826b299e149c19e41d7a7b2007403797e68303066c46d8ae51df6060453581d714e63ffcad38943102d075e977822520aa050400e800d0086166c33180170ace1cf4397866507223d9a0cdc22525de41540a395bd003a00342bb81d727b209744ed819b0cc655741798ae50522010c2cd8f570ef22692148c22525de415409795bd0a42016c148893306150bce242846f0abe14820ebc0c511b615dc535803504f6415411292ef0a8a051cb76812f0276075c242870708de29cc7ff94cf135236c418587e705e6203440b883f0f8e07fc73b41d7818a15dc535827b20aa0894977801d0a8a236c09795bd001a2b940eb94cf135236c418589a50b02166c539844b05e614820ebc57714d6236c572817f25de415413d812f028204ec381835312c2530cb44864d03ae179649690cc83af08940eb4577818a415411292ef003a151446d812f028215dc13a87310ac6533c3838355013e2b94535817f14f656ac448820a8aef4bbc82a8141025e15dc9ec85e504d6533c3838ae5105a24cc1af482d836a4bbc82a8141027606422f2c0c520aa0894977854504ee0c644ba882d0bca1cb41c48f66905b4bbc9ec95bd090a11bc2af882c92eb031411292ef003a41542a2827706324f640a0812f0aee0154ade800d069e0c2c4d282910b3620b6290819a8bcb03149779055025e05048db854527e206fc32f8577028e04ecade86890b36123c2f28369060a066c1bc85208bcb06d40c84577818a46dc158882c833717940cd93d90aee236c4998ae5090a11bc5398fff25b627649534933a5de01bc82a8147003a)))) (q (q (ReplayFast.packedGroup 6 0x21040cf43af80a214640be8d5300fe356c2c683af0782351a1d7c4fd0a3205f41d78d590b2e01440d284232caa5df42d884611ca50ebe03f851902fa01446a981a5033e14cc29883e3075e351c236842318f505f60cf8051077e11b428c819f077e142421d843100a24f1c03f8d150e4e14cc2988ac918f631940be8ca4877f067c21d8431077e01449e381a500fe345439385330a5e23dc63e8c67195a0f1c0bec17d02fe2aa41f18e4c878f01fc68a8d9910262174297852d09fe37cc6d643bf877e014468a807f007214bc2968e571ca2396c39296e90e990efe02881a500fe14bc2968e571ca21c9427f885910ba20fc40997591016391c1eb83cf1c55014668a807f0a5e14b46ea83bf078e05fc27f885910ba20fc40997591b32069471580511c8d0f1e0cf81a50a3201fc6a384232f5e0f6c69a8d5b19c229b46ac84cb2ef90efe68a807f0a3213f41d783c71ab2356c6cc83bf10190f1e68a807f007214cc29785310a5a05fc27f885910c221743b887a91026569c2a894bf078d0f6e0cf81a50846132ca1e43bf8ee20f6c4158ce12b3634d21d7c07f0b0e345401c83d9077e0eba0d2cd15034a0fdc1fc8819101a146403f94ff10b634c21fbc1a50a3201fc68a852f0a5a38ec6a5817f09fe217440994ff1ae1069628b819f8a5e14b42268c8f0a262b642998cab0a3201fc68a8727033e069438d8435086629746618095147a246c1fb863f02fe34c21fbc07f089a14bc296851315b234542998cab086a297404a819f034a1c9c647871b0866330c51e891b0a320fdc698463f8a5e14b4299844d1956108c03f84110a5e14b42988cb51c4e0f5c2668e4c87ef14bc296844d191e14bc2968513089a2b6468a817d02fe01fc1d384fd0ce61c8438d87f509720fdc66392e5111d0fde297852d0a26113456c85331956345403f80390e4e067c0d2871b086a10cc52e8cc3012a28f431f891b07ee35c23fac07f1a2a13f42c383e30fea38dc23d8e3a889b142c417843f0c76144c28c807f1a2a14cc29785310a5a10cc5668a59012a1c944218d991b3a20342ac883f089a353c0bf8e42908720bc21989a8905f007403f83a708860ffc20a47258a3234546ad817f1cad144e2928513086a0034219851900fe0e9c27e87270a5e067c0d2871b0a5a563420a842708460ffc4218401191e330c52e8a3d168e1c9425b8c730b2e0a9c76047258a5e144c29683ff0866330c64784fd0ce61c9c392871b097620bc66245138a2614bc29685331956146420893688a2714bc29685331956059c463851318991eae14c8a7a8a3314643d584fc905f172cb7d4519882213f423b8483105e24b428c84230a21146620884fd08ee120c417892d131a5dc43e9446d88da1cb428c49a189623cdc259492d90864f1c29985310862329463d8c650fa614c4299852f1942512462b87270e561d8cac98ca9194e2b2419d8b16908714bc298852d118e0ffc65a482f887610cc299852d184101fe68a8dbd09fa122c209840f08e601fc297852d1c76352cbae8e3280ff0fe441788431a7a01fcbac8e4290b735e403f8d708a331cac28c48518b2e192c427c5450bc11426284816703b60642420c5330a5e10c463e474d87c6161c1d744c5844a1e3a113c2270f1d0f0629985310a5a0f5c262884f10a21dc440983c087ef55ac1fb44fd9a2a37946ef858b0e9a00e4bb083b10fea204c42e84fd108238cc2088e4290831d346f28ddf0b161fd4420885b082211c46a5485b8072162c1d8881310ba13f440b87c723ee35e2420cde51bbe1d3401c858b0762205c3e3952d1026217427e8841082235e2420c58b0fea371a3a6cddf1bca268c496840f08262104079874c9083268c496840f108211d46a5474d9ae238ec6a584fd0e9a54b2420c92d1346377c6f289a11c665d8c420885b09fa104c71d49a1881e24b64d18de51bbe383c49689a31c1e377c6f285330a62268470c86ed09fa21744428d9f1b46269447b816d07fe115465449a5934a0ffc4d4c455118d269604585fd0a5e14c429692e7196a331c95493bc9343268c4d0492d9c2653d449649a39bca377c6de84130a66544c417885d2ec926862088e0e905714cc298961c80ff01fc299852f2eae20aa1e7c5330a5e5e2c2d884231a060f341f2845518f901462548423079e231c074854d00a124b62088e1891030a341de43c1a8e20f02415c52f0a5a5d6a3fac3f91056569a1dfd1fd077d1d363e3886087b714cc298804f07b60f02044c085011117de2b185730bee41ba310d33f2eed0a9e00e800d00ea01c4153421d843a380a304c2f524f1127686f81471d4902662e0809883df03ac01541158eb25db43a640fb8b3200a4245811501f65d2c2f085e326164e5c31485af0ec21fb40df86fd19c6113c27240fb8a46103c11281150382122c72f85992e6e00a431086fd0e3a1c0c21986490a8a37bc23981bf0b563ad45e885e7110203ec6e886cb093a07bc1838cee893b3ea47e58ed91f923efc3fa8e7483df04742dc8049093a433c78890d903de420a07dc63b1cbe1b8c07d892709320474304488186321a7a310c79d19c6404427285db074716c42274115934237bc3b0863b0382122c72f827b0b325cdc3718433052a0a6437e870708e615142f08225022a0ed4342850f1d6a0e8c2f382671a12268c67784990c13) (ReplayFast.packedGroup 6 0x592c68686a323da0b2c26c8e4b06d20e42134c5d92e6e090c2eb843f001a48c45d18da70e86122c243930f2552143a111c43f001a088c157826d0c5a0c3c1348d0d06be26ec480908680c3090c2ec9737087e003400c806100ca044c14490911b4e11d42598994851310fc00685d92e6e006408980650426083c083824300c6089430587e905320a5419a97bf29fa192c14485f714f20aa420983c1126a4372154c847123642c2144c51108ea442213fd7d52211060e23d827f0306404442a427f88f611fc20a818304fe0a542eb8597253e1a1442a427f8306566c0a38289255e011c13f42898b2e10fc24181830bae11ec23f800d10aa3ad434286b50c4e1c0213fc48308f64e441aa83688307165cb3081830d1109368d093f110a108fe7f693b12215060e0a385972b3624f4241847b06ea5d543c3818d1042060c3d54217942e2dac5a881d10986107cb1641f58b220ec2077c23d153212fc54a40e780420afc13c407785121392023c077008e1c1c073904080ef1a1c03b80e7803a039a03bc01d047e13f40fa8707008e5a3c18c8be1057e085c38186fd14b60b9c16f8077049a17940778204849b07d452d89bf01df01d403889b080ef1c1c023968f069e0c6410b823f09fa0b9c17482df01de19cc49e818500525f2c03b8eb7003e28745c88b811732249ca0c423f8d0e007407380ef008e1c1c38186fd0cca07d491085e5260a15dc10b968f1cd23b0c5b14217808e0d4cabc8da881df011c8ee87030dfa4f9436786a309fa07d438392fd08e6143c2168414808f00740234077968209fc7a6404781de004ca8a870701ce105403b86652bea1c0c37e811b042e06b4213966d047e0af409f8147008d08fe17382a8842f1bac32e804680ef007403b4177895a1d22077c68703ea199437e87030e0e039c20a8077047e03bc91083f881df1994afa870708d24734073841503ea1bf43818077047e557c293818d09fa296c16f8177042e110c0f2854d01de0d7a10bc205028649bc3d741778e0e039c20a870300ee07d437e8a5b081213f416f86652bea08fc29382bf00560fe410281430a6901de0738707082a1994afa87030dfa07d440f9491059222e41a983190042493427e8217082e1004213842308663ad4075867f0e3a135c0a19431049a05dc03b4217882a0084926840d0ad61c02077c9db0979039e23f80e701de1c0c37e869f2af2053c33280e7058e03bc27e82e70e061bf434f82170596006c0098a7681df03bc24e421781de166c38186fd0bc903be33280e70b361c0c37e81f5244213f416386a105ce07d4910869f0c9a1784515824681cf14bc15f82170cca166c0fa922109fa03bc073801b06321c0c37e847f17aa15140be8cef05ee2f4210bc49d0cca57d4383852f01de473415f8353069e0c642cd87030dfa0cd40c681f50ce611fc10b42f7880216e210bc01b002600a420784430bfe27bc17b842f2342028446d87390c1627f45d0845f0a6e209c10b449d8cca166c0fa849c8a5f14c4332859b03ea127433282c90632166c0fa852e8a63199416483190b3607d4910852f89fa103c5f0452d9d32246c73a44e789ce3f1485b803112f5139e019946109cd149e38186fd03ea135c17385f51d69127698283f98052110a1fbcf3d24e2203c68b42bd91fa0bc211fd3050802296a10bcb85170e36445c5418d847e149c083818d0dfa065a0c6c1d50a4e041c9fe823f0d0a085c6599253020a0fe4297818d278a13f4296932703ce240c0b1830b05c65674351892b032506361fc823f099a149c343809f19660074082818d21fe38e4221418d820e0754659823f057a063432f42bd89760fe4293823f0d0e027c10b8cb3003a494c08283f716820af47d78ead1ae64254035849c8a5f149c11f8687013e1a1400e800d020a4c1422143f98a5e085c1fc452f847e1a1c10b884e8a5b06d483a87070321014602887328a530144951451980a2519a0d3c051034d144e02887b68a13014439444ff80a221ea27ec7030dfa06fa0c6c18d0e0e56321ebcfd30c0e3f121bbc13f027a094210bc529020e0d540a5814703aa06440b181b5047e065c37e8703060e56349b4801d001a1a1467c847f008e2a041bb89370e92085c380437788fe493425c41ed86ee17140f642ef85860bba11fc23f07ae14a4230c10706ab07540c8958d036a0a9c94d423f86aa4f141ae810707ae007429481d5001a0644af6823f041e2a04226c3b5008d0d569e2835506ba041c1eb9253020a0c1c29481d5066a56340a5865f097646844fc414bab1a07540a58191036a0a9a0f6c1ed0eed10d694086bc87af041c1eb43db8cda47221ebc3d707b60fe63b085e287af0f6c1eb87611d0656aa1fbce8320c90f6e2b483db0dfe1b441eb8569196646840ea88fe87b714a438442218dbe08821ebccb324a604141e7c23d16822dac5b083c7a7722d8a1e0c4750902497c27643bf91be31ca1d7c90513a24f746318a4525ea141c43381a117f506962ba843f034a326c5288ac118ba2e5404a875326fa029c2198c7e834b15d421f8a9109f62e6c52b8c63012a1d7c9be80a70866320a0cfcc9b14a22b0462e8b950ea637fc0d0893a82fb165c2d5857e80ff12ec0a7400180024d92028c1a50822069428c807f00a205f46a9819f07c60f5c1f28d591a8e5e2c670419f875e)) (q (ReplayFast.packedGroup 6 0x17b463990c920c6022c6af8475008a323200dc115003600640b9405f826a0bca00dc05f0112006a0b9c4332505006e08a85d70016017c04884b508660f4400d800f00c2572c8a985d9087e00346398c19077e264c123822502e606a40e24173887e00343bd817304ca0c7c6718199278225dc0f189e1090e428a048c1b3035610cc0484115823a002c02f84b3011311d4238841480bf002c03085d90bae10fc006808910ea387c08e81eb052a2644686805f0032102c941405f8bae176421f800d1a1a17e42f3800b00c221d470f81eb052a041c53d939111b604041f982250b824b0c03883cb00be091c17a8307234e07140f6963b0d16103c0dc841102e6123419688ed0ce60cd43718223022a286c5c39697171504561be8115100e2d6c8348b9e8447139c53f8b8f143a3ce45c041ed895e2f1a0f5c11d001617642eb964b253d022600585d9087e003404485fd055502260058225087e00348d08295020e0474bf1847708ea020423891191f5625da005c08903da002c2eb843f001a18ec3258649090605f470b85e703d63f4c30386e310a907ae112878f03d902260f5800b044a281c0f682250f1e088c13d843f001a07ac0f6800b011217642eb863b1cea3f4c7ea80331ff2179c2f585ed0afe3f247dc941b0c5a022c32585dd0db621da111c63b011207b4111826703eb39d47e98fd5006640c48f581f484cf088c0f58fce844707b4112891a83db002c85b800b1f8a022474c80310b1e07ac85985d7044a10fc006863b1bae232c0fd864b0c92179c3e0817d03d907be3e1855923dd07b64419031217107ae0058089044a18ec23e846508f607ac0f692810822397c6eb81fb0f82220c0f790b70f4a455445f915683df3e5c3d28f9483db07ac23e822503da374448d41ed83d611ec0058225007e4a046e2877f138646720f5c00b08f6119423e863b1c2e3f147e98f6b1faa3f2c2088fc90bd654dc1eb827b0dc61bbc7e18ed927225854055400b80160224112863b03d611e420781ed1d0239ac4d68ec483db1b2c112863b219617ac4658fce81f31f8407c41eb88f2439c005c223001607b401782250c76119c0f78fcb03da088c005846701b2194c01780f924b2228c8ef82668017119c21f800d09e6088c3398fab090217642eb840f086607ac7c08f891d9a3dfc32990150dda162c2f584d500163df464a83bb195d088e240822308fe3e2a133c4f3081e154a111c47f081e3f54233847f03da120404482250c76088c8ce8267169a3d420f6c481011211fc2338ea91d3e08947388e75007607b2135c3f50f1a529a131c2631135099e7768ed51ed2397c0f68f5484c727d452f84f714c5088e0bf8cdb2c5e436a0f7c9c30f82220c0f68f0921b20a3481841ed93861f1492c87bd107e34448ec84f923c1071e29d8e4a818342243c78fc0811304c40a1813d00e201d40e381830486091403484bb0bb210fc00685c1099a088c80592af04c607b4937895d011203040f741eda55e4e4412987eb053e09c49ec81ed06c21d045b18b6716be2d945b88e3d14f507b60c6835f03d9098e25d82450486192c32481c700ea01c409e8131099a098c111869d255e4e4451585d90bae46846718e69253e12e41b0422389760914121864b0c92071c03a8071027a04c42668263028610fc0068cef0ae6177429d822323421fac4f94263a72217642eb843f001a17040df82b505e24c3c1b0833719c61d0411e860b16c2236c88695f684474e440e38a2b048a08943058736838f1334324864b0486098c0e3822284c704c40a1813d00e201d421f800d0ae6177429d82950fd600ac07881b50b26473c13c42238c9617642eb843f001a15fc2fb8294838f050c12182450bb210fc006900b2a0a4abc34e89db052a099421987ae8183109c06041038a7615fa046c04f074a375c33e40639f8a39d42958fc680c301842ec973704860804112843f001a071c111925f1e2a018c083826302060a64046903f091611d424390910a22272421d8fab0f46424a081c2250402090c2ec973700c2071c1118f1500c6041c13180f30bae10fc0068b9917020d0c53d90910eb2421c325864902064c3c4dd8029113a2e546dc863d1725098e21f863b052a4c5450e8b8106862d5cac291972b4a3f0484b861f0be5098619990928447071c03085d92e6e090c2eb843f001a018c0838bdd16c6084c14a92c304c6099c3a1857f19aa1d84aea8696838f01842ec9737048610fc006827b136e338c8d08063020e0fc45ee835f19aa084c0e34061848610fc006806104f650746718f210916121c7d5810380c63322046c43f001a48c42de80650c560234a59810304c20974639826a811b477446491ec80c35f540468223087e003403092c302020424083824300c61764b9b8f1524be175c32482a927ca0a22154c6490c961764b9b82430bae10fc00682af05521d0c89d8267261e296a154c2a90c150abe14a82af0553249c134c1e111e1023612182252faa023420782a8811b10fc006806125861764b9b82431e2a497c04685d700c6088c0808109044a192c32482690afe14ec66a8289a276182a134c10700c618ec2f382670bf609bc1af81bf03320cdc8a38ff511963af2111c5d92e6e424421f800d00c24b0c0808109020e090c03185d92e6e3c5492f85d7044623c408d81e104d2) (q (ReplayFast.packedGroup 6 0xd262d8829e867b43fcb198f46866f10144828ab4865b078c6ae4329831a5c62130c1f100b229a41218265091629a41128413008611d420789b71a563bfc1308797052909868488329065a0984846432da266447c896912509aa2e92194c8cf12662e9218ec5b3053d0bde2cc829e85e70cf422142f18a0611b2174c56b0ac60a7a172c1d5020e33e2163c11d099a4eba0ebc2c9058e3ac40eb8dbf262e59e2163d21f058e2a640e48a38859328c46048bb3262e301a163d21f17761d1461c421b96a22dac50b931716d906eeac6928e80270b1c14c85990c92192c15f8295064209ec14f859f00164acc39a8a2b0c761204207841300265efc10d802108fe119c4b284eb0fae1b8cb8681c71ece39242a1879a80270b1c14c85990c92192c15f829506421204515800b2cc24acc39a82b1035a06ec0a482c9002637ec38742c988761664324864b057e1cd4005930b25660ac40dd8a2b090206b40a482f500de0b1c13d8e5f053e167c207841308fe3d5c23393bd01aa259466d81ff12e21f143d386a8858f002cb30974b0b324acc324864b057e1204209819b058e2b5c190844a858f1204209800b1456397c2cc829f0b3e4acc31d840f08fe119c4b291a11c923d7c8308d00857f151414f42bd8eb21d4c66942b58532066a157c1bf063a17ba155c3491bb50aa6b268a1a853f178400585da8507481c126c6d310ed05e63f5905c81ff0544126828301fe18b436b92e900165984725829504ba01bc62a813b0c220c2c629859702f20a8c3348e7926065f4424b4179801618b412680ff02a21844b308e4b00de0c2c629859718aa04eca988ff281ff002c0bc40f1802603c407f891906c50a0e14c824d85065dbc005806f087e1b84ba5824d04ee38e48d088d2849b0544141800b00de0bd421f823d049a234c5b18b67086e130469b424d849a054414f800b0dc2192c1418ce3283a46849f889950af614149cd424d82a2002c09d806f0dc20a0cbb78c55087e1c4c4698ce3049a4a04144429f80161c3c0a8428382a2002c037974b050635a2144c30d1c2e39a46eb8dd1233a2b0c1d842838c96002c0a0862d0dae4a0cbc58df110ea02fc486832901890546325815083db3f549d890b882a3002c31681ed02a20104532415180163c548e785b32c5205440ea8f630c5a06149bd806f05320a0c20884b906c50a0e005818503da0a0c0378f15262a18b49bd91cf1ec616ccb14815103aa0a6443b92b506c50a0e2cb848b129d07b614181ed0512053c005843f2cc2198c4d591cf12b247b47f94289801618b42cb92b313560ac2141c00b0c5a14ec1418289030a3c540a7937b29a90a26005862d087e24a2141c62d001610fc1418a650236198c020814d035a22b498a82e7037e0c9c2f74283801618b421f800d2e960a0c15882050376166479d42838016061431682e505ce06fc141825d149a0a4a141c697029d02a67d48fcb1f8e02a473a426fa1420f8c84d426b8506535a133c58f051a23ba132cf7704d642642098473081e26dc132803b04de3cb488f9125225a0364133426f9dfe09ac84c841308e6103c13289b71eee00d42c781ff0f8a0ff44f189cc84cb09947f4426b8ce626dc20790991eee09ac796911f006a104c896817f294e1e543e288a71fe109ae20990990b163ddc77f9093211a00d40bf86ed07b5099e0bf826a84cb3ddc06c89b71fda3b744a58fe7006a09aa111c6a5030107b60058c55029d07ae00e800c80af015c3b085da837b007400685610ad612920dcd77300164ce20d9c00b10a106ae01c8033007e39820b9d0ef0d6243aa04fc00b17aa59dc04f412183a20c5a08ac2010301042e3b1939a81c7038ca9240078b0a08dc00341038462215a07dc00b0495033600e810a812329242214089803a003408e923324d2053402d8639019901565be8b870e8a2d6200dc055085d002e005822500360224858878f1f99022600d8a2b0112006c0058f0b21c2192432585d90bae10fc006863b044a3e0c7e6941d0be6496c2f3810320f900ae083814a8037002c00d81d5020e4f44a7d401b8036148c015801b087e0034987876100ce28ac005814f01f61c22033c48709161c2200dc00b0bb24e44015843b0bae10fc00680670c961924209843301220f3436c849f06d2006c0cd4067805628ac033843b0035019e015841300164dbc0a7824102e606ac0339391005610fc00681b3022a048446041b3887626520b9c00b087651444ca41158e86022e1b4819a805710ec9c885d90bae002c4ca811d011601c403a801b29f6075421f800d1a1a045401584091b2a10cc1e893e3183209bc25c8365064a10f208ac12108665702045c995272217642eb800b044a006c737814f04825de4932843f001a1b0c68685e70116533c08a849304f6485c36e8363150d04561b481e313c1022e70b843f001a18ec37185230d6a0f5c247878f095e40dc85b8e99221206f2030c3631b5e0da200dc01b00c22654044c00b044a18ec8708fcd283a3a846af80310916121c87189b521b9018600d800b00c2175c112843f001a0914a55808b21c240f484890bd011217ac864881100e2010416180cd20fa1f2c869408b887e00340388797052a24aa044c63b21c23f34a0e8d0e808b011c426401b80161764112843f001a18ec00d90e11f9a507468785e70bd6) (ReplayFast.packedGroup 6 0xba4493811d0db2165cb8440b78876066c0438ce314f602dc17a81ad001601bc850843306de081c74b80d307be4c2c84e420798aa572c18d41ad80160bd40378a7b087e236c50982ab087e0aa410d8bab2202107c4a0419b820a338c9ea80e585ea02ee5b0823d078e2daa05bc62d0c22021c07f93e900de021c07f829b016e3a5c8538fc31e0202ec16780e5130e40d46e0804d2a06081a072c08719c603fc0058f6301a6382a05dc00b061502de005830b016e192c31680bb01ca0b7c0df85fb064e5d32072c0bb239e06d43168611001632fca20873511b20cbc0cd92a5064902ee31680b70c96021c07f800b1ec60b8c16e81bf08da09fc07240b7810e338c07f862d00160ab48cd8c351e4e3d8c0da81ad01760b749e09283221202dc0728e0a816f02ec05b81b51b69066e2cb88550ec2066c37d82be833711c414c8ce303361e7409f84771abe06e41d185b1134226ea238c7610b2e1bf415f43a3874606e2236c5fb13111196175946a80bf0104094805e88bf105ca71443da4c22cda157d46b055e0baa17ec2fd0b9a280c1c287232ed909a692f8f1504d10fde997961126910f2e5a08fae86c306e476885af0b5a13f219dc105180d04ce1af813306d10b1e0b382c684af17344e241e5a7d6489a0bdcc0906762fe2099d2a90b7d01ee037836880ab021c0bd81f5003a5bfc2f185c1097604cc0c681e500f6063419a82f508864f6418488db0a6e015430d910080f7152403d41e5826605ec00e96ff05d207942cc840f0052468422193d92c66115a0f2c13304ae0d848d0407b8a96079403d4361810e05ec0fa9277003a5bfc17483610a9a152c06283210e110d8622193d91f59095e043817b003a5bfc17485492342110c66093d9087904ce0bd801d0bc6089412b845f026615246eb84430822105c3c783ab1fa504ce22f8257010e05ec0fa801d0bc60894b7f82e9028e051418481331ffa0d841e58539020a110c9ec842b021a33c41fb445f810e05ec0fa85e30826117a12bc17b003a178c25d825688bf0c247fe836116720f2a12bc2f516da285c11e8b63104e0c245b041f58e3a02ba0bdc087001605ec1ba885482f7002c009814705ea12ec22f81f502f63a620fac1470c76002c22f801304ae4ec40fa8fce84af0bd425d854904ad117e04382e908be4684660846500260ba422f92812e9a04fc1444465854619fa22fd1a1010e0ba4660843dac6619fa0bdc9970435021e043800b0026051c17a84bb02f610f2225c1d10dd110f66718257843639d49d88e98843710fc0378d731d5a01ac7d7417b8876021e174817b043658cc13a80870cfd086e00e96ff27b2279a0bdd6ff02f610f439d82ac82f709f42f182f502f656ec25d857909a22e9a0bdc27d2dfe178c2e082f5097605ec5d7874f04362d6c30d8645113220241848b8b08be54fc08289388437571c9ec8257144a2e7caa28b8a82f709f4b7f84bb0436571c9ec8257055a110cb40854902f5086e13e85e309760c247fe821b0a9205ecb40882c82f70bd400e817b1736289c4138b8c8437170400e821a887b09f42f1830909760bd42e0818d14f6112c2328b8b16aa10f430d8673003a1c4446d854916fa2e1a232c96d0396419c466861b16b5112e0c68a7b0bc6170417a84bb175a0c245c4857903962e9c520854910dd10f60c68a7b0d7e1d5483388b1115e25b4436889321e6191430d8b5503ca2d6210cc00f04310af63aa8e6c8233046437c41b78eba0af20d4c1a9036d009e01384e0837b0c1c0de42f189960bc2142c3a70fcd063e47f818e813b0a1404e40e5866a0392216c53d0d8110a683f8250845f08bc75c44258b2e1fb2175c11b05d50096a1e802485cf322464241f383e61e5a157c99905ce0aba20cd6b31dfd103672092ce851f141c97a81a1051e219a205c90d27b1102641c89828807080407d440186c206341af43fd80162f52068c0d118110fe61c183871de50fc60e581cf13fd018e884806287bb3f5487790b91e261f54263408d9f8a39d41f38fd080c70234a308062811b3f1474c90b72156163c04643db801609421e1c06f2bb107b60f6910707863f4c9d890b687870eac9d888a7215a0f0c78143ab9db23f247e283ab1b310f5e0d594551cf600b476f43d1880210ba1e5c07b06d10f060f18369003506be00681af08850eee75f963486df2e6c5ca8291170105e638b8109258604040bc40afaf5a4b8a00dc3cb027602bc240847908fe006c0018265032e1c4448e90a5215205ec29f40af8036000c057848b0b7502be057801b0006157c23985ba815f006c00180af1c5e4282057d6450826006c001891d158a0f04850401b8086104c1b7840f003602bc21890a3077625fc671829914f605fc7bc848b08ea5c2469589768777103c209836f0036010c03c822521463cd484f8fc306663c021b7c97f07664c144fb842508260dbc218862b08521cf41e5848108ea5dac25883bb2296451408387a2877711d4240848b0776041c1d643bba29a44e48a183bb083245021e5c41305690eb61d689470b962b721e0d0870d6e42921ddd14307ba44e2155c2ab0aea130c50943a5a8463b9a00dc05b0035085e10b823c8723110c201842e835f408c0d742fb85f655ba044c11d011212da1aac515135506760ce88f8800f0fa4003410387d2040a1a7c3e11151))))) (q (q (q (ReplayFast.packedGroup 6 0x375c06483e3283a050c8cf86251cd24e2a0a1c0b704f604c46718143236e2f5403781b119820c7c2fe83650316105213bc27b23420a2413b40b799c60ba421f800b0c7209ec21980b6884b148c287441f819240fa1fcc00b049103fe3ac89691e7202945e440b780de100421f91a1136e39a418f82750f0e03fc05b92ae87ab05442d443c78b3601121d7cb8b144a2ea42518b5a874b2bcc57893b915f50e0e28e8af2858f05b40a7429d847a3b1c18b8b2f07f2301a10aca05058e293a093c617249d03265ee82f51e9a03245da80cb80164c7c96940c9842a10ec53f8bdd0236049c7a6843f05ea029414e80c9039e37fc0658069235a46d4435880507060cd408c83a3958a2af456084bf250d032e10a843b14fe0a7405282f5087e049c5ee811b019237fc6088a90819329fc6308c5b18ba12fc0e8854710d646d406580c900d2304438c429d842a10ec53f8bdd024e3d3400582f5053a318462d8c5d097e07442a3944f10ca489c91d8201015a10cc62c429d842a029421d8a7f17ba3d3400582f516c6513c913820107460cd41ed806910c60a4c3cc825305390e8e0e780a52e42201c3cf80cb00d20f6a10ac43f1465084e00592d2824f3d345ee82f52c3208543518dab087e084c0938c61178631742198a452c32080462c8195015a12ec3f1886d2c59084e21b8e7e824f0bd45ee8f4d024e002c10984bb07462f543158a1511c50e8e6c0921f1829084e5ee82f508660652093d6190426049c8f6810703aa304403a8edb2fa50e6621985e28723007451940d381a61104562437580165ec2169c0a50a1214a43f282d3118506ee08381ba86df05fc3c889c286d7002c127416982d21972076c46301da19721a8ca3f147213d451b432b8f9a513c9f1425d84ba0d440b29377065641ca1b0c87705290d267a0916322ce0ccc802432f8b9608f2193c27b003e0c7c93d4325863e2582027c5eb0b4a0e642c18873009e0e6440c876f08922794836431d8b320c72176d52329f10b0e72e836883ff163c0ff42a582120b0a14fc48f082a1154141c5fd25cd093641086b70749006e1b1801a848b1494230421b9af644520fac333148502be3b280ae834f069c3f186f083e300c445b84a083071a4c0bb416d830605b400e800d0b2e0ba4057963f0849060e2cb816d003a003414f85e3015e58fc2d882450052060c09581010212263428a83911561060e0b7816d0bc609140fa9265123a086a0becf6b12363dea0bbc90f116653ba0b7c48308f60d8415a416d86c2021a085c61b0eaa191202bc5b3053e32cc13d859900ae014c0858241238a16cc2f18761002210ec95a8793028a37a482f410b852a014c08582e32e121664152873105065bfc029410bae12014c12083590615014e085822500a6166413d87368217178c00880530b3209ec6ee405380ae166414a8053021608340b74053ae120d643c385b30ac605dc14a805708b62564b8485990aca32cc005816d00a505dea578a7882db12ec1ac801d052a0cd413d8177030605b40be4183803a5a6c5ee80d10fd2110c20a875b243e48fc1f997af07fe2a3c4328853180a056427b84db0c7a369445f8fce82ef1c1437f87310a9205dc0484053ae120d645ee829500ae116c4ac81f100a6053c107830f2585042eb8483590bc600447a6405786a60a62029c0112dfe16a40f885b300a6015c884923123da36bc5654057a9664422029c5990826015a01bd2611ecd004621f876100160ba401b80130022042c21992b50306081431c805283071d8408592b50026015414a852310ed042e009800b021505f647b84148217060c1ba80870409004601b800b0b6606e400986490ec210cc95a852307aa21dc0088019004241749a3403785d2002c0858151006e16cc9b69347030a006453c403785da042c0a882e9001610fc31d86e3040a18e453c806f04ea46845a090971dfe42247e08037200d042e08582ed0ec205f414a8523049a1c220bec2ed0c761b8c0be90b1283a438470a900682fb021c17682e902fa3c848d080ff025e05043bc417d8016021c38782ed0c921d844dd93e50d4616fc0df87311bd21b4c43b8df0821706cc37e808703661bf43b0864905d210fc006817d0b6216bc005859725661094baa810b0dee489c3c3849b21210bb632487610b32104c15f873505da122c27e82b485db1d842cc82bf0daa1cd40058f6314560ba432482ed064a267cba6970d1ece1a5c9b7432580160bb420987110ec2166415f86d50e6a3d8c1749661031a1c3c192970d052a3d9c0738dfa864b104c324806f02650bb63b08599057e1cd4014800b1ec60aa451582e90c9210fc00681852f42054453c85430042071c17687871eda424218dcc3b08850b761f983b72b0d0b3e0d689e8855b1c5438f8644855702f450080b92595006e480801a851f04ec28d41db86d2076c14742a98b320d2208cc10703aa04649fc80751bf106960838de08133080404c419f8aea06940cf96e5075e46fc556428f8a4a0644649964484ff08f448a8aec8437338c14c836b14f5081e0a187eb1315072e1ef884b11cd06b627d828e8337072c27b8e2881a731841a38ac480e72dd40398b9e816f116432e408785320bd421f800d001618ec0438ce3087602dc37187610c92034c7e690e104361834750888918aa1f1ca8390b081a7) (ReplayFast.packedGroup 6 0x256c8c586b3230107ae31b8c9c833b3a140ce41c186ae299a0d7c01117a9035620787131319010e1688f768007103c154800318aa002cb3f859905d2090c9ec80430382089422b8431035e104c05c81eb085a0d5406a8467088236c413a91a114f619c41ce904e83b30dc4052851280430424974802105dd063e13d834d03b20d6c08391a10a4a533c0c7447b8c32525a0f2c1cf03c90d465b5948116a1017e31d800d015a1c3a00ec01d00bd0aae00e835083d707ac15543af803a0eba103c1eb040d11e600e90f488e307ac4c5431b803a0c6a13fc01d04fd11b600e8a9c87e300741f8435583d60d520d7c01d035d085e00e8216866f007419b4463803a58aa164c01d059103c60f580f083af00740eb4091803a0242179c01d05e5098e00e826288b300744624449803a24421dfc1eb077d082e00e820a822707ac089444383d624621e4c1eb079111060f585b6887f00746fb443d803a1f2221cc1eb1d6910de00e8eb0872b00741ca4339803a0ce2216c1eb0a2910960f59456883f0074482441d83d623aa201c01d08710f4e0f5930887a307ac96143a383d64ac21bec1eb235d0dd600e88d4868700745174329803a28fa180c01d14610bae00e8a3485bb007451c42a1803a2842148c01d142d0a2600e8a2884fb00745304267803a28ea10ac01d13fd079600e8a0883730074525419f803a28da0cdc16f12bd05f6245826481ff0074034839505122dda004c8170012549a07ac03d01ea474c409881b117643aa070c56b07a60f42069c60b0659030e2c4823528e902b60128c16801b01bc0068bfe8103046c056400d801a10ec60a400d818615e48df84f30102007400680d3031a34e425d87610b7e06fc369842d23ba10cc21e40d38ebe030c2bc91bf09e60204371853d003a1e7435192a908e203844ce40c386f60322040c0c30236020417a80ad81663042040c11b018600743af81d30a7a0e142bc8807097621b49f480690102267479c843301fd02060618579003a1d7c05691bf09ea13cc083853d004a02049b4843318f9030e00e875f015a1a5429e837b004a3d3406991bf0af212fc49084bb26062af2056c0ad14ad020608e801d082e110c3af84bb06f63d348df817d018602b479c806927d2248404093f72e7a513a0bed1bf09e6007452b829109ea0852061c0c3082e110c0cd837b1e9a46fc27984bb023a05f41db93e32e9e1cf495481b917a9066e0618417088612ec0e7837b015a04747a683851e7246fc14887ff00d213d491d93e9157e0794544889f2e462a8a0bec11d014e12ec0e7837b1e9a0e1479c91bf100e01a4279886d107a4fa49ce841d15120fcc0cd8301179903fe6408c7f0fee31ea070c0ad0c76271c2918d3917a902b60e7837b004a3d3464f8385100e21b441e80ad086610ec6418c9b286e46fc25d88e109e60474b1a845501021cd416e84e8815b00941bd8f4d2946326c8df94a3004a0dec7a68947015a0b9403484331e72320a056d4a3193600941bd8f4d193e23842bc402585d60dec064843f004a0dd41098767015a39740cf40ad815a0094109876705d60dec06485791829009621d8024805715e48df84bb09e600aa012c2eb06f603247458025015b12ec04fc5250055018e3ff923b100e1e7c0528863052a01a4129882301f5009621f82eb06f60324070833504ce1ffc91d8433087600945df8a51179e31fc64c80ff015a01a4201402589e6038421d8433087e0bac1bd80c9066a099c403886d00160894b85827d1c3e103c20f8fff013e0d8c4a38e67292a41ec1d1802502fe05f409d846b00c509f627980e108760bac1bd809f09e6263a070c29901c1099e6a0837d039e2952070c2eb06f6038419482eb087e099c13e8a1d039e0dec0648b9929de1ffc91d8b57014a002c112863b214a3f0c2c48f010d361efc3ba85d32c62168415040e184ce09f4175837b06863f0c00582eb06f60d0c85282250c761624780869b0f7e429c3ba80e10849099e175837b0016089431d8267068642947e185891e02429c6e094c7084b18ec2f9426782ea0bac1bd818d2e323f0c175837b2e32506c1128f01214e099c84f43fd8b361a221fcc43f0876067a175d39117fd0b660058bd5058b18a4a27970b08490a5e87590ed0dda43920f3c02d0f9d079659e8b2d1a66363c5df41b3801603a40d98ec280bf003402f41b388664e4400580b3087e0034098824905320a5422c820702d20d8a076c23d05f22f62074c4330b7a0fe2059c0b300e210fc0068075052e583a059c0b303aa041c21f80b70cc603b407482c5020e046c21f866301da1494aae926103ca457424a40ed8a4a02cc083843f00de1e1c957938b23da0bac0f393291402457439687350d3a03b496981b3092903a63ef97cd168102ce15d843f0cc618e40ea8107001a02cc29286cd04ca10cc20a84cd01d21252059d4a3016e0aec23f8673087e1334234823d0166285c5b5913516cd02ce292806f2c1e32cc14c8415086602ca144c1d1075e1984b1682f910d60b645aa418b8d064b7a069cc6101a6326205bc0b703162cfc4db40b7828602dc124418b828602dc5524143816e050c21f944f19c65c2c8ae804300b209eca51800d0866103c20985bd124a1184365818b283a4f8c3d18d3907f9062e9c8847f1921050e4db80b704f64684a27806f2b56)) (q (ReplayFast.packedGroup 6 0x5dfc5ea8015016610cc21e801d0e860a642388061022e02c62398ed6802b062c038843b01ce0a6419a829500165dfc5ea944f2e160bd401b812f028204ec3f58061003611c418f80f10cd211142098463016210ac25b809f132a3fec00a418b804a039c14a829900165dfc5ea81b3006e04bc0a087eb06c611c418f86690866118a073c1bb052a0a64313862b0016513c0c5938b0632039caae81b91dad06ee14a82990c561cbc005970b1446062e097807102825a2421e831f036104a601b81ba810b062c00590eb0c76089409485eb010a343a094c1290016103c866418b80163f42094c00b1fa2131400590b4810b002cad54039810a11e2004c1ad074e3ffc74a803900b216f403c80411eee04a410d863102fe0a14004833e82533a5402c807900823ddc0d6818b102e1a9c4a58942818f10cc01f81ad074e031c2de8ddd0c7600e4094953703dd031e0d68039007e031a01cc03918d9031e0d6863b018e3fc4a9b8fe683df1ecc8984129a23a0f6488840c78c76246c1179537018d00fe7e08e950bc601bc059863b136e06b401f8129212e401c371832c82533a542f1864905d20a540f78109025204d4532845313a6100a0f7c1ad0b2a07bc3e28815050907be4db9506835b04c4844417d844a000c11141658dda03ea098ce9504ca04f474a9097000605f48488413081e04c411e88cf05a207d413a4131800609840c040c7a0923f9c115911c816306c421384ee813b013403ec5ed00fa00b4036838b0f021e148e18873013a0ae412d409b8162145c04d40b18262026e603830101362a3c0e4809f181202c430c80a717fe031c60684fb2b2e45841f092f2826304c40148c0c8263026c547813109f230141788164826304c40b2c23d0162027c6048bff094e300a098c0b1013e3024180809b151e0bc42658c0502b2510c9cd811d076e1cb425a944b088a207441b40b198022ffc11e813101621c7c04d8a8f017e18dc04f8c0917fe1d542188c0704320bcc2178c0507e6137a058cbff0602026c54781c9013e02c46044131847a027c60483011766186c04d8a8f039202c6b5c8431180d026e082809a813f10ec04f8c0d0602301c21f809b0ea22a3c5ff92f5035a21944358b61106a46d42198c01251a01ac584800b289e02c472e8bb281632ffc4f8939d18060edc9de409f97fe004416281ae81372ffc603809f013601a413e409f813e041c0ea84bb01622c7a04dc09f057609ac1808c0703de10fc2a382071802302417780a5176618dc4328853014209f432e813102ca059c1538b09282a0edc21783f3122e063404d427d813e342a135c09f020e02cc219814f180212ec10340c78a4609ac6028bff180e0c0411e84c31812172c35c962d10d6224c320858b0ce610fc18b82f508f60ab48da88670f5a219442986e30e220cd4063818d151e025441888b4818f301c18080c71cb201a46858a8e84d714341358763262109ae1359113151d09ae11e843f180e3024135827d18020ffc5ff87130986172c164427d8c325ae45ff427986a64eea135c17517fe08661358c09180e10fc11e96b90c3230041db84c30b960b249ec97af043109ae5478c09181a09ac5478c07181a4bd44358893122608f2135cbb31812301c1808be916c20c6c6f897e117d90866603875b087e08f426185cb0a8e21a441283eb074e12e2103cc0703de4e1c18041ef8eae08f20dfd5af019a597a08bc1171c35066e0b6819a815f1da405741b98262081a029c59700a506de08393f8832f006410c41918ae20f720b1c34709b90586143826a829708cc07b4121846e0d3a07dc58f23ee07bc9ab40db813e05b406d8307044a041c0ba85250242362421a40db806e178a04fc0db006e027c2f140db81b6027e0a5809e81b7063407d80da829712ec01b82f5020a041c2928197066a08f4763829d18de2cbc1bf843e82430aa401b967f020a041c4c6840f140210ba07dc03705ea04140ea810701f60cd49688e01047a4ee4090817b087e0c5a07dc335020a075408392d11ddd036e06d803705ea041407d833b036e052c2e882dd067601ac0e781151305052e0db837f100a224c666827d065e41ac6fa806b039e2f5c2048cb081f708f401b82f501f5048663b8121037103ee26193b9020a0c040e8829c81b700dc17a8105047a2c545858b13062e4ee40e882a080c743fc71c40378a4a041c0cb8337052a0b5c0828337006e5c2ca2783071fca041c500958d054e03ec22d81bf0e9607540c8814b097618ec056833500de0bd406d842911a208f41728aaf2bbe2eec4ea80632e41036e0b0844d002d00de08381d5066e06440b08037028e036c316870f089a384206dc10700de00dc0a384bb03aa0cdc0c8816306ba09ec16b83351fca0bd408280db04f2530c72f94cf00be08f459285d12dbe0a5c7e894ad2199036e14a8336806f0cdc9948fe5020e01bc31086510dc2036c3968295006e0b7c02c8f4f0d4a0a7a16fc65113da1a9401b40db820e01bc1858fe505ae0cdc9698de90c4219441ae81d514024ca44f686a5006e1cf416f869d07fa036a01bcf67006e557424843379fca01bc20042d780163f9403784010e1e041c0ea958d2652002cb30890318a616641b042d5afaa03ea0d3c37105aa0b5c0d341e5883e10140f2833685df39f491f42d1935e2b8c55d42759416) (q (ReplayFast.packedGroup 6 0x1c3c1718009002a18b416185bf00ae100200ac013001600449a3805d0b5257ec18e800d006e01bc38782e305c20024324864b00be06bc884814506450046006803700de0bd4004843300be021cbd882c2801b01bc00d800d086612ec00894a3010e3a2a008c009066a528c0058014801b18b400680090022006c009800b25a64acc0b782c300a6148c099400d801200443b083691cba0034008c525008900363b080090016004cafd872d001a01849c581230f0e347c47a8b0a801b004c004800b0072194402c806f001a1d841b48363058611941608e4a801b0024009800b0ca201bc01c8d1b055e4b4c16189590022003200dc06f00260024a51800b0036061401c8d1b016e0da41af8b410ec21b542df9091059a1a8c493401b8026002c00d80390ca201641ea8073043e11942b68e4a8037006c68f801c8037004c005831d02a24714afd801a803b004ca51800b047a00fc01290910f0e2c4c06480810eae101403b814f00424f9403d815107320072010c00b2bf62d1403292311dee12bc010407b8016528c5898405047a1d5c064878727ca10cc039801c80ef002c009803f004a42443c3808101921a941ea80732bf63b0a01fc00b030a01a405b807a804b002ca518b43024a0544a27832b0866285401f40138026022c012808d001639cc0048335294601da046c08b004a0814009823d0976053c2458e1c8027002c0458025040a528c17b82a90b5e004c20784130a8625d401fc4bb1ec90096045800b00d2023401f8025001601bc328808b01650236005808d047a00e4a51802500de0794045807301761e1c0648b132c321d5c219801c8177022c03481ad074e0304046c181004a002c037865101160234059c7870236489c95789450e5a071a046c00b00d2022c01f407b8016528c11e8af304b22bec26180b2804b002ca5180090116009403d80b7011902ce3ab938708662bd2046c23d15da2dac1488b6304fe130c2259227255e412c050869d2bea197203dc0250016022c00483352946061425d8e7300ef01bc81c40258016022c03b80250022002401c807a80ef002c045806f019201dc1028069007d01de00180768117002c387800d011a022c004801100de02b606d8368811b01bc046409f86520b7410a87fb06850236005870f001a022c06d801105ea10cc72e80868117002c037808b006e00241af83352946513c0c08f671cd20e0a045c03700161c3c006806f00e60bd42198087a946002c11e809f0eb24ee458982dd00d62f4a00ecb01161e2c344f88b128013002400e94a30016338c14c8181047a2bcc57d84c300de0f2a004c01d0012002c6718299086600342de80870d4a104c08784810569021e005806f16821482042c3c924610076a51800b19c60a6404397a3079d0026005870f29460024325838d19c60a643c380ba8013002c38794a3001201bc3c38821003a08f414c83a4803b5ec40c0876100161f6a004c29900161c3ca518009047a01bc00e8787049a0e9200ec00b0e1e528c037801d03c61e1c4108b1c801310cc005870f00de00740f1878707f200246974077801600960c28013040900262de94a310420024034806b047215bc19c840f0826009432382628013002c06384110011011601c8128804b04c40348930803b00e40db401ba212003200ad0391aaa027a005c01d00360054005970b08660094a18851b1be243fc25485bd239e06d40228025003600740058433286216f412480152f62473c8a98ed10ae243fc24c851b095202142788f590c7604fc0ad8e17011a0f9c45d84ab1d3d007600e8039806e02ca00ec039003901cebd88e5c8073006c0458076803b009400a801b00165ec446e80cb016e06cc069401b802a084c3a5800b2f62237421d944f074e006c06580e90866092400e80690166050c0d68e5d16ee113c1ca938700e500761ed801b8016007400d801d0071022e00580152f62237401b8e5c803b002c00a97b111ba00dc72e801c80730214112863b0072160c012840f01160f840788e6281173c147e3828d1b821f0444187a5081e42ea01cc0850c76022c7534015810a18ec00a80391d4e0b54045d0c307c202b201cc08b004a021401c8015044a18ec07380f107c242ec4d68fc681e33a744d68e7481cf005416a408b804a00540428e6307c20b547824039881e005407f80f100160094a188039010a13c428d8f59082243dc66f80e70c7604fc33f815b1c2e05fc0b08ac70116530a078c00b084603c207fc085002a0094278800b1eb2089431d808d07ce269c73a408d844a42b44d6808c81e318eca1880ac81cf00541b5800b004a039cbea810e81cf00541b597d5004a039c00a843b00165c2c042943111ea11fc209846708c2481c68e84e915ba1ac475483e12189039e00a836b00160094bd7840f2861022e0b8841110ed0116aaf841109d9006ebea824a802b005400d804500ef00949c8808500160bd401b81470a425bcc5ea836903c609ba022c025002a01a421d80b7042d006e00a801b003b4e4401b82d90781006e00d8015272201a421d800b289e03a405b844f02620ebc07f8e1d2716122c2cd8413008a01da00dc0152722002cb85847f082604f40a38461240e022a00ac00b01ce2f54bbf829500e2062c00a8413028e06e42308433087a05a400d4015831601c407382950016) (ReplayFast.packedGroup 6 0x3a64484903680770604668402f827605b42458fff004a04fc1eb810f000200bc45d880d102e1dc43e3803b1e0a3f1c74d8881218100ee09f848b1abe05b47ff8477008600ec89090d700823f42021c13f0916357c23b816d1cea3a7c29680418f060604aba8634807724fca868fca805f42d47e28e99127e42aa012c107004a04ec78e402582da56ac09f941d0076122c67184890256468403481370fd6375c6e988170f16203441f86cb07ae0fa4012827b08ee0f4402080491cee01b40178180807704ac09b803a808309ec36d8001051a08dc77e8f0929ba55ec78282831e0d00be24482e30c4a00bc1bc80df064900ee13d91a119c61fac8db84fd0aba0da2003cf0b1db200eca3f8efd000e3c0c3a688170f8e1dfc13d8ce31cd2011c200818f06cd00167858f0f1cc60014778804102061e2c78988171ba63c0c003c03308e63c22002cf0b1e1e398c1f480051e123b642d18da128fe3bfc3378efc800b03647858f0f1cc60fa476c85a30186001ca3f8eff1e263bf40198665000a41ea020cf0f03023bc4026887e8067010400180331e1d010623f80f300660b1c787403381b2121423f80010b0600cc0be94751db100ce245814f09160ad41da840f006606942458013008211cc93284eb26de00042c185c10b360f1c0f4804300a608941838055210a443c042826d012d015600485c1021e10bc319862f03d610e40248369075a09ec751867d1f9d014e00482f50b823cbc0ee8ef705ce2d0c08785cd11f6414a021c24b0302064c7978b42808300241848e8280670ed42458d670052076c0d281e10e861092018ced7006604f40208031008608f2018c041008a00cc0008069026208f435896b3233a00c2020d5ab008a00cc876813d1f0e22fc23390d680670114019800121da104c787816521c900ce02284130066000402086b1083205948494041808a3b5c01984130016010477f8f0d06e63b32020c0450b12347c76b88e5001607f43e088830066104c029909308ce0102029c28d0dda47442ac81f88067011468f84131e2643a42078033000101167e88fc129a63f52020d0e91d463e1432b90d4807f105c00940398eca4ad201bc3ff002500ce19990d0806300ec8768407081e104c86890e9066605fc12b40218012178a00ec4c31615006e004867a802700244c6400d8b1a0032008c181163100368f888ba8017002c0068483090206440048011044a178a008c4810e190036000828d001a168c005919d08fe3d64510400d82de4674005c48108fa11ac09e800b035600042c583b12762204c14686cb11161174784400b8002162c74c90b3215e00c437686530d0222943e38dd703fd00060058ea7000204f40058ea721c2003485b800321d60044870800d003642da006c00b1d4e0004006813b212d00360069043044e3f4a006c00100163a9c0208059001a0f8c03c824321d500367e9800100163a9c02c8041276a089403c400b847a003484b801300d25b7c005800102e6122c7e993b5216d003678880131fa600c403496df21d6002c00e90e1004200cc87786af001a0ef49e485d51d221ef486190430aae206420790cf08be16f2006c01321d600040108f111fa601a4b6f800b19c6468423a90d9081e433c20990e709aa003484180e3033a092c59d403380360082017c6250389009673495788043002c7e990b7002601a4b6f93b4803b04fc000401b89160002009c00b0002004c13d8f11020e11b200ac00919c6468413d8e6908021fc4abb83030789004e0058013216e1a9c7e940138012000424090e11e2200b423a90d90bc60c7415482252086072c861400d996e03741fa87bc8017000400590b7090243841f483df0035002e1f283e721c243ac7e98009006605bc87785910762205c3e3894d212e178c02a822504f6246a000c009000242dc00590eb1fa613142f1400b80161704b6f8fd30002337c00584f1216e3e2496f88170f8e3a9c0178894800b39a4356400180163f4c00296df21d63e24753802f112a1f1492c8789001a43841f48000801b0034004800b1fa60014b6f8f891d4e00bc87588950f8a496409090c3000e4384a6d90d912a6092c009832f1629003623f90ee800b001420990e6800b00247c4800d02da43bc2cc800b1d4e4414821822913861f1492c800502fe3c42006c00b1d4e003400a90e107ca0fa41ef90b7003743ac15490c2802b00547c4800b1d4e425c7e98233003615542098f1121ce052c1b790d908d243ba00dc009001600542cc876a802b425c0058ea7216e3f4c119878e801b0034870800b1d4e425c7e98233002a0944585401580163a9c1198f8902de0a2c87740139fa63a9c82181f10be209ec2aa819b19b5003603f800b801a004c00590e0802700240098225002a178c12a40158012004c00690b71f1257c411286511fa643ac0c083e300b22114800908280273f4c006878f216d00367c4800321d6003484b801321c211fca6990ee80273f4c00190eb1f12003484b92490f8a496401d84bb29b602c486c400d800643ac0a390e1001a0046a4190ee801b05f40018fd30aaa11cc07b90d88017002400588170f8e3e2485b8fd30b2a00340b790ef2762270c11286e12f2e09da006cfd31f1243ac9248147212d002e85b8f8923ca43bc0b7881b21d500260068013002205b401b806f0016)))) (q (q (ReplayFast.packedGroup 6 0x4a6c2b38c29047a3054ae492b8807b011401e801f001a077c0128149089a0df2022c00d1d2a0b74589806b182900f616e80490136003400f814f09763054413823c8067171c2e1809c804b000c98091a516d5007e0068e9505ba30540358b13047a006400f90910afa30f4241847d2e65007e25d92350385006611e82dd020e2a640e480f30092026c3ae9201100e20143d88893292e244c3098bbb0212040400b8b6b01fa01c49708dfe801b003409e82dd047a012460a800d0976209c04d85cb00d2133461492b9116222bc3fe889307de4c8c48983b718422eec38980bf011a022c32e8019064e208200cc069035a0e9c5b5823f1d565e842e4400d982a012411e85cb0eaa01a40d6897905ba42440e1811d01a22a640e480191eee02d401e81df0136321c46685e90e46185c30a8177072e003200ccc15026a00640f9801f052a2daa00cd09100d206b41d3805b001e0084722401580062daa009c10507e1002e30c80a70e7e1a640aa84ff09de20f438540098c3602941b881a705a5001e30d84fb2a81001619a921e800709ec0028ce3000613342688013000246846e88007001239a406f80d7002a197433f800b1e3a26dc2b085810ac60ecc311833d1bae339c95340158006134400080091cd2037c0098417000a37448d0827b017e387cb1982e92b5600540a389b7003208d4a3f4019875611fc0224015800613448d0827b002602fcb1982e92b56387c05e80b90002002473480df061a105c0028dd11cbe153ca99947f233a11fc1d5400b8006134400080091cd2037c13d8ce32342133400980072c1e00146e8865d0cfe02dc04380792b56032ca3f807f1db1002600184d12342004c266827b0012018c00582730032020c070400b80c609c2003c1a9063e018a002cce3000604e4096827b2342001c01082e9000a322a003c003027a002c76c813f136e0004083827b284e0ddc0a980cb00fd001666080950dd5000e0038ce3000a00048d0919d0b16000c6eb8e15002a0ec4409888b28de037c734827b1192235c1b34015802a00cc002919d283a000435983c3284900560198005233a5074000800719c609ec00a86b3015a509200ac0031bae3854002919d0002162c8d0800719c609ec1d88813111651bcaad80de800700148ce941d0002009400181df000a46748d0941d0002338c13d8599047a1acca12830907123f6cba5806d018a0c842a24003a342001c671827b002a00cc0018599008e0d9419082be808f036c3734033800a4674a0e8001004b520ca134015800e338c13d8cb900c9001e671800504f61b8c000941d234246742c580071bae009411e86af2b56000c2cc82a91e3a5cdc00a80df0c3a3744095813708ea224401980470e5a3d9c11280a9051a23942da4047804a09ec0028ce3000e375c8ce941d047a1abcad591a10002162c37180031e3a005406f861d1ba204dc095889100cd00ce1848765109d005600a8025800e375c002827b0062000c2cc80b70309001e6718001000a46742c591a1031a1b8c13d8e150762204c44580070cf2195406f95550afa005667191a1031a09ec7349555060a1fc2003c005233a507435795ab00021acca128e150b160ec4409888b074e1b8cb4896cf002a037a002cce3283a09ec039816d004a00cc6e88001284e4684a678cc1008e0a340028007028204bc3348181012b0a8c0864047a34209eca678cc11da200946e880011db2011c04a9327090a11bc0558dd6812b05b413d83690612077c18282210302033c05d40479da205b413d8175012a0da418481df060a088419481810c0a02ea019cdd10002509c3718707008e1b2c06f80d70066375c1f180f5108a413a019c47300660a340bf8fcb05da13542078fc8806700cc7844073815e122c13d941d234202bc071810710660da43838477082a266c21380730ab622f2071c107234209ec2be81df072648ac1b384890e5a1cac18f84770d965f0c27687a2815f50744db8001029e038c6e8800104f6000c6eb8e170b1a0ec440b87a9015e1004734828101bd02be0ef80af2455038e2289426815702ac7e540df9f7e0a3477e40719f1a0b72007c00f003201c41e940dd986a004a069c0d30215030e10080c280971d6cbd9886b112646d443287f3247621c40ac84f703a2186c05281d90de249540af811126ea51a4aa0804b0b4e160c03e40d599d2004a069c5c104020922068c1d5020e0532066cb090d2a299a065c32f0175002600481be8193002406a40c78012305a061c00901990306004831a8177002458a40b780122a0a059c00902f502c60048b6c812f002406840918012075a046c0090121022e00482f2810f00243b5408580121162040c009089101fe004820a80f70024264407980120e8203bc0091d0501ce004871c80df0024b37406d8012177a032c0090ed901860048a9a80bf00245f3405d80122fe202cc0091779015e0048c2280ab00241334053801230aa024c0091871010e0048c40808300244c0403b80122612017c0091865009609f816d09160a3c245803b02760f5c017957502da3ffc23b8489004a04fc0008d5f0082089477b4041a232448483d80431f963f147df874d01ba20341fa883f1f920104a3c4043a8c207ec3de883f215e41e41999479215a010624c8878807705b42458025027600ec7ff818128c2) (q (ReplayFast.packedGroup 6 0x214c20583f326d60ffc61b403d800a00949ed8c3f001a007c962886510a621ac01e8a8d00922a4c20583f307fe4dac54b404994ce224c023403d804a001461f800d003e4b14435889310ca214c14d8039160e00f45f880479bda08f201ec40b07e60ffc9a48bf480734b1443388a10f5a21943f981d10eb65e94a2d89eb0ff64d8c04980d7073e567a019c7f30eb65e94364936328b614641a08032804b009411280050006077c9808309234a0e8c2669231011a032488c40338ff61bd49358655024d0096006801f26020c2439782b1048e028403492f2800b001404d80030522007c006823d004a2da45b185cb09861ae43398039000600cc53d823d00020034148801f16c6172c26186b90b1600f4962886b112611ec5b2802516d2247c4918b710cea1bbc285935307fe01441b3913c806700cc001823d003e0034148803d258a21ac4498b6308f62d9405f802516d2001404d81df02ce4f440d84033800608f4000800d0522007c01e92c510d6224c43287f32476074448f89230eb62d441a8861b02224dd492a88c30216244c0194025847a00340018291003e00f4962886b1126247c491804714f600945a8891300950096002809b047a011c0128765000629ec0068291003e00f4962886b11262194429930115da17346f682ad16ca22d41f98713076e23a45b14025800629ec5b880010006003414881d1003e248c48f803d258a219c3d688a10076219442996a700920cd43ad84450d8e1bd49a480050136077c43488ab0dde0144346844716ce5f0c396838f05ea009435d40518c0200ec3ad87bb0f721e2c3be80512802106c05183fa80a34b144358893236a219441a81d10126538c8b0944b1bda537494640498d8e1bd47278e59269e49ac01a80d90c0219d49834047847a00340018291003e00f4962886b1126219c450886510a61fcc002809b031a2dc436386f5008e0cd41a6926b16be19d49b5928516c6525c48986170735011e002809b289a001404d800306120c1413f403d800600f4023818d0dc9011e889803d8006003453d8ccb09ee2da4001803d000a026c3b2823d256a19cc148801f001a009435c403d8006001404d8765256a1a1c25d8927077e4f0a002c04700060a441bd800d000a4d048df803d066a0bd45a8804903c6349430595cf041a1cf40fb81990566047c2388e6e80930bd408c4005808e000c1bd800d009200145b484f714f6039408c400589e6001402487110ce61e7411e804706f60034001829103a258d48388b67124e364490f860b1a4a573c5b74049847a000c00683351b86487a002c003001a1b9466583bb20e2249c002404780060dec1e74045847a355417c8a6701aa2a2a020ccb3152100b6b5c83908013492c432923b10da186c321922d0eb65204088937524aa230c01687d906220c4c02880090d560bfc8de93f4807b003400f809b03a6492c432923b0c360a6c321922d0b0646fc17a800305222d041a881111186079c30d8111262e3094461403b8b86185caa54031862e0e42012c0032b8a007e00180b1001a007c04d803106b200940214031803e026cbd3800d047a02ec02a80030162007c04d803100b2029422580c680634f6c03080410076015461f970d00ba0b3c0214025808200ec02a834b06ae01741678060803f00341bd800301620094021869500c200c49b9880710da007a018c1d5020e5f340594025847a00343af837b00aa074400180b100620cd4012886b10e246d4404921d070a02ec17a809701aa01644318069023201bc01e925f2536120cb84403d9b5e4a2a012c23d004a4a1a018c23d243e009626180c6803f01540e8943f25ea00bc8898060803313cc99482aa802b0854030933b1525003600a8019001a007c11e87e901aa009425d82dd17760294024861b0236026c0e7800d05ea30542e587dd0f421d141008069066a541460881f70121009616e8049001a0bd400c801f0fd203545dd80a50c36046c11e809b039e034460a89130b961e84446874500d248ec19a8d8d1b7e497c93f401f8032026c0068d551625006602482dd004a2c4c00f8019007e308400682f5047a29c40188bbb0c36029415e8897111a1e7c91d822c8063077c13d8c3f186a02fc0cb944d056e097c07583ed0e8e545415283ff2cc200c40f640258092003417a97a1187a1d3c0ef801f1532006401f8c2105ba4c04a26823d06962fdc3648157007a2f940048bbb27b230d4012820f04a615043fc882907a2465405a8c3121fe3ecc9a4403da6021cb402482dd129254145dd8201014a1f7460a401f8c12003200cc2dd03924f6c54c400d801a006400f812f1626051c60a803d02fa026c1e1830503023b0c8ff92308033003400c801f182a012458985cf1d4a00f41e1809a807b3054024801f1626173c16e80190eba073c835898301862eea00fc0150032012416e801f01361d749008f39268a30840d081a3014a2eec06093d901ba33a45fb82010532094c5f2833505b5007e184800c80333054006804905ba01a40358b13060e0c245f2823d0032026c34985cb039e209c3b988cd02ee12ec0e18c210c3619cc9b786c31776005410893d9076609042ce400d80920b740068e95007a2eec30d801f0136073c90088cd0ffe170491d88c3040208c41278b12803f003400f81df007a01245dd861b11e6) (ReplayFast.packedGroup 6 0x15411e800309e6001408281e1042a13e40cf84d126225d4c178872b013610dc1758391279e004c34884c10b960e8c17a95f6800b000400184f32ea2000404d801312aa026c6aa823d00aa1734001800100520ca400286ed190d000e00095e700aa000401483290136000c1488605068a004c206400581360154000802906521d3c17e89548007000c04d83f1000200a421b8215047a015400282f51aaa255408983910fa646942e5874505110016000805500520ca4b09880302c622ac0cf82f105d64ae41c84003820a000600680030002063410a81cd003e08f4002809b000e35544be895501aa0052003c003003e08f40068001031a08540e68030800b0044000c0010006007c00683290012001c10a92f50d2a21ac04d8893047a001414482bd06122552004c003003e0004006823d0016085400b80058536007c00183290c0600241ba8005001a08540e684fb25ea1a5401d886510ce026c3f987ad114230fc1a1809f26c600cc32c924e8017000c0029279048a444c292809b12aa0aac6aa90928013002c1bd8003001a002400c857912fa355406a89548033000c006823d09860e42004c003001a002410a801f047a005e0e680158512186c0164011ae1a0012005c003000a026c005970d0651002e11e800d0006002410a8005003e4bd4271886b0686224c61f834b05120af4bd3895480130634003c00d000a4f6c04d8003008e0cd400c8bbe800708f400880090016001c04d8005003e000c0068015176a259c4b18c130096010200ac4c30b96487c35c83350ce65c22008c0090a46001c04d801f001a08f401f801126c24d4c1ff952108aa070c943921f10d20cd4847915111565c24339866a8023002c00681d1003e303c4fd8bb68013002c003809b001a074400f80090d2a2f0430d801a8013002c003800901360014006801117820a648898335177213d49a04011802a001401e80a5003e186c003809b001a07441c3874522d2008c2e082010021005600b80098016001c04d800d03a2007c3ad8a85153e008cb9092011202002437984f302ba51a43238897107a005200bc01705ea091200bc007013600ac0064007800a5c3400f80170c36001c00681d1003708f4b5c8c1a802f001400580072e1a2f02003c017001a074400f875b00060004301801d0c36009400d84fb25ea001ca40811110ca4dd491d87f31216241c92a88c30b4e0134197807c8037007c00e861b002e00340e8875b14ce147c00d87e3112e230c04c8644804b4f6c002401d8016001400e93db15090076005801f002e2c044a8800d03a2001427d92f510ca219c43587ad1142224c11e86c50e4600cc5d8834b0531005e11e8005001a074400f93db2f4e0c241a580170c365ae400d87e3112e034c461401b801a21b497a8a90802f002c006801f150a2ec427d803880170014012801727b6006c00684fb00160bd40e8801f047a0c5c548401b847a007c00b8005003a0d64006800b05ea074418b8c1a8017005c002801d06b200949ed801f001a002c54f84f7186e006c980872d232a58d46138c2f1076306a00dc017000a00741ac800b004a00349ed8a9f09ee30dc0e8801f163208f42e681df24561cb43979635003630bc17d8bea801708f40128005002e007c00684fb003a002c0e080010dda4f6c2e686b903be12ec077922b0e5a0222005c005004a13cc00b93db001a13ec4a48a8b187e2a34364836d02ba074400f875b26021cb439591952c6a2a4c0058a94803b005ca2682f5000a005c149825327b630fc00681d1003e08f4b8683171c19005e00f800d000a009c13c801d100e21b491f8017031a009432d823c803b0074013818d003e026c90080d501da4d440224017804e007401284f3006e00149289521082a05ac2399277076a005a013c00500a2397200ac3f307fe005200ec049000a00340e880250136007c11e805b0dc613cc3ad800300ba0cd41a9921f070e12ec26184bf0ffe20143f98893003a173450182fd1e2e0ab430a86730b16183c9548887110a205442f888b07521a04b67864f00c6019408e8027096a008416590f11e3211d407d8a1915210196360800c80c7134cb1a8501062a2fca00ec00d003a08f202ec00d03a2009404d801f047a012402d84f3000a1d6c388879d0ce60bf453384f716220cc4b1a8b271686487a02dccb30009012602480518136003411e8025008e0cd490f84c322265a12024c23d003e026c012800d03a21d6c02485cd1aaa0bf464393b90dda306a024c00d019a2c62023c29900090096002800d004a026c9a0803d866a0a62012c03d004a077c182941100374fec00181df02360c140bc971f004229a400d403d81aa00960028025007a2facb868025001a007c9628871101200f45f5818d1516001404d934126a20cd49dd8bd8807b0094006801f258a21c44048005007a2a2c9ed8046807b0014006801f258a009401e895710ce22843d68865053607443ad8695013630fcbd38bd9047a0cd436480332f4a516c3fd925d0d1e1a3492740478136001412e89c117b100f600f8b0510e22024435889310ca214c002800d047a37b490e8bdf01364f6448693db07e60ffc545934917c5009600680250136464c8df4025800a009401e970d001a007c962886b11262c640248047184d012600f8005187e2ff400692c510ca))) (q (ReplayFast.packedGroup 4 0x19dc37688070c02185c17887b92452307c3be951307ed004600184c1094e209c17c8bde801300040828007001a000c2e5821d0016073c183800900f6003c2538a93068e1d145548bb70c260c3c089400f8006307454a83472d6d00360058003000e00141bd800100522c6460d8c270ee6129c4e78009185d001e11e80050176031c000800702360c1c0de800900a613040058057079a0ee426881130f6a145c134916b10220d22005c4310001002618381e1099e477493381951596003c20e8075088623c2003c0010052010c0828061068e08f43a98003039e0dec02f80970702201c40087b110522284003800900a60bc401786c7269213e40ac96a727de49740c381892e6a03643d2803501f1002600181cf000200a402183470702201c3cf88030fde21242609435272a080402b886327b20162003c0010052010c08280610006073c1a38381100e1ec440187ef109201a4003829b0012014c2609393286a4e54104969880130004268802900860414030834703c2514417880f312e600ba003c0010052010c08280610006073c1a38381100e20f402c80091fc20f7c0034009907a00041f08007a73a10c402b40059aaa000c11281cf047a008403b94ef10061f44002806b022a08ea002c22506f601dc00084310109000e00080290652) (q (ReplayFast.packedGroup 2 0x29c0828a911b024cbc55489d70102201c049808f0f3e20a441e928d26b6108490587811032013c27c8202801300340058007000a0dec0018001020a003c004892f10f9003e1bd8003000200a400787732d6e0be4333400f8022003c2e58003039e00045ef896f12d62a4c17c8183068e4cbc64388cd0cea) (ReplayFast.packedGroup 1 0x80032bce026a001c23d0006001c00281cf06f60004014800b001a00244b18c0f0c32)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35861 : (runProg 6 (evenMask 217) (s35861,get4 s35861 0) p35861).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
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
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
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
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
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
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 40] [30] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h70 h76 h82 h88 h90 h100 h102 h104 h106 h118 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35861 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3615,(R Z7256 u82 82),(R u1 Z3 1)⟩,⟨Z917,Z4756,Z917,Z917⟩,⟨(R u102 Z1900 102),(R (R Z5534 u26 26) u90 90),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2755,Z6474,Z2755,Z2755⟩⟩,⟨⟨(R u1 Z213 1),Z3810,(R (R Z7498 u24 24) u88 88),(R u1 Z213 1)⟩,⟨Z1083,Z5084,Z1083,Z1083⟩,⟨(R u106 Z2177 106),(R (R Z5766 u100 100) u124 124),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z6760 u82 82),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z4188,Z7639,(R u106 (R u76 Z489 76) 106)⟩,⟨(R (R Z1420 u12 12) u26 26),(R (R Z5208 u26 26) u90 90),(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z6022 u118 118),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3215,(R (R (R Z6948 u24 24) u70 70) u88 88),Z3215,Z3215⟩⟩,⟨⟨Z690,(R (R Z4409 u26 26) u90 90),Z7843,Z690⟩,⟨Z1629,(R Z5363 u100 100),Z1629,Z1629⟩,⟨Z2541,(R Z6232 u82 82),Z2541,Z2541⟩,⟨Z3351,(R (R Z7089 u24 24) u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3651,(R Z7284 u82 82),(R u65 Z28 65)⟩,⟨Z967,Z4794,Z967,Z967⟩,⟨(R Z2002 u40 40),(R (R Z5562 u26 26) u90 90),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2823 63),Z6580,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z300,Z3847,(R (R Z7517 u24 24) u88 88),Z300⟩,⟨(R Z1154 u24 24),Z5116,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2204,Z5823,Z2204,Z2204⟩,⟨(R u127 Z3062 127),(R (R Z6801 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4258 u26 26) u90 90),Z7666,(R u79 Z551 79)⟩,⟨Z1482,Z5243,Z1482,Z1482⟩,⟨Z2390,(R Z6072 u70 70),Z2390,Z2390⟩,⟨(R u63 Z3239 63),(R Z6972 u70 70),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4482,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5404,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2595 49),(R (R Z6296 u24 24) u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3399,Z7164,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3701,(R (R Z7317 u24 24) u88 88),(R u65 Z63 65)⟩,⟨Z1005,Z4838,Z1005,Z1005⟩,⟨(R u104 Z2076 104),(R (R Z5585 u26 26) u90 90),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6656,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z349,Z3881,(R (R Z7536 u24 24) u88 88),Z349⟩,⟨Z1274,(R Z5153 u100 100),Z1274,Z1274⟩,⟨Z2250,(R Z5862 u124 124),Z2250,Z2250⟩,⟨Z3096,Z6843,Z3096,Z3096⟩⟩,⟨⟨(R u76 Z608 76),Z4298,Z7719,(R u76 Z608 76)⟩,⟨Z1510,(R Z5276 u100 100),Z1510,Z1510⟩,⟨(R Z2475 u40 40),Z6120,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3259 127),(R Z7004 u70 70),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4568 u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1787,(R (R Z5430 u26 26) u90 90),Z1787,Z1787⟩,⟨Z2647,(R (R Z6366 u24 24) u88 88),Z2647,Z2647⟩,⟨Z3491,(R (R (R Z7203 u24 24) u82 82) u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3749,(R (R Z7403 u24 24) u88 88),(R u65 Z128 65)⟩,⟨Z1053,(R Z4899 u124 124),Z1053,Z1053⟩,⟨Z2121,(R (R Z5715 u100 100) u124 124),Z2121,Z2121⟩,⟨(R u113 Z2943 113),(R (R Z6714 u70 70) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4030,(R (R (R Z7559 u24 24) u88 88) u118 118),(R u65 Z437 65)⟩,⟨Z1375,(R Z5188 u124 124),Z1375,Z1375⟩,⟨Z2327,Z5959,Z2327,Z2327⟩,⟨Z3175,(R (R Z6908 u70 70) u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4380 u26 26) u90 90),(R Z7768 u118 118),(R u79 Z645 79)⟩,⟨(R Z1548 u90 90),(R (R Z5329 u26 26) u90 90),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u113 Z2525 113),(R Z6172 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3292 127),(R Z7031 u70 70),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4686 u124 124),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1828,(R (R Z5515 u26 26) u90 90),Z1828,Z1828⟩,⟨(R (R Z2697 u100 100) u124 124),(R (R (R Z6396 u24 24) u88 88) u118 118),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,⟨Z3540,(R Z7227 u82 82),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3619,(R Z7262 u82 82),(R u1 Z12 1)⟩,⟨Z940,Z4764,Z940,Z940⟩,⟨(R u102 Z1907 102),(R (R Z5539 u26 26) u90 90),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2775,Z6492,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z238 65),Z3817,(R (R Z7502 u24 24) u88 88),(R u65 Z238 65)⟩,⟨Z1093,(R Z5092 u100 100),Z1093,Z1093⟩,⟨(R u106 Z2181 106),(R Z5776 u100 100),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R (R Z3013 u90 90) u124 124),Z6776,(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R u106 (R u76 Z500 76) 106),(R (R Z4198 u26 26) u90 90),Z7647,(R u106 (R u76 Z500 76) 106)⟩,⟨(R u76 Z1437 76),(R (R Z5224 u26 26) u90 90),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2378,(R Z6032 u70 70),Z2378,Z2378⟩,⟨(R Z3224 u118 118),(R (R (R Z6953 u24 24) u70 70) u88 88),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z695,(R (R (R Z4413 u26 26) u90 90) u124 124),(R Z7849 u118 118),Z695⟩,⟨Z1645,Z5370,Z1645,Z1645⟩,⟨(R u49 Z2545 49),Z6244,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3357,(R (R (R Z7093 u24 24) u88 88) u118 118),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3658,(R Z7289 u82 82),(R u65 Z32 65)⟩,⟨Z973,(R (R Z4799 u26 26) u90 90),Z973,Z973⟩,⟨(R u104 Z2009 104),(R (R Z5573 u26 26) u90 90),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2837 127),Z6590,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3858,(R (R Z7521 u24 24) u88 88),(R u15 Z315 15)⟩,⟨Z1174,(R Z5128 u100 100),Z1174,Z1174⟩,⟨Z2217,Z5827,Z2217,Z2217⟩,⟨Z3079,(R (R Z6805 u24 24) u88 88),Z3079,Z3079⟩⟩,⟨⟨(R u76 Z593 76),Z4264,Z7679,(R u76 Z593 76)⟩,⟨Z1493,Z5254,Z1493,Z1493⟩,⟨(R u102 Z2394 102),(R Z6084 u70 70),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3247 63),(R Z6978 u70 70),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4500,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1733 u38 38) u42 42),(R Z5413 u124 124),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u49 Z2608 49),Z6328,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3420,(R (R (R Z7174 u24 24) u82 82) u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z88,Z3719,Z7335,Z88⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4857 u124 124),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2099,(R Z5606 u124 124),Z2099,Z2099⟩,⟨(R u104 Z2891 104),(R Z6668 u118 118),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3886,(R (R Z7541 u24 24) u88 88),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1285 u90 90),Z5166,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R (R Z2268 u12 12) u42 42),Z5867,(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨(R u63 Z3128 63),Z6880,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u76 Z612 76),(R Z4308 u124 124),Z7726,(R u76 Z612 76)⟩,⟨Z1520,Z5307,Z1520,Z1520⟩,⟨(R u104 Z2491 104),Z6136,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R u127 Z3263 127),(R Z7008 u70 70),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4582 u100 100) u124 124),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1808,(R Z5465 u100 100),Z1808,Z1808⟩,⟨Z2660,(R (R Z6372 u24 24) u88 88),Z2660,Z2660⟩,⟨Z3498,(R (R (R Z7207 u24 24) u82 82) u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z141,Z3760,Z7425,Z141⟩,⟨Z1063,Z5060,Z1063,Z1063⟩,⟨(R u106 Z2165 106),(R Z5730 u124 124),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u113 Z2953 113),(R Z6722 u70 70),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4134 u26 26) u90 90),(R (R Z7563 u24 24) u88 88),(R u65 Z447 65)⟩,⟨Z1383,(R Z5192 u124 124),Z1383,Z1383⟩,⟨Z2342,Z5968,Z2342,Z2342⟩,⟨Z3189,(R (R Z6913 u70 70) u82 82),Z3189,Z3189⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4384 u26 26) u90 90) u100 100),Z7788,(R u79 Z656 79)⟩,⟨(R Z1552 u90 90),(R (R Z5335 u26 26) u90 90),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u113 Z2529 113),(R Z6184 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3299 127),(R (R Z7036 u70 70) u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4696,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1838,(R (R (R Z5519 u26 26) u90 90) u124 124),Z1838,Z1838⟩,⟨(R u49 Z2701 49),Z6404,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3555,(R Z7232 u82 82),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,(R Z7268 u82 82),(R u65 Z20 65)⟩,⟨Z950,Z4773,Z950,Z950⟩,⟨(R u104 (R u102 Z1952 102) 104),(R (R (R Z5545 u26 26) u90 90) u100 100),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R Z2779 u38 38),Z6540,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z255,Z3828,(R (R Z7507 u24 24) u88 88),Z255⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z5105 u26 26) u90 90) u100 100),(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨(R u106 Z2185 106),(R Z5780 u100 100),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u63 Z3024 63),Z6790,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4214 u100 100),Z7652,(R u15 Z525 15)⟩,⟨Z1455,(R (R Z5230 u26 26) u90 90),Z1455,Z1455⟩,⟨(R u102 Z2382 102),(R Z6044 u70 70),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R Z3228 u118 118),(R (R (R (R Z6957 u24 24) u70 70) u88 88) u118 118),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R Z719 u70 70),(R (R Z4418 u26 26) u90 90),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R Z1656 u88 88),(R Z5376 u100 100),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2549 49),Z6264,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3375,Z7115,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3668,(R (R Z7307 u24 24) u88 88),(R u1 Z38 1)⟩,⟨Z980,(R (R Z4815 u26 26) u90 90),Z980,Z980⟩,⟨(R u104 (R u102 Z2058 102) 104),(R (R Z5577 u26 26) u90 90),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u127 Z2847 127),Z6600,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3863,(R (R Z7526 u24 24) u88 88),(R u79 Z331 79)⟩,⟨(R Z1180 u88 88),Z5142,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2236,(R Z5833 u124 124),Z2236,Z2236⟩,⟨Z3086,Z6824,Z3086,Z3086⟩⟩,⟨⟨(R u76 Z600 76),(R Z4274 u100 100),(R Z7685 u118 118),(R u76 Z600 76)⟩,⟨Z1497,Z5264,Z1497,Z1497⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6103 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3251 127),(R Z6987 u70 70),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4522,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5419 u26 26) u90 90),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2623 113),Z6348,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3456,(R Z7183 u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3729,(R Z7341 u118 118),(R u1 Z103 1)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z4864 u100 100),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R Z2107 u42 42),(R Z5648 u124 124),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u49 Z2914 49),(R Z6683 u118 118),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u104 Z397 104),Z3986,(R (R Z7545 u24 24) u88 88),(R u104 Z397 104)⟩,⟨Z1343,Z5178,Z1343,Z1343⟩,⟨(R u106 (R u76 Z2281 76) 106),(R Z5871 u124 124),(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨(R u127 Z3152 127),(R Z6891 u70 70),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u76 Z616 76),(R (R Z4315 u26 26) u90 90),Z7731,(R u76 Z616 76)⟩,⟨Z1534,(R (R Z5313 u26 26) u90 90),Z1534,Z1534⟩,⟨(R u49 Z2509 49),Z6148,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3267 63),(R Z7015 u70 70),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4628,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1814 u100 100),(R (R Z5471 u100 100) u124 124),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2667,(R (R Z6384 u24 24) u88 88),Z2667,Z2667⟩,⟨Z3510,(R (R (R Z7212 u24 24) u82 82) u88 88),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3764,Z7458,(R u76 Z175 76)⟩,⟨Z1070,Z5069,Z1070,Z1070⟩,⟨(R u106 Z2169 106),(R Z5748 u124 124),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z2961,(R (R Z6734 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨Z455,(R Z4150 u100 100),Z7594,Z455⟩,⟨Z1392,Z5197,Z1392,Z1392⟩,⟨Z2347,Z5980,Z2347,Z2347⟩,⟨Z3196,(R (R (R Z6918 u24 24) u70 70) u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4392 u26 26) u90 90),Z7808,(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5339 u26 26) u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2533 113),(R Z6203 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3318,(R Z7048 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4708,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1844 u40 40),(R (R Z5524 u26 26) u90 90),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u49 Z2717 49),Z6428,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3581,(R (R Z7236 u82 82) u118 118),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3642,(R Z7279 u82 82),(R u65 Z24 65)⟩,⟨Z960,Z4786,Z960,Z960⟩,⟨Z1990,(R (R (R (R Z5549 u26 26) u90 90) u100 100) u124 124),Z1990,Z1990⟩,⟨(R u63 Z2814 63),Z6555,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z270 u38 38),Z3832,(R (R Z7511 u24 24) u88 88),(R Z270 u38 38)⟩,⟨(R (R (R (R Z1128 u70 70) u82 82) u88 88) u118 118),(R (R Z5111 u26 26) u90 90),(R (R (R (R Z1128 u70 70) u82 82) u88 88) u118 118),(R (R (R (R Z1128 u70 70) u82 82) u88 88) u118 118)⟩,⟨Z2189,(R (R Z5784 u100 100) u124 124),Z2189,Z2189⟩,⟨(R u63 Z3037 63),(R (R Z6796 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4250,(R Z7658 u118 118),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1478,(R (R Z5234 u26 26) u90 90),Z1478,Z1478⟩,⟨(R u106 Z2386 106),(R Z6052 u70 70),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u63 Z3234 63),(R Z6968 u70 70),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z723 u70 70),(R Z4430 u100 100),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5380 u100 100) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2570 113),Z6284,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3392,Z7140,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3683,(R (R Z7312 u24 24) u88 88),(R u1 Z42 1)⟩,⟨Z990,(R (R Z4822 u26 26) u90 90),Z990,Z990⟩,⟨(R u104 Z2065 104),(R (R Z5581 u26 26) u90 90),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2855,Z6612,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z341 79),Z3874,(R (R Z7530 u24 24) u88 88),(R u79 Z341 79)⟩,⟨Z1254,Z5147,Z1254,Z1254⟩,⟨Z2241,Z5856,Z2241,Z2241⟩,⟨Z3092,Z6829,Z3092,Z3092⟩⟩,⟨⟨(R u76 Z604 76),Z4290,Z7701,(R u76 Z604 76)⟩,⟨Z1503,(R Z5271 u100 100),Z1503,Z1503⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6112,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3255 127),(R Z6996 u70 70),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4550,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1770,(R (R Z5426 u26 26) u90 90),Z1770,Z1770⟩,⟨(R u113 Z2634 113),(R (R Z6356 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3465,(R (R (R Z7188 u24 24) u82 82) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3742,(R (R Z7399 u24 24) u88 88),(R u65 Z117 65)⟩,⟨Z1046,Z4879,Z1046,Z1046⟩,⟨(R u106 Z2113 106),(R Z5709 u100 100),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u49 Z2927 49),(R Z6696 u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z415 1),Z4002,(R (R (R Z7555 u24 24) u88 88) u118 118),(R u1 Z415 1)⟩,⟨Z1361,Z5183,Z1361,Z1361⟩,⟨Z2304,Z5890,Z2304,Z2304⟩,⟨(R u127 Z3163 127),(R (R (R (R Z6903 u24 24) u70 70) u82 82) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4372 u26 26) u90 90),Z7760,(R u15 Z622 15)⟩,⟨Z1541,Z5323,Z1541,Z1541⟩,⟨(R u49 Z2518 49),Z6159,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3271 63),(R Z7027 u70 70),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z787 79),Z4640,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1821,(R (R Z5509 u26 26) u90 90),Z1821,Z1821⟩,⟨Z2686,(R (R Z6390 u24 24) u88 88),Z2686,Z2686⟩,⟨Z3524,(R Z7221 u82 82),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3773,(R (R Z7491 u24 24) u88 88),(R Z190 u100 100)⟩,⟨Z1075,Z5073,Z1075,Z1075⟩,⟨(R u106 Z2173 106),(R Z5752 u124 124),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R Z2986 u42 42),(R Z6753 u82 82),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R (R (R Z483 u12 12) u26 26) u42 42),Z4172,Z7623,(R (R (R Z483 u12 12) u26 26) u42 42)⟩,⟨Z1401,Z5203,Z1401,Z1401⟩,⟨Z2358,Z5996,Z2358,Z2358⟩,⟨Z3201,(R (R (R Z6932 u24 24) u70 70) u88 88),Z3201,Z3201⟩⟩,⟨⟨Z684,(R (R Z4405 u26 26) u90 90),Z7814,Z684⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5350 u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2537 113),(R Z6219 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3324,(R (R Z7084 u24 24) u88 88),Z3324,Z3324⟩⟩,⟨⟨(R Z886 u26 26),Z4718,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R Z1893 u38 38),(R (R Z5529 u26 26) u90 90),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2743 113),Z6456,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3595,(R Z7248 u82 82),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3616,(R Z7257 u82 82),(R u1 Z4 1)⟩,⟨Z922,Z4757,Z922,Z922⟩,⟨(R u102 Z1901 102),(R (R Z5536 u26 26) u90 90),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2764,Z6476,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z232 65),Z3813,(R (R (R Z7499 u24 24) u88 88) u118 118),(R u65 Z232 65)⟩,⟨Z1084,(R Z5086 u124 124),Z1084,Z1084⟩,⟨(R u106 Z2178 106),(R Z5767 u100 100),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R (R Z2991 u26 26) u42 42),(R Z6761 u82 82),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u106 Z492 106),Z4190,Z7640,(R u106 Z492 106)⟩,⟨Z1425,(R Z5212 u100 100),Z1425,Z1425⟩,⟨(R u106 Z2375 106),(R Z6023 u118 118),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3216,(R (R (R Z6949 u24 24) u70 70) u88 88),Z3216,Z3216⟩⟩,⟨⟨Z691,(R (R Z4410 u26 26) u90 90),(R Z7844 u118 118),Z691⟩,⟨(R Z1630 u24 24),Z5365,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2542 49),Z6236,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3352,(R (R Z7090 u24 24) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3652,(R (R Z7285 u82 82) u118 118),(R u65 Z29 65)⟩,⟨Z969,Z4795,Z969,Z969⟩,⟨(R u104 Z2004 104),(R (R Z5563 u26 26) u90 90),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z2824 63),Z6582,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u15 Z302 15),Z3848,(R (R Z7518 u24 24) u88 88),(R u15 Z302 15)⟩,⟨Z1167,(R Z5117 u100 100),Z1167,Z1167⟩,⟨Z2210,Z5824,Z2210,Z2210⟩,⟨(R u127 Z3063 127),(R (R Z6802 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4259 u26 26) u90 90),Z7674,(R u79 Z555 79)⟩,⟨Z1483,Z5246,Z1483,Z1483⟩,⟨(R u106 (R u102 Z2391 102) 106),(R Z6077 u70 70),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u63 Z3241 63),(R Z6973 u70 70),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4490,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5406 u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2596 49),Z6311,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3412,(R Z7165 u118 118),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3703,(R (R (R Z7318 u24 24) u88 88) u118 118),(R u65 Z65 65)⟩,⟨Z1006,Z4848,Z1006,Z1006⟩,⟨(R u104 (R Z2081 u100 100) 104),(R (R (R Z5586 u26 26) u90 90) u124 124),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6659,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z353,Z3882,(R (R (R Z7537 u24 24) u88 88) u118 118),Z353⟩,⟨Z1280,(R Z5154 u100 100),Z1280,Z1280⟩,⟨Z2259,Z5863,Z2259,Z2259⟩,⟨Z3097,Z6851,Z3097,Z3097⟩⟩,⟨⟨(R u76 Z609 76),Z4300,Z7723,(R u76 Z609 76)⟩,⟨Z1514,Z5299,Z1514,Z1514⟩,⟨Z2477,Z6124,Z2477,Z2477⟩,⟨(R u127 Z3260 127),(R Z7005 u70 70),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4574 u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1788,(R Z5454 u100 100),Z1788,Z1788⟩,⟨Z2652,(R (R Z6368 u24 24) u88 88),Z2652,Z2652⟩,⟨Z3493,(R (R (R Z7204 u24 24) u82 82) u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3756,(R (R Z7406 u24 24) u88 88),(R u65 Z129 65)⟩,⟨Z1057,Z4900,Z1057,Z1057⟩,⟨Z2135,(R Z5716 u100 100),Z2135,Z2135⟩,⟨(R u113 Z2946 113),(R (R (R Z6717 u24 24) u70 70) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4034,(R (R Z7560 u24 24) u88 88),(R u65 Z440 65)⟩,⟨Z1376,Z5189,Z1376,Z1376⟩,⟨Z2328,Z5960,Z2328,Z2328⟩,⟨Z3177,(R (R Z6909 u70 70) u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4381 u26 26) u90 90) u100 100),Z7771,(R u79 Z646 79)⟩,⟨(R Z1549 u90 90),(R (R (R Z5330 u26 26) u90 90) u100 100),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2526 113),(R Z6176 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3293 127),(R (R Z7032 u70 70) u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z792 79),(R Z4688 u124 124),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1832,(R (R Z5516 u26 26) u90 90),Z1832,Z1832⟩,⟨(R (R Z2698 u100 100) u124 124),(R (R Z6398 u24 24) u88 88),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,⟨Z3542,(R Z7228 u82 82),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3620,(R (R Z7263 u82 82) u118 118),(R u1 Z15 1)⟩,⟨Z941,Z4767,Z941,Z941⟩,⟨Z1913,(R (R (R Z5540 u26 26) u90 90) u124 124),Z1913,Z1913⟩,⟨(R Z2776 u38 38),Z6512,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z239 65),Z3823,(R (R Z7503 u24 24) u88 88),(R u65 Z239 65)⟩,⟨Z1094,(R (R Z5102 u26 26) u90 90),Z1094,Z1094⟩,⟨(R u106 Z2182 106),(R (R Z5777 u100 100) u124 124),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3018,(R (R Z6779 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4199 u26 26) u90 90),Z7648,(R u106 Z503 106)⟩,⟨(R (R Z1442 u90 90) u124 124),(R (R (R Z5225 u26 26) u90 90) u100 100),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨(R u106 (R u102 Z2379 102) 106),(R (R Z6036 u70 70) u82 82),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨(R Z3225 u118 118),(R (R (R Z6954 u24 24) u70 70) u88 88),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z707,(R (R (R Z4414 u26 26) u90 90) u124 124),Z7850,Z707⟩,⟨(R Z1653 u88 88),(R Z5371 u124 124),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2546 49),Z6248,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3359,(R (R Z7094 u24 24) u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3661,(R (R Z7290 u82 82) u118 118),(R u65 Z34 65)⟩,⟨Z974,(R Z4811 u124 124),Z974,Z974⟩,⟨(R u104 Z2010 104),(R (R Z5574 u26 26) u90 90),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z2840 127),(R Z6595 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3860,(R (R Z7522 u24 24) u88 88),(R u15 Z318 15)⟩,⟨(R Z1176 u88 88),Z5137,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2218,Z5828,Z2218,Z2218⟩,⟨Z3080,Z6818,Z3080,Z3080⟩⟩,⟨⟨(R u76 Z594 76),Z4266,Z7682,(R u76 Z594 76)⟩,⟨Z1494,(R Z5256 u124 124),Z1494,Z1494⟩,⟨Z2401,(R Z6088 u70 70),Z2401,Z2401⟩,⟨(R u127 Z3248 127),(R Z6979 u70 70),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4506 u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5414,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u49 Z2610 49),Z6332,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3451,(R Z7176 u82 82),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3722,Z7338,(R u1 Z90 1)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4858,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2102,(R Z5611 u100 100),Z2102,Z2102⟩,⟨(R u104 Z2902 104),Z6672,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3910,(R (R Z7542 u24 24) u88 88),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1286 u90 90),Z5167,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u106 Z2269 106),(R Z5868 u124 124),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u63 Z3137 63),(R (R Z6884 u70 70) u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u76 Z613 76),Z4310,Z7727,(R u76 Z613 76)⟩,⟨Z1528,(R Z5308 u124 124),Z1528,Z1528⟩,⟨(R u104 Z2497 104),Z6139,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3264,(R Z7010 u70 70),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4584 u100 100) u124 124),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1809,(R Z5467 u100 100),Z1809,Z1809⟩,⟨Z2664,(R (R Z6378 u24 24) u88 88),Z2664,Z2664⟩,⟨Z3500,(R (R (R Z7209 u24 24) u82 82) u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z160,Z3761,Z7444,Z160⟩,⟨Z1064,Z5062,Z1064,Z1064⟩,⟨(R u106 Z2166 106),(R Z5741 u124 124),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u113 Z2955 113),(R Z6727 u70 70),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4136 u26 26) u90 90),(R (R (R Z7564 u24 24) u88 88) u118 118),(R u65 Z449 65)⟩,⟨Z1388,Z5193,Z1388,Z1388⟩,⟨Z2343,Z5970,Z2343,Z2343⟩,⟨Z3191,(R (R Z6914 u70 70) u82 82),Z3191,Z3191⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4389 u26 26) u90 90),(R Z7789 u118 118),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5336 u26 26) u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2530 113),(R Z6186 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3300 127),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4700,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1839 u40 40),(R (R Z5520 u26 26) u90 90),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u49 Z2706 49),Z6412,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3560,(R Z7233 u82 82),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3637,(R (R Z7270 u82 82) u118 118),(R u65 Z21 65)⟩,⟨Z951,(R Z4774 u100 100),Z951,Z951⟩,⟨(R u104 (R u102 Z1961 102) 104),(R (R (R Z5546 u26 26) u90 90) u100 100),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z2806,Z6547,Z2806,Z2806⟩⟩,⟨⟨Z258,Z3829,(R (R Z7508 u24 24) u88 88),Z258⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R Z5107 u26 26) u90 90),(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨(R u106 Z2186 106),(R (R Z5781 u100 100) u124 124),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u63 Z3025 63),(R (R Z6793 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4216 u100 100),Z7655,(R u15 Z529 15)⟩,⟨Z1456,(R (R Z5231 u26 26) u90 90),Z1456,Z1456⟩,⟨(R u102 Z2383 102),(R (R (R Z6046 u24 24) u70 70) u88 88),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R Z3229 u118 118),(R (R (R Z6958 u24 24) u70 70) u88 88),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z720,(R (R Z4420 u26 26) u90 90),Z720,Z720⟩,⟨(R Z1657 u88 88),(R Z5377 u100 100),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2550 49),Z6272,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3376,Z7123,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3670,(R (R Z7308 u24 24) u88 88),(R u1 Z39 1)⟩,⟨Z984,(R (R (R Z4816 u26 26) u90 90) u100 100),Z984,Z984⟩,⟨(R u104 (R u102 Z2059 102) 104),(R (R Z5578 u26 26) u90 90),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u127 Z2849 127),Z6607,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3864,(R (R Z7527 u24 24) u88 88),(R u79 Z334 79)⟩,⟨Z1181,Z5143,Z1181,Z1181⟩,⟨Z2237,Z5834,Z2237,Z2237⟩,⟨Z3087,Z6825,Z3087,Z3087⟩⟩,⟨⟨(R u76 Z601 76),(R Z4276 u100 100),(R Z7687 u118 118),(R u76 Z601 76)⟩,⟨Z1499,Z5265,Z1499,Z1499⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6104 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3252 127),(R Z6989 u70 70),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4530,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R (R Z5420 u26 26) u90 90),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u113 Z2624 113),(R (R Z6350 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3458,(R Z7184 u82 82),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3733,Z7350,(R u1 Z104 1)⟩,⟨Z1023,(R Z4865 u100 100),Z1023,Z1023⟩,⟨(R Z2108 u42 42),(R Z5653 u100 100),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u49 Z2920 49),(R Z6684 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R (R Z3994 u26 26) u90 90),(R (R Z7552 u24 24) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1349,Z5179,Z1349,Z1349⟩,⟨Z2295,(R Z5872 u124 124),Z2295,Z2295⟩,⟨(R u127 Z3153 127),(R Z6896 u70 70),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u76 Z617 76),(R (R Z4316 u26 26) u90 90),Z7736,(R u76 Z617 76)⟩,⟨Z1535,Z5314,Z1535,Z1535⟩,⟨(R u49 Z2510 49),Z6151,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3268 63),(R Z7023 u70 70),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4630,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1815 u100 100),Z5484,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2670,(R (R Z6386 u24 24) u88 88),Z2670,Z2670⟩,⟨Z3514,(R (R (R (R Z7213 u24 24) u82 82) u88 88) u118 118),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3765,(R Z7459 u118 118),(R u76 Z178 76)⟩,⟨Z1071,Z5070,Z1071,Z1071⟩,⟨(R u106 Z2170 106),Z5749,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2965,(R Z6748 u82 82),Z2965,Z2965⟩⟩,⟨⟨Z459,Z4158,Z7600,Z459⟩,⟨Z1393,(R Z5198 u100 100),Z1393,Z1393⟩,⟨Z2348,Z5982,Z2348,Z2348⟩,⟨Z3197,(R Z6926 u70 70),Z3197,Z3197⟩⟩,⟨⟨Z669,(R (R Z4400 u26 26) u90 90),Z7809,Z669⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5341,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2534 113),(R Z6204 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3319,(R Z7050 u82 82),Z3319,Z3319⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4710,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1871,(R (R Z5526 u26 26) u90 90),Z1871,Z1871⟩,⟨(R u49 Z2719 49),Z6432,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3589,(R Z7237 u82 82),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3645,(R (R Z7281 u82 82) u118 118),(R u65 Z25 65)⟩,⟨Z964,Z4788,Z964,Z964⟩,⟨(R Z1998 u40 40),(R (R (R Z5550 u26 26) u90 90) u100 100),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u63 Z2815 63),(R Z6564 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z271 u38 38),Z3835,(R (R Z7512 u24 24) u88 88),(R Z271 u38 38)⟩,⟨Z1129,(R (R Z5112 u26 26) u90 90),Z1129,Z1129⟩,⟨Z2191,(R Z5785 u100 100),Z2191,Z2191⟩,⟨(R u127 Z3056 127),(R (R Z6797 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4252,Z7662,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1479,Z5235,Z1479,Z1479⟩,⟨(R u106 Z2387 106),(R Z6056 u70 70),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u63 Z3235 63),(R (R Z6969 u70 70) u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4454,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5381 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2575 113),(R Z6288 u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3393,Z7142,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3684,(R (R Z7314 u24 24) u88 88),(R u1 Z43 1)⟩,⟨(R Z995 u24 24),(R (R Z4823 u26 26) u90 90),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u104 (R u102 Z2070 102) 104),(R (R (R Z5582 u26 26) u90 90) u124 124),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨Z2859,Z6615,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z343 79),Z3875,(R (R Z7531 u24 24) u88 88),(R u79 Z343 79)⟩,⟨(R Z1259 u26 26),(R Z5149 u100 100),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2242,Z5857,Z2242,Z2242⟩,⟨Z3093,Z6830,Z3093,Z3093⟩⟩,⟨⟨(R u76 Z605 76),Z4292,Z7702,(R u76 Z605 76)⟩,⟨Z1504,(R Z5272 u100 100),Z1504,Z1504⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6114 u24 24) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3256 127),(R Z6998 u70 70),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4560 u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1771,(R (R Z5427 u26 26) u90 90),Z1771,Z1771⟩,⟨(R u113 Z2635 113),(R (R Z6362 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3467,(R Z7193 u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3745,(R (R Z7400 u24 24) u88 88),(R u65 Z118 65)⟩,⟨Z1048,(R Z4881 u124 124),Z1048,Z1048⟩,⟨(R u106 Z2115 106),(R Z5711 u100 100),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u49 Z2932 49),(R Z6703 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z423 1),Z4006,(R (R Z7556 u24 24) u88 88),(R u1 Z423 1)⟩,⟨Z1366,Z5184,Z1366,Z1366⟩,⟨Z2317,Z5930,Z2317,Z2317⟩,⟨(R u127 Z3164 127),(R (R Z6904 u70 70) u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4374 u26 26) u90 90),Z7765,(R u15 Z630 15)⟩,⟨Z1542,(R Z5325 u124 124),Z1542,Z1542⟩,⟨(R u49 Z2520 49),(R Z6163 u118 118),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3272 63),(R Z7028 u70 70),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z788 79),Z4646,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1822,(R (R Z5510 u26 26) u90 90),Z1822,Z1822⟩,⟨(R (R Z2694 u100 100) u124 124),(R (R Z6392 u24 24) u88 88),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3525,(R Z7222 u82 82),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z194,Z3774,(R (R Z7495 u24 24) u88 88),Z194⟩,⟨Z1076,(R (R Z5074 u26 26) u90 90),Z1076,Z1076⟩,⟨(R u106 Z2174 106),(R Z5762 u100 100),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R Z2987 u26 26),(R Z6754 u82 82),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4174,Z7624,(R (R Z484 u26 26) u42 42)⟩,⟨Z1403,Z5204,Z1403,Z1403⟩,⟨Z2364,Z6000,Z2364,Z2364⟩,⟨Z3209,(R Z6941 u70 70),Z3209,Z3209⟩⟩,⟨⟨Z686,(R (R Z4406 u26 26) u90 90),Z7834,Z686⟩,⟨Z1606,Z5352,Z1606,Z1606⟩,⟨(R u113 Z2538 113),(R Z6220 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3325,(R (R Z7085 u24 24) u88 88),Z3325,Z3325⟩⟩,⟨⟨Z887,Z4720,Z887,Z887⟩,⟨(R Z1894 u38 38),(R (R (R Z5530 u26 26) u90 90) u124 124),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2744 113),Z6460,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3596,(R Z7252 u82 82),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3617,(R Z7260 u82 82),(R u1 Z5 1)⟩,⟨Z935,(R Z4758 u100 100),Z935,Z935⟩,⟨(R u102 Z1905 102),(R (R Z5537 u26 26) u90 90),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2768,Z6482,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z233 65),Z3814,(R (R Z7500 u24 24) u88 88),(R u65 Z233 65)⟩,⟨Z1085,(R (R Z5088 u26 26) u90 90),Z1085,Z1085⟩,⟨(R u106 Z2179 106),(R Z5774 u100 100),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u106 Z2997 106),(R (R Z6765 u24 24) u88 88),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u76 Z496 76),Z4192,Z7642,(R u76 Z496 76)⟩,⟨(R u76 Z1426 76),(R (R Z5222 u26 26) u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u102 Z2376 102),(R Z6024 u118 118),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3219,(R (R (R Z6950 u24 24) u70 70) u88 88),Z3219,Z3219⟩⟩,⟨⟨Z692,(R (R Z4411 u26 26) u90 90),Z7845,Z692⟩,⟨(R Z1631 u24 24),Z5367,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2543 49),(R (R Z6238 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3353,(R (R Z7091 u24 24) u88 88),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3654,(R Z7287 u82 82),(R u65 Z30 65)⟩,⟨Z970,(R Z4797 u124 124),Z970,Z970⟩,⟨(R u104 Z2006 104),(R (R (R Z5564 u26 26) u90 90) u124 124),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u63 Z2826 63),Z6584,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3849,(R (R Z7519 u24 24) u88 88),(R u15 Z308 15)⟩,⟨Z1168,(R Z5125 u124 124),Z1168,Z1168⟩,⟨Z2212,Z5825,Z2212,Z2212⟩,⟨(R Z3068 u124 124),(R (R Z6803 u24 24) u88 88),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4260 u26 26) u90 90),(R Z7676 u118 118),(R u79 Z556 79)⟩,⟨Z1490,Z5247,Z1490,Z1490⟩,⟨(R u106 (R u102 Z2392 102) 106),(R Z6079 u70 70),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u63 Z3242 63),(R Z6976 u70 70),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z739 15),Z4494,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5410 u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2597 49),Z6312,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3417,Z7167,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3704,(R (R Z7319 u24 24) u88 88),(R u65 Z70 65)⟩,⟨Z1016,(R Z4849 u100 100),Z1016,Z1016⟩,⟨Z2083,(R Z5598 u100 100),Z2083,Z2083⟩,⟨(R (R Z2884 u24 24) u40 40),Z6660,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R Z375 u40 40),Z3883,(R (R Z7538 u24 24) u88 88),(R Z375 u40 40)⟩,⟨(R Z1282 u90 90),(R (R Z5155 u100 100) u124 124),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2264 u12 12) u42 42),(R Z5864 u124 124),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3124,Z6859,Z3124,Z3124⟩⟩,⟨⟨(R u76 Z610 76),Z4304,Z7724,(R u76 Z610 76)⟩,⟨Z1515,(R Z5301 u124 124),Z1515,Z1515⟩,⟨(R Z2478 u40 40),Z6132,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3261 127),(R Z7006 u70 70),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4576 u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1789,Z5458,Z1789,Z1789⟩,⟨Z2654,(R (R Z6370 u24 24) u88 88),Z2654,Z2654⟩,⟨Z3495,(R (R (R Z7205 u24 24) u82 82) u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3758,(R (R Z7408 u24 24) u88 88),(R u65 Z130 65)⟩,⟨Z1058,Z5057,Z1058,Z1058⟩,⟨(R u106 Z2163 106),Z5726,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u113 Z2947 113),(R Z6719 u70 70),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4046,(R (R Z7561 u24 24) u88 88),(R u65 Z441 65)⟩,⟨Z1381,(R Z5190 u124 124),Z1381,Z1381⟩,⟨Z2339,(R Z5962 u82 82),Z2339,Z2339⟩,⟨Z3183,(R (R Z6911 u70 70) u82 82),Z3183,Z3183⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4382 u26 26) u90 90) u100 100),Z7784,(R u79 Z647 79)⟩,⟨Z1550,(R (R Z5332 u26 26) u90 90),Z1550,Z1550⟩,⟨(R u113 Z2527 113),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3294 127),(R Z7033 u70 70),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z794 79),Z4692,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1833,(R (R Z5517 u26 26) u90 90),Z1833,Z1833⟩,⟨(R (R Z2699 u100 100) u124 124),(R (R Z6399 u24 24) u88 88),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,⟨Z3543,(R Z7229 u82 82),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3632,(R Z7266 u82 82),(R u1 Z18 1)⟩,⟨Z948,Z4768,Z948,Z948⟩,⟨Z1923,(R (R Z5541 u26 26) u90 90),Z1923,Z1923⟩,⟨(R Z2777 u38 38),Z6536,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R Z244 u70 70),Z3826,(R (R Z7504 u24 24) u88 88),(R Z244 u70 70)⟩,⟨Z1095,(R (R Z5103 u26 26) u90 90),Z1095,Z1095⟩,⟨(R u106 Z2183 106),(R Z5778 u100 100),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u63 Z3019 63),Z6783,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z512,(R (R Z4200 u26 26) u90 90),Z7649,Z512⟩,⟨Z1447,(R (R Z5227 u26 26) u90 90),Z1447,Z1447⟩,⟨(R u106 Z2380 106),(R Z6040 u70 70),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3226,(R (R (R Z6955 u24 24) u70 70) u88 88),Z3226,Z3226⟩⟩,⟨⟨Z713,(R (R (R Z4415 u26 26) u90 90) u124 124),(R Z7852 u118 118),Z713⟩,⟨(R Z1654 u88 88),Z5372,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2547 49),Z6256,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3372,Z7107,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3665,(R Z7291 u82 82),(R u1 Z36 1)⟩,⟨Z978,(R (R Z4813 u26 26) u90 90),Z978,Z978⟩,⟨Z2015,(R (R (R Z5575 u26 26) u90 90) u124 124),Z2015,Z2015⟩,⟨(R u127 Z2841 127),(R Z6596 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3861,(R (R Z7523 u24 24) u88 88),(R u15 Z320 15)⟩,⟨(R Z1177 u88 88),(R Z5138 u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2223,Z5829,Z2223,Z2223⟩,⟨Z3082,Z6819,Z3082,Z3082⟩⟩,⟨⟨(R u76 Z595 76),Z4268,(R Z7683 u118 118),(R u76 Z595 76)⟩,⟨Z1495,(R Z5258 u100 100),Z1495,Z1495⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6096 u70 70) u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3249 127),(R (R Z6980 u70 70) u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4510,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1735 u38 38),(R Z5415 u124 124),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2621 113),Z6335,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3452,(R Z7177 u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3724,Z7339,(R u1 Z91 1)⟩,⟨(R Z1020 u82 82),(R Z4862 u100 100),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R Z2104 u42 42),(R (R Z5615 u100 100) u124 124),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R (R Z2907 u88 88) u118 118),Z6675,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z3918 u26 26) u90 90),(R (R Z7543 u24 24) u88 88),(R (R Z379 u24 24) u40 40)⟩,⟨Z1287,Z5168,Z1287,Z1287⟩,⟨(R u106 (R u76 Z2272 76) 106),(R Z5869 u124 124),(R u106 (R u76 Z2272 76) 106),(R u106 (R u76 Z2272 76) 106)⟩,⟨(R u63 Z3140 63),(R (R (R Z6887 u24 24) u70 70) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u76 Z614 76),Z4312,Z7729,(R u76 Z614 76)⟩,⟨Z1529,(R Z5310 u124 124),Z1529,Z1529⟩,⟨(R u104 Z2498 104),Z6140,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u63 Z3265 63),(R Z7011 u70 70),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4586 u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1812 u100 100),(R Z5468 u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2665,(R (R Z6380 u24 24) u88 88),Z2665,Z2665⟩,⟨Z3501,(R (R (R Z7210 u24 24) u82 82) u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3762,Z7450,(R Z165 u12 12)⟩,⟨Z1065,(R Z5063 u100 100),Z1065,Z1065⟩,⟨(R u106 Z2167 106),Z5746,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u113 Z2956 113),(R Z6728 u70 70),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4142,(R (R Z7565 u24 24) u88 88),(R u65 Z450 65)⟩,⟨Z1389,(R (R Z5194 u26 26) u90 90),Z1389,Z1389⟩,⟨Z2344,(R (R Z5974 u24 24) u88 88),Z2344,Z2344⟩,⟨Z3194,(R (R (R Z6915 u70 70) u82 82) u118 118),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4390 u26 26) u90 90),Z7793,(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5337 u26 26) u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2531 113),(R Z6196 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R Z3316 u124 124),(R Z7041 u82 82),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4701 u124 124),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1842,(R (R Z5521 u26 26) u90 90),Z1842,Z1842⟩,⟨(R u49 Z2707 49),Z6416,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3572,(R Z7234 u82 82),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3639,(R Z7271 u82 82),(R u65 Z22 65)⟩,⟨Z952,(R Z4782 u124 124),Z952,Z952⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u118 118),(R (R (R Z5547 u26 26) u90 90) u100 100),(R (R u102 (R Z1975 u70 70) 102) u118 118),(R (R u102 (R Z1975 u70 70) 102) u118 118)⟩,⟨(R u63 Z2808 63),Z6548,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z261,Z3830,(R (R Z7509 u24 24) u88 88),Z261⟩,⟨(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118),(R (R Z5109 u26 26) u90 90),(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118),(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118)⟩,⟨(R u106 Z2187 106),(R Z5782 u100 100),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u63 Z3031 63),(R (R Z6794 u24 24) u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4224,Z7656,(R u15 Z531 15)⟩,⟨Z1470,(R (R Z5232 u26 26) u90 90),Z1470,Z1470⟩,⟨Z2384,(R (R (R Z6047 u24 24) u70 70) u88 88),Z2384,Z2384⟩,⟨(R u63 Z3232 63),(R Z6963 u70 70),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z721 u70 70),Z4422,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1659,(R Z5378 u100 100),Z1659,Z1659⟩,⟨(R u49 Z2551 49),Z6276,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3378,Z7129,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3680,(R (R Z7309 u24 24) u88 88),(R u1 Z40 1)⟩,⟨Z985,(R (R Z4820 u26 26) u90 90),Z985,Z985⟩,⟨(R u104 (R u102 Z2060 102) 104),(R (R (R Z5579 u26 26) u90 90) u124 124),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u127 Z2850 127),Z6608,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3866,(R (R Z7528 u24 24) u88 88),(R u79 Z335 79)⟩,⟨Z1235,Z5144,Z1235,Z1235⟩,⟨Z2238,Z5853,Z2238,Z2238⟩,⟨Z3088,Z6826,Z3088,Z3088⟩⟩,⟨⟨(R u76 Z602 76),Z4282,Z7688,(R u76 Z602 76)⟩,⟨Z1500,(R Z5266 u124 124),Z1500,Z1500⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6107,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3253 127),(R (R Z6990 u70 70) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4534,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R (R (R Z5421 u26 26) u90 90) u100 100),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u113 Z2632 113),(R (R Z6352 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3460,(R Z7185 u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3735,Z7389,(R u65 Z115 65)⟩,⟨Z1025,(R (R Z4866 u100 100) u124 124),Z1025,Z1025⟩,⟨(R u106 Z2110 106),Z5662,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u49 Z2921 49),Z6688,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z406,(R (R Z3995 u26 26) u90 90),(R (R Z7553 u24 24) u88 88),Z406⟩,⟨Z1350,(R Z5181 u124 124),Z1350,Z1350⟩,⟨Z2300,Z5874,Z2300,Z2300⟩,⟨(R u127 Z3154 127),(R (R Z6899 u70 70) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z618,(R (R Z4369 u26 26) u90 90),Z7742,Z618⟩,⟨Z1536,Z5316,Z1536,Z1536⟩,⟨(R u49 Z2511 49),Z6152,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3269 63),(R (R Z7025 u70 70) u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4634,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1817,(R Z5486 u124 124),Z1817,Z1817⟩,⟨Z2671,(R (R Z6387 u24 24) u88 88),Z2671,Z2671⟩,⟨Z3517,(R (R (R Z7214 u24 24) u82 82) u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3769,(R Z7481 u118 118),(R u76 Z181 76)⟩,⟨Z1072,(R Z5071 u124 124),Z1072,Z1072⟩,⟨(R u106 Z2171 106),(R Z5750 u124 124),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2966,(R (R (R Z6750 u24 24) u82 82) u88 88),Z2966,Z2966⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4166,Z7608,(R (R Z481 u12 12) u42 42)⟩,⟨Z1394,Z5200,Z1394,Z1394⟩,⟨Z2351,Z5992,Z2351,Z2351⟩,⟨Z3198,(R Z6928 u70 70),Z3198,Z3198⟩⟩,⟨⟨Z671,(R (R Z4402 u26 26) u90 90),(R Z7810 u118 118),Z671⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5344,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2535 113),(R Z6212 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3320,(R (R Z7054 u24 24) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4714 u124 124),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1885,(R (R Z5527 u26 26) u90 90),Z1885,Z1885⟩,⟨(R u113 Z2738 113),(R Z6444 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3591,(R Z7243 u82 82),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3647,(R Z7282 u82 82),(R u65 Z26 65)⟩,⟨Z965,(R Z4789 u100 100),Z965,Z965⟩,⟨(R Z1999 u40 40),(R (R Z5560 u26 26) u90 90),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u63 Z2820 63),Z6568,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R Z272 u38 38),Z3842,(R (R Z7513 u24 24) u88 88),(R Z272 u38 38)⟩,⟨(R Z1150 u24 24),(R (R (R Z5113 u26 26) u90 90) u124 124),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2197,(R (R Z5786 u100 100) u124 124),Z2197,Z2197⟩,⟨(R u127 Z3057 127),(R (R Z6798 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4256,Z7664,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1480,(R Z5237 u100 100),Z1480,Z1480⟩,⟨(R u102 Z2388 102),(R Z6064 u70 70),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3237 63),(R Z6970 u70 70),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4470,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5393,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2593 u82 82) u118 118),Z6292,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3395,(R Z7161 u118 118),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3686,(R (R Z7315 u24 24) u88 88),(R u1 Z44 1)⟩,⟨(R Z996 u24 24),(R (R (R Z4824 u26 26) u90 90) u124 124),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R u104 (R u102 Z2071 102) 104),(R (R Z5583 u26 26) u90 90),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨Z2870,(R Z6624 u118 118),Z2870,Z2870⟩⟩,⟨⟨(R u79 Z344 79),Z3879,(R (R Z7534 u24 24) u88 88),(R u79 Z344 79)⟩,⟨(R Z1260 u26 26),(R Z5151 u100 100),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2247,Z5859,Z2247,Z2247⟩,⟨Z3094,Z6834,Z3094,Z3094⟩⟩,⟨⟨(R u76 Z606 76),Z4294,Z7708,(R u76 Z606 76)⟩,⟨Z1508,(R Z5273 u100 100),Z1508,Z1508⟩,⟨Z2454,(R (R Z6115 u24 24) u88 88),Z2454,Z2454⟩,⟨(R u127 Z3257 127),(R (R Z6999 u70 70) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4565 u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1783,(R (R Z5428 u26 26) u90 90),Z1783,Z1783⟩,⟨(R u113 Z2636 113),(R (R Z6363 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3488,(R Z7197 u82 82),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3746,(R (R Z7401 u24 24) u88 88),(R u65 Z126 65)⟩,⟨Z1051,Z4894,Z1051,Z1051⟩,⟨(R u106 Z2116 106),(R Z5713 u100 100),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z2935,(R Z6712 u118 118),Z2935,Z2935⟩⟩,⟨⟨(R u1 Z426 1),Z4018,(R (R Z7557 u24 24) u88 88),(R u1 Z426 1)⟩,⟨Z1369,(R Z5185 u124 124),Z1369,Z1369⟩,⟨Z2318,Z5934,Z2318,Z2318⟩,⟨(R u127 Z3165 127),(R (R Z6905 u70 70) u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4376 u26 26) u90 90),(R Z7766 u118 118),(R u15 Z631 15)⟩,⟨Z1546,(R (R Z5327 u26 26) u90 90),Z1546,Z1546⟩,⟨(R u49 Z2522 49),(R Z6164 u118 118),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3273 63),(R (R Z7029 u70 70) u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4678,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1826,(R (R (R Z5511 u26 26) u90 90) u100 100),Z1826,Z1826⟩,⟨(R Z2695 u124 124),(R (R (R Z6394 u24 24) u88 88) u118 118),(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3536,(R Z7223 u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3794,(R (R Z7496 u24 24) u88 88),(R u1 Z200 1)⟩,⟨Z1081,Z5075,Z1081,Z1081⟩,⟨(R u106 Z2175 106),(R Z5763 u100 100),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R (R Z2988 u26 26) u42 42),(R Z6755 u82 82),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R (R (R Z485 u12 12) u26 26) u42 42),Z4176,Z7627,(R (R (R Z485 u12 12) u26 26) u42 42)⟩,⟨Z1412,Z5205,Z1412,Z1412⟩,⟨(R (R Z2369 u38 38) u42 42),Z6008,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3210,(R (R (R Z6946 u24 24) u70 70) u88 88),Z3210,Z3210⟩⟩,⟨⟨Z688,(R (R Z4407 u26 26) u90 90),(R Z7835 u118 118),Z688⟩,⟨(R Z1627 u24 24),(R Z5353 u100 100),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2539 113),(R Z6222 u82 82),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3326,(R (R Z7086 u24 24) u88 88),Z3326,Z3326⟩⟩,⟨⟨(R Z888 u26 26),Z4752,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z1896 u38 38),(R (R Z5531 u26 26) u90 90),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2745 113),Z6464,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3613,(R Z7254 u82 82),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3618,(R Z7261 u82 82),(R u1 Z9 1)⟩,⟨Z938,Z4763,Z938,Z938⟩,⟨(R u102 Z1906 102),(R (R Z5538 u26 26) u90 90),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2774 u38 38),(R Z6488 u118 118),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z237 65),Z3816,(R (R Z7501 u24 24) u88 88),(R u65 Z237 65)⟩,⟨Z1086,Z5091,Z1086,Z1086⟩,⟨(R u106 Z2180 106),(R Z5775 u100 100),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u106 Z3008 106),Z6767,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u106 (R u76 Z498 76) 106),(R (R Z4197 u26 26) u90 90),Z7643,(R u106 (R u76 Z498 76) 106)⟩,⟨(R u76 Z1428 76),(R (R Z5223 u26 26) u90 90),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2377,Z6028,Z2377,Z2377⟩,⟨Z3222,(R (R (R Z6951 u24 24) u70 70) u88 88),Z3222,Z3222⟩⟩,⟨⟨Z694,(R (R Z4412 u26 26) u90 90),Z7847,Z694⟩,⟨Z1644,Z5369,Z1644,Z1644⟩,⟨(R u49 Z2544 49),(R (R Z6240 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3355,(R (R Z7092 u24 24) u88 88),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3656,(R (R Z7288 u82 82) u118 118),(R u65 Z31 65)⟩,⟨Z972,Z4798,Z972,Z972⟩,⟨(R u104 Z2007 104),(R (R Z5565 u26 26) u90 90),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z2834 127),Z6587,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3854,(R (R (R Z7520 u24 24) u88 88) u118 118),(R u15 Z309 15)⟩,⟨Z1171,Z5127,Z1171,Z1171⟩,⟨Z2214,(R Z5826 u124 124),Z2214,Z2214⟩,⟨Z3073,(R (R (R Z6804 u24 24) u88 88) u118 118),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z557 79),Z4262,Z7678,(R u79 Z557 79)⟩,⟨Z1491,(R Z5248 u100 100),Z1491,Z1491⟩,⟨(R u106 Z2393 106),(R Z6080 u70 70),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3244 63),(R Z6977 u70 70),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4498,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1712,Z5412,Z1712,Z1712⟩,⟨(R u49 Z2598 49),Z6316,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3418,(R Z7168 u118 118),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3716,Z7332,(R (R Z87 u70 70) u82 82)⟩,⟨(R (R Z1017 u82 82) u88 88),Z4855,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2095,Z5604,Z2095,Z2095⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6667 u118 118),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3885,(R (R Z7540 u24 24) u88 88),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1283 u90 90),(R Z5156 u100 100),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R (R Z2266 u12 12) u42 42),Z5865,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨(R u63 Z3127 63),Z6875,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u76 Z611 76),(R Z4306 u124 124),(R Z7725 u118 118),(R u76 Z611 76)⟩,⟨Z1516,Z5303,Z1516,Z1516⟩,⟨(R Z2479 u40 40),Z6135,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3262 127),(R (R Z7007 u70 70) u118 118),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z758,(R Z4578 u100 100),Z758,Z758⟩,⟨Z1791,(R Z5462 u124 124),Z1791,Z1791⟩,⟨Z2658,(R (R Z6371 u24 24) u88 88),Z2658,Z2658⟩,⟨Z3496,(R (R (R Z7206 u24 24) u82 82) u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z139,Z3759,(R (R (R Z7409 u24 24) u88 88) u118 118),Z139⟩,⟨Z1059,(R (R Z5059 u26 26) u90 90),Z1059,Z1059⟩,⟨(R u106 Z2164 106),Z5727,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u113 Z2952 113),(R Z6721 u70 70),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4126,(R (R (R Z7562 u24 24) u88 88) u118 118),(R u65 Z446 65)⟩,⟨Z1382,Z5191,Z1382,Z1382⟩,⟨Z2341,(R Z5964 u82 82),Z2341,Z2341⟩,⟨Z3185,(R (R Z6912 u70 70) u82 82),Z3185,Z3185⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4383 u26 26) u90 90) u100 100),Z7787,(R u79 Z648 79)⟩,⟨(R Z1551 u90 90),(R (R Z5334 u26 26) u90 90),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2528 113),(R (R (R Z6180 u24 24) u82 82) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3298 127),(R Z7035 u70 70),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z811,Z4694,Z811,Z811⟩,⟨Z1834,(R (R Z5518 u26 26) u90 90),Z1834,Z1834⟩,⟨Z2700,(R (R Z6400 u24 24) u88 88),Z2700,Z2700⟩,⟨Z3553,(R Z7230 u82 82),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,(R Z7267 u82 82),(R u65 Z19 65)⟩,⟨Z949,(R (R Z4770 u26 26) u90 90),Z949,Z949⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R (R Z5543 u26 26) u90 90) u100 100),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R Z2778 u38 38),Z6539,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z249,Z3827,(R (R Z7506 u24 24) u88 88),Z249⟩,⟨Z1096,(R (R Z5104 u26 26) u90 90),Z1096,Z1096⟩,⟨(R u106 Z2184 106),(R Z5779 u100 100),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u63 Z3023 63),Z6784,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4202,(R Z7650 u118 118),(R u15 Z524 15)⟩,⟨Z1452,(R (R Z5229 u26 26) u90 90),Z1452,Z1452⟩,⟨(R u106 Z2381 106),(R Z6042 u70 70),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R Z3227 u118 118),(R (R (R Z6956 u24 24) u70 70) u88 88),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R Z718 u70 70),(R (R (R Z4416 u26 26) u90 90) u124 124),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1655,(R Z5374 u100 100),Z1655,Z1655⟩,⟨(R u49 Z2548 49),Z6260,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3373,Z7114,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3666,(R (R Z7293 u24 24) u88 88),(R u1 Z37 1)⟩,⟨Z979,(R (R Z4814 u26 26) u90 90),Z979,Z979⟩,⟨Z2029,(R (R Z5576 u26 26) u90 90),Z2029,Z2029⟩,⟨(R u127 Z2846 127),Z6598,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3862,(R (R Z7525 u24 24) u88 88),(R u79 Z328 79)⟩,⟨(R Z1179 u88 88),Z5140,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2229,Z5831,Z2229,Z2229⟩,⟨Z3085,Z6820,Z3085,Z3085⟩⟩,⟨⟨(R u76 Z599 76),Z4270,Z7684,(R u76 Z599 76)⟩,⟨Z1496,Z5262,Z1496,Z1496⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6100 u70 70),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3250 127),(R Z6981 u70 70),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4514 u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1736 u42 42),(R Z5417 u124 124),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2622 113),(R Z6344 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3455,(R Z7180 u82 82),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3725,Z7340,(R u1 Z92 1)⟩,⟨(R Z1021 u88 88),(R Z4863 u100 100),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R Z2105 u42 42),Z5640,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2912,Z6676,Z2912,Z2912⟩⟩,⟨⟨(R u104 Z386 104),Z3978,(R (R (R Z7544 u24 24) u88 88) u118 118),(R u104 Z386 104)⟩,⟨Z1341,Z5171,Z1341,Z1341⟩,⟨(R u76 Z2275 76),Z5870,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u127 Z3151 127),(R Z6889 u70 70),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u76 Z615 76),(R (R Z4314 u26 26) u90 90),(R Z7730 u118 118),(R u76 Z615 76)⟩,⟨Z1530,(R Z5312 u124 124),Z1530,Z1530⟩,⟨Z2503,Z6147,Z2503,Z2503⟩,⟨(R u63 Z3266 63),(R (R Z7014 u70 70) u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4588 u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1813 u100 100),(R Z5469 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2666,(R (R Z6382 u24 24) u88 88),Z2666,Z2666⟩,⟨Z3505,(R (R (R Z7211 u24 24) u82 82) u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3763,(R Z7451 u118 118),(R u76 Z172 76)⟩,⟨Z1069,Z5068,Z1069,Z1069⟩,⟨(R u106 Z2168 106),Z5747,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u113 Z2958 113),(R Z6731 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4146,(R (R (R Z7566 u24 24) u88 88) u118 118),(R u65 Z452 65)⟩,⟨Z1390,Z5195,Z1390,Z1390⟩,⟨Z2345,(R (R Z5976 u24 24) u88 88),Z2345,Z2345⟩,⟨Z3195,(R (R Z6916 u70 70) u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4391 u26 26) u90 90),Z7795,(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5338 u26 26) u90 90) u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2532 113),(R Z6200 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3317,(R Z7047 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4706,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1843 u40 40),(R (R (R Z5522 u26 26) u90 90) u100 100),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u49 Z2712 49),Z6420,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3575,(R Z7235 u82 82),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,(R Z7278 u82 82),(R u65 Z23 65)⟩,⟨Z953,(R (R Z4785 u26 26) u90 90),Z953,Z953⟩,⟨Z1977,(R (R (R Z5548 u26 26) u90 90) u100 100),Z1977,Z1977⟩,⟨(R u63 Z2811 63),Z6552,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z268,Z3831,(R (R (R Z7510 u24 24) u88 88) u118 118),Z268⟩,⟨(R (R (R Z1126 u70 70) u88 88) u118 118),(R (R Z5110 u26 26) u90 90),(R (R (R Z1126 u70 70) u88 88) u118 118),(R (R (R Z1126 u70 70) u88 88) u118 118)⟩,⟨(R u106 Z2188 106),(R Z5783 u100 100),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u63 Z3036 63),(R (R Z6795 u24 24) u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4238,Z7657,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1471,(R (R (R Z5233 u26 26) u90 90) u124 124),Z1471,Z1471⟩,⟨(R u106 (R u102 Z2385 102) 106),(R (R (R Z6048 u24 24) u70 70) u88 88),(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨(R u63 Z3233 63),(R Z6967 u70 70),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z722 u70 70),Z4426,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5379 u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2569 113),Z6280,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3380,(R Z7135 u118 118),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3682,(R (R Z7310 u24 24) u88 88),(R u1 Z41 1)⟩,⟨Z986,(R (R Z4821 u26 26) u90 90),Z986,Z986⟩,⟨(R u104 Z2064 104),(R (R Z5580 u26 26) u90 90),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z2852 127),Z6611,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3868,(R (R (R Z7529 u24 24) u88 88) u118 118),(R u79 Z340 79)⟩,⟨Z1248,(R Z5146 u124 124),Z1248,Z1248⟩,⟨Z2240,(R Z5855 u124 124),Z2240,Z2240⟩,⟨Z3091,(R Z6827 u118 118),Z3091,Z3091⟩⟩,⟨⟨(R u76 Z603 76),Z4284,Z7694,(R u76 Z603 76)⟩,⟨Z1502,Z5267,Z1502,Z1502⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6108,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3254 127),(R Z6992 u70 70),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4538,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1765,(R (R Z5423 u26 26) u90 90),Z1765,Z1765⟩,⟨(R u113 Z2633 113),(R (R Z6354 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3463,(R (R Z7186 u82 82) u118 118),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3739,(R Z7395 u118 118),(R u65 Z116 65)⟩,⟨Z1038,(R Z4867 u100 100),Z1038,Z1038⟩,⟨(R u106 Z2112 106),Z5681,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u49 Z2926 49),(R Z6695 u118 118),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z3996 u26 26) u90 90),(R (R Z7554 u24 24) u88 88),(R u1 Z414 1)⟩,⟨Z1351,Z5182,Z1351,Z1351⟩,⟨Z2303,Z5882,Z2303,Z2303⟩,⟨(R u127 Z3162 127),(R (R Z6901 u70 70) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4371 u26 26) u90 90),Z7747,(R u15 Z621 15)⟩,⟨Z1540,(R Z5317 u100 100),Z1540,Z1540⟩,⟨(R u49 Z2514 49),Z6156,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3270 63),(R Z7026 u70 70),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z786 79),Z4636,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1820,(R Z5504 u124 124),Z1820,Z1820⟩,⟨Z2680,(R (R Z6388 u24 24) u88 88),Z2680,Z2680⟩,⟨Z3521,(R Z7219 u82 82),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3771,(R (R Z7489 u24 24) u88 88),(R u76 Z184 76)⟩,⟨Z1074,Z5072,Z1074,Z1074⟩,⟨(R u106 Z2172 106),Z5751,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z2976,(R Z6752 u82 82),Z2976,Z2976⟩⟩,⟨⟨(R (R (R Z482 u12 12) u26 26) u42 42),Z4170,Z7618,(R (R (R Z482 u12 12) u26 26) u42 42)⟩,⟨Z1399,Z5202,Z1399,Z1399⟩,⟨Z2352,Z5994,Z2352,Z2352⟩,⟨Z3200,(R Z6931 u70 70),Z3200,Z3200⟩⟩,⟨⟨Z678,(R (R Z4404 u26 26) u90 90),Z7812,Z678⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5348,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2536 113),(R Z6216 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3323,(R (R Z7083 u24 24) u88 88),Z3323,Z3323⟩⟩,⟨⟨(R Z885 u26 26),(R Z4716 u124 124),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1892 u38 38),(R (R Z5528 u26 26) u90 90),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2739 113),Z6448,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3594,(R Z7245 u82 82),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3649,(R Z7283 u82 82),(R u65 Z27 65)⟩,⟨Z966,Z4793,Z966,Z966⟩,⟨(R Z2001 u40 40),(R (R Z5561 u26 26) u90 90),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2821 63),Z6572,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R Z273 u38 38),Z3845,(R (R Z7514 u24 24) u88 88),(R Z273 u38 38)⟩,⟨(R Z1153 u24 24),(R (R Z5114 u26 26) u90 90),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2198,(R (R Z5788 u100 100) u124 124),Z2198,Z2198⟩,⟨(R u127 Z3061 127),(R (R Z6800 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4257 u26 26) u90 90),(R Z7665 u118 118),(R u79 Z550 79)⟩,⟨Z1481,Z5241,Z1481,Z1481⟩,⟨(R u102 Z2389 102),(R Z6068 u70 70),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3238 63),(R Z6971 u70 70),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4474 u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5395 u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2594,(R (R Z6294 u24 24) u88 88),Z2594,Z2594⟩,⟨Z3397,Z7163,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3697,(R (R Z7316 u24 24) u88 88),(R u1 Z45 1)⟩,⟨Z1004,(R (R Z4825 u26 26) u90 90),Z1004,Z1004⟩,⟨(R u104 (R u102 Z2072 102) 104),(R (R (R Z5584 u26 26) u90 90) u124 124),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R Z2880 u40 40),Z6628,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u79 Z346 79),Z3880,(R (R Z7535 u24 24) u88 88),(R u79 Z346 79)⟩,⟨Z1273,(R Z5152 u100 100),Z1273,Z1273⟩,⟨Z2248,(R Z5860 u124 124),Z2248,Z2248⟩,⟨Z3095,Z6836,Z3095,Z3095⟩⟩,⟨⟨(R u76 Z607 76),Z4296,Z7709,(R u76 Z607 76)⟩,⟨Z1509,(R (R Z5275 u100 100) u124 124),Z1509,Z1509⟩,⟨Z2470,(R (R Z6116 u24 24) u88 88),Z2470,Z2470⟩,⟨(R u127 Z3258 127),(R Z7003 u70 70),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4566 u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1786,(R (R (R Z5429 u26 26) u90 90) u124 124),Z1786,Z1786⟩,⟨Z2645,(R (R Z6364 u24 24) u88 88),Z2645,Z2645⟩,⟨Z3489,(R (R (R Z7202 u24 24) u82 82) u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3747,(R (R Z7402 u24 24) u88 88),(R u65 Z127 65)⟩,⟨Z1052,Z4897,Z1052,Z1052⟩,⟨(R u106 Z2119 106),(R Z5714 u100 100),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u113 Z2940 113),(R Z6713 u70 70),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4026,(R (R Z7558 u24 24) u88 88),(R u65 Z434 65)⟩,⟨Z1371,Z5187,Z1371,Z1371⟩,⟨Z2319,(R Z5956 u70 70),Z2319,Z2319⟩,⟨(R u127 Z3166 127),(R (R Z6907 u70 70) u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4378 u26 26) u90 90),Z7767,(R u15 Z634 15)⟩,⟨(R Z1547 u90 90),(R (R Z5328 u26 26) u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u49 Z2524 49),Z6168,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3274 63),(R Z7030 u70 70),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4680,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1827,(R (R Z5513 u26 26) u90 90),Z1827,Z1827⟩,⟨(R Z2696 u100 100),(R (R (R Z6395 u24 24) u88 88) u118 118),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3538,(R (R Z7225 u82 82) u118 118),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3799,(R (R Z7497 u24 24) u88 88),(R u1 Z201 1)⟩,⟨Z1082,(R Z5078 u100 100),Z1082,Z1082⟩,⟨(R u106 Z2176 106),(R Z5764 u100 100),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z6759 u82 82),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u76 Z486 76),Z4186,Z7638,(R u76 Z486 76)⟩,⟨(R (R Z1418 u12 12) u26 26),(R Z5206 u124 124),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨(R (R Z2370 u38 38) u42 42),Z6012,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3213,(R (R (R Z6947 u24 24) u70 70) u88 88),Z3213,Z3213⟩⟩,⟨⟨Z689,(R (R Z4408 u26 26) u90 90),Z7837,Z689⟩,⟨(R Z1628 u24 24),Z5362,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2540 113),(R (R Z6228 u82 82) u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3327,(R (R Z7087 u24 24) u88 88),Z3327,Z3327⟩⟩,⟨⟨(R Z889 u26 26),(R (R Z4754 u26 26) u90 90),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u102 Z1899 102),(R (R (R Z5532 u26 26) u90 90) u100 100),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2750 u118 118),Z6472,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3614,(R (R Z7255 u82 82) u118 118),Z3614,Z3614⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35861 ok35861)
