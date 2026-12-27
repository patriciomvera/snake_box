import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s13854 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8117396146029278461990) (lf 57349) (lf 57349)) (lf 1941725) (lf 14020102025499227619420) (lf 14630469704)) (node (node (lf 1224996691971784712) (lf 9002956971651933814852) (lf 1224996691971784712) (lf 1224996691971784712)) (lf 2040025) (lf 3260709) (lf 129749620613140)) (node (lf 1466531) (lf 16443613413) (lf 3178861) (lf 76974940848136)) (node (lf 16711622839) (lf 66528305913909) (lf 117660831105096) (lf 13153894420))) (node (node (node (lf 7158066364012550996100) (lf 7305793456577180106802) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 8929206034056095482002) (lf 2105591) (lf 98961684168756)) (node (node (lf 83418980840616371454885892) (lf 8560280157574954451026) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 68725718556701) (lf 3506497) (lf 990885382885965866)) (node (lf 1941675) (lf 66528037642343) (lf 3449251) (lf 120955406614536)) (node (lf 565315) (lf 2023543) (lf 117660831318102) (lf 972892974139195412))) (node (node (node (lf 2617319431) (lf 8560280143281303289912) (lf 2617319431) (lf 2617319431)) (lf 64327403610133) (lf 3187075) (lf 138546787287118)) (node (lf 118759605059720) (lf 17181671640) (lf 3260747) (lf 14496292952)) (node (lf 1482805) (lf 1639371844329750628) (lf 117660831105040) (lf 6789203536828359393292)) (node (lf 47834058006599) (lf 66528305946681) (lf 136349911810076) (lf 909828284765110308))) (node (node (node (lf 5033271307) (lf 120960372670546) (lf 5033271307) (lf 5033271307)) (lf 972895731106496662) (lf 3375377) (lf 882782499154460684)) (node (lf 221207) (lf 1990851) (lf 3490139) (lf 972888576562495562)) (node (lf 1499191) (lf 7852679219) (lf 1597524) (lf 8117513225325939146764)) (node (lf 48933166948361) (lf 8389615707) (lf 117659958689846) (lf 1044942872669356068)))) (node (node (node (node (lf 155655) (lf 118758396592166) (lf 155655) (lf 155655)) (lf 12322920488879339913230) (lf 139104664527069) (lf 688206)) (node (node (lf 5570207763) (lf 8560280149878373056580) (lf 5570207763) (lf 5570207763)) (lf 138003542139091) (lf 3309867) (lf 115455096930340)) (node (lf 10773348927598900822020) (lf 7047274567) (lf 3375473) (lf 882780298318872584)) (node (lf 11585104751532957843482) (lf 112434676543674628493180980) (lf 138551552344136) (lf 14496235540))) (node (node (node (lf 4630585349) (lf 9002983983354093436978) (lf 4630585349) (lf 4630585349)) (lf 48933972369429) (lf 2023663) (lf 98963563380788)) (node (node (lf 1237127) (lf 9003056064037875679324) (lf 1237127) (lf 1237127)) (lf 1810651) (lf 3195205) (lf 882806688410271800)) (node (lf 1400975) (lf 136355080093924) (lf 3219847) (lf 7969876220142187741192)) (node (lf 1614019) (lf 16712130803) (lf 138551552344176) (lf 1098997064119549972))) (node (node (node (lf 10134560903) (lf 115461874925636) (lf 10134560903) (lf 10134560903)) (lf 64327135043605) (lf 3285391) (lf 828737104602660872)) (node (lf 6107389979) (lf 942183) (lf 3490127) (lf 909834883244310596)) (node (lf 29140480991253) (lf 16980484325) (lf 107212853329948) (lf 8117396131735627300876)) (node (lf 98531217821735768159698950) (lf 113643749955258445145505848) (lf 1134992876326420508) (lf 1062950674377408548))) (node (node (node (lf 13624369291) (lf 127557845188696) (lf 13624369291) (lf 13624369291)) (lf 1777753) (lf 3277077) (lf 6375637012)) (node (lf 1269903) (lf 7852597349) (lf 3277149) (lf 972892974609006674)) (node (lf 101717107859607) (lf 16443662547) (lf 16644333688) (lf 108856349065236)) (node (lf 12175256455500754599946) (lf 8255135803) (lf 12483166266) (lf 1044943972181000228)))) (node (node (node (node (lf 1204357) (lf 134151559610406) (lf 1204357) (lf 1204357)) (lf 102157552558725185994768402) (lf 1153060609606910172) (lf 16643981396)) (node (node (lf 12013756563) (lf 9003074065242245660740) (lf 12013756563) (lf 12013756563)) (lf 990912328639266970) (lf 3277113) (lf 129749620613156)) (node (lf 10847144912192639614982) (lf 16577798375) (lf 3506545) (lf 882780298319003656)) (node (lf 137451504222362) (lf 139104933028069) (lf 13087146062) (lf 16375513108))) (node (node (node (lf 2483200005) (lf 120958627840056) (lf 2483200005) (lf 2483200005)) (lf 64327135158341) (lf 8658067521) (lf 5637783624)) (node (lf 14429642899) (lf 2072797) (lf 3342661) (lf 972878680957845560)) (node (lf 92487031301390908245950482) (lf 16644907236) (lf 3539325) (lf 76968230027276)) (node (lf 1613893) (lf 16577880279) (lf 688144) (lf 828753594659684388))) (node (node (node (lf 13355835527) (lf 134153572876356) (lf 13355835527) (lf 13355835527)) (lf 48934106587159) (lf 3211529) (lf 909801897895477256)) (node (lf 8043618171440365453450) (lf 1925349) (lf 3424599) (lf 1044942872669577284)) (node (lf 64325255864357) (lf 62129856946281) (lf 107212853608476) (lf 108861046964236)) (node (lf 1035945575395639430) (lf 136905641107641) (lf 12080185396) (lf 14093533220))) (node (node (node (lf 15944059559947) (lf 134155183489116) (lf 15944059559947) (lf 15944059559947)) (lf 66526426865737) (lf 3522845) (lf 778260)) (node (lf 4362346525) (lf 7315693637) (lf 3514795) (lf 990910671653404760)) (node (lf 1107986125593821334) (lf 16846315731) (lf 107214598111286) (lf 11140382740)) (node (lf 1053962173196812426) (lf 16980598971) (lf 14362001472) (lf 1044953867785797668)))) (node (node (node (node (lf 1204359) (lf 118759201898546) (lf 1204359) (lf 1204359)) (lf 1089990970954113218) (lf 1007735) (lf 16643981424)) (node (node (lf 10182836931262867980292) (lf 8560262136579375169606) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1810525) (lf 3375425) (lf 990883183862710310)) (node (lf 1532075) (lf 16577781959) (lf 3342709) (lf 107761266884616)) (node (lf 516151) (lf 1135043461982863540) (lf 13087146068) (lf 1044942872669356052))) (node (node (node (lf 13221568645) (lf 8117477220718175928376) (lf 13221568645) (lf 13221568645)) (lf 64327672078421) (lf 17249050873) (lf 1135043453861691464)) (node (lf 14564139145) (lf 778319) (lf 3260743) (lf 1062950674377728056)) (node (lf 8929061901273753084066) (lf 16040960235) (lf 3506559) (lf 9395535884)) (node (lf 97926681115941660810297348) (lf 16577650871) (lf 10469507100) (lf 891810587452260388))) (node (node (node (lf 1122313) (lf 127556637229126) (lf 1122313) (lf 1122313)) (lf 119311441748167) (lf 3244301) (lf 1062924286098661384)) (node (lf 10478164982626875817996) (lf 1990887) (lf 3277145) (lf 990900776048754758)) (node (lf 12349513906) (lf 1657395039200706664) (lf 589891) (lf 120955675049996)) (node (lf 57730333745223) (lf 9445854497302812229816) (lf 136351522422836) (lf 15838576676))) (node (node (node (lf 1286285) (lf 7969885260326791331908) (lf 1286285) (lf 1286285)) (lf 1549304248486494280) (lf 3522847) (lf 115455096930324)) (node (lf 352291) (lf 6778560549) (lf 3309923) (lf 1062970465587028060)) (node (lf 66524816023605) (lf 68727329415253) (lf 963877535123947578) (lf 972875381952888852)) (node (lf 1663117) (lf 2072701) (lf 16912449600) (lf 1099008059235991588))))) (node (node (node (node (node (lf 90117) (lf 107763280150566) (lf 90117) (lf 90117)) (lf 1810573) (lf 139105067245805) (lf 917576)) (node (node (lf 1224996691971768328) (lf 8117540277710028996676) (lf 1224996691971768328) (lf 1224996691971768328)) (lf 1794139) (lf 3309861) (lf 107758515421220)) (node (lf 1315079680977813508) (lf 15906676933) (lf 3244397) (lf 74769206771720)) (node (lf 16711622837) (lf 68727329169461) (lf 119859854393416) (lf 13288128532))) (node (node (node (lf 872488965) (lf 7748515314347014651954) (lf 872488965) (lf 872488965)) (lf 51133264076883) (lf 2105583) (lf 98961684234292)) (node (node (lf 10182981059645553156100) (lf 9003002015344788996178) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 1567320846287716436) (lf 3522881) (lf 882803389875388466)) (node (lf 1941645) (lf 66528037642313) (lf 3506553) (lf 127552476479496)) (node (lf 581699) (lf 8121147479) (lf 1135024766928781398) (lf 990907372917112852))) (node (node (node (lf 4764803079) (lf 8707854095871248138296) (lf 4764803079) (lf 4764803079)) (lf 64327672045637) (lf 3195139) (lf 119854284357710)) (node (lf 14497022088) (lf 843877) (lf 3342667) (lf 14764728412)) (node (lf 31339638579237) (lf 1639378441399517284) (lf 13087506460) (lf 97865930522636)) (node (lf 98531217821735768226848834) (lf 66527500640313) (lf 85766739329052) (lf 945857082320945188))) (node (node (node (lf 5033517067) (lf 127557442535506) (lf 5033517067) (lf 5033517067)) (lf 1108004270019068054) (lf 3490065) (lf 909804096918732812)) (node (lf 188431) (lf 8929278100447367282850) (lf 3539291) (lf 990902975072010314)) (node (lf 31339772796967) (lf 7718199347) (lf 14362632278) (lf 101158828146708)) (node (lf 57729259970569) (lf 8389615675) (lf 12214730806) (lf 1062957271447273508)))) (node (node (node (node (lf 155659) (lf 120957419880486) (lf 155659) (lf 155659)) (lf 1728595) (lf 9445872513900345131228) (lf 917582)) (node (node (lf 5570453523) (lf 9003002007648207601732) (lf 5570453523) (lf 5570453523)) (lf 121510733439131) (lf 3162419) (lf 118753631862820)) (node (lf 10773348927598900822020) (lf 7047274535) (lf 3441009) (lf 1098953083653881864)) (node (lf 102816351084699) (lf 112434676557187076642734132) (lf 13086916686) (lf 14764703764))) (node (node (node (lf 1409392645) (lf 9003056040948131495986) (lf 1409392645) (lf 1409392645)) (lf 51132995625029) (lf 140754267586798) (lf 1135006070466052148)) (node (node (lf 1499287) (lf 9003074085033454960744) (lf 1499287) (lf 1499287)) (lf 16980353243) (lf 3227973) (lf 891813887665029176)) (node (lf 11476983951) (lf 15638249700) (lf 3375485) (lf 7969885227341442498568)) (node (lf 1630403) (lf 16712130791) (lf 12080021520) (lf 1044956066809085972))) (node (node (node (lf 11208302727) (lf 118760409858116) (lf 11208302727) (lf 11208302727)) (lf 1761367) (lf 3293443) (lf 9127583752)) (node (lf 14698127515) (lf 942187) (lf 3162451) (lf 945863680263340100)) (node (lf 64324987412517) (lf 1941733) (lf 107212853379100) (lf 8560117989505461846028)) (node (lf 126458200121538) (lf 141303956283625) (lf 85767544750108) (lf 13153894436))) (node (node (node (lf 13624500363) (lf 134154915053656) (lf 13624500363) (lf 13624500363)) (lf 48934106603593) (lf 3293461) (lf 91265840758804)) (node (lf 1237135) (lf 7047258181) (lf 3293533) (lf 990907373118521426)) (node (lf 828762948696850582) (lf 16443662515) (lf 16644595832) (lf 118753161674772)) (node (lf 12175328513094792527882) (lf 16980599027) (lf 589888) (lf 1098987168514752548)))) (node (node (node (node (lf 1335429) (lf 107763548586026) (lf 1335429) (lf 1335429)) (lf 102158438020455122562727954) (lf 1139548161054703836) (lf 16912449620)) (node (node (lf 14161240211) (lf 7969939304621831503942) (lf 14161240211) (lf 14161240211)) (lf 1126020867820241050) (lf 3391803) (lf 882796792805621798)) (node (lf 1035927981061849222) (lf 15638257863) (lf 3539313) (lf 1098953083654012936)) (node (lf 1126002723126591642) (lf 136905641205941) (lf 138551552344142) (lf 945863679390810132))) (node (node (node (lf 4630683653) (lf 127555697705016) (lf 4630683653) (lf 4630683653)) (lf 46734814781461) (lf 8658034801) (lf 117653516173384)) (node (lf 14429642887) (lf 1810589) (lf 3162439) (lf 990893079265796152)) (node (lf 102816619602099) (lf 7315742795) (lf 3359103) (lf 9395404812)) (node (lf 11953940565910847266882) (lf 16577880247) (lf 917520) (lf 11140382756))) (node (node (node (lf 11208417415) (lf 115462009143366) (lf 11208417415) (lf 11208417415)) (lf 48934106488855) (lf 3293449) (lf 972852292678778888)) (node (lf 18143888187405) (lf 1990885) (lf 3490135) (lf 1062957271447494724)) (node (lf 64325255864341) (lf 70926084186217) (lf 12080144436) (lf 111060070252556)) (node (lf 48933166964805) (lf 136904835801273) (lf 12080234548) (lf 14496235556))) (node (node (node (lf 1206973497100812292) (lf 129757942218856) (lf 1206973497100812292) (lf 1206973497100812292)) (lf 12691900403601495457864) (lf 3408159) (lf 107758515421204)) (node (lf 4362346513) (lf 7315693605) (lf 3162467) (lf 1044953867785855064)) (node (lf 1515577) (lf 16846315699) (lf 107214598209590) (lf 11945787412)) (node (lf 1663173) (lf 16846315707) (lf 14630469696) (lf 1098997064119549988)))) (node (node (node (node (lf 1335431) (lf 120958225186866) (lf 1335431) (lf 1335431)) (lf 981902380672499858) (lf 909407) (lf 16912449648)) (node (node (lf 10182981046450943836164) (lf 8560280150977884684358) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 68725718605909) (lf 3408193) (lf 1044926379995160614)) (node (lf 1925291) (lf 15503777959) (lf 3252619) (lf 108860778528776)) (node (lf 1441222253865320504) (lf 1117027414004498612) (lf 136352529055828) (lf 1098986069003108372))) (node (node (node (lf 13221601413) (lf 8707773031077955321912) (lf 13221601413) (lf 13221601413)) (lf 51133264076821) (lf 2105597) (lf 117653516222542)) (node (lf 12349259912) (lf 1810649) (lf 3162443) (lf 13154115652)) (node (lf 8929043885775664726162) (lf 16846266603) (lf 3539327) (lf 882782497342259212)) (node (lf 11953940565910645915652) (lf 2039929) (lf 10469572636) (lf 972875381952888868))) (node (node (node (lf 1188989884648439812) (lf 127556905664586) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 119311441649815) (lf 3260685) (lf 76972189450252)) (node (lf 120956816408716) (lf 1892547) (lf 3342681) (lf 1044943972181205062)) (node (lf 134152768102578) (lf 1990771) (lf 1597512) (lf 127552744914956)) (node (lf 48933166964745) (lf 9187586568371679461560) (lf 12214337590) (lf 16375513124))) (node (node (node (lf 5301739535) (lf 8560181070686570725444) (lf 5301739535) (lf 5301739535)) (lf 16711885015) (lf 3178789) (lf 118753631862804)) (node (lf 417827) (lf 15906709733) (lf 3342691) (lf 1062977062656868447)) (node (lf 1405189058262908980) (lf 68727597867109) (lf 1135014320964337722) (lf 1044932977064558612)) (node (lf 1810629) (lf 68727732084845) (lf 639048) (lf 97867675353126))))) (node (node (node (node (node (lf 155653) (lf 108862791794726) (lf 155653) (lf 155653)) (lf 1941645) (lf 139105067245789) (lf 16643981384)) (node (node (lf 1204243) (lf 8560262135479863541828) (lf 1204243) (lf 1204243)) (lf 51133398278219) (lf 3326245) (lf 108858027065380)) (node (lf 1315106070263537698) (lf 16443547845) (lf 3260781) (lf 801715503818244104)) (node (lf 136351858475188) (lf 112434676557187077582258228) (lf 13087146056) (lf 13556596756))) (node (node (node (lf 1409359877) (lf 9002893911361545863218) (lf 1409359877) (lf 1409359877)) (lf 48933972369477) (lf 2056439) (lf 98961684283444)) (node (node (lf 5838921751) (lf 9003056058540317540434) (lf 5838921751) (lf 5838921751)) (lf 1567303803656110108) (lf 3547567) (lf 972875382422962226)) (node (lf 15839084684) (lf 13282196222757368004680) (lf 3539321) (lf 129751499767816)) (node (lf 614467) (lf 8121147447) (lf 119859854573658) (lf 1098993765584617492))) (node (node (node (lf 4765048839) (lf 108864805060676) (lf 4765048839) (lf 4765048839)) (lf 51132995510293) (lf 3219847) (lf 74773166194696)) (node (lf 3959660571) (lf 876645) (lf 3359055) (lf 15838576735)) (node (lf 31339638579221) (lf 16980484331) (lf 878304192388087836) (lf 101164465455116)) (node (lf 98530627489893313900199942) (lf 113643749955258445950943320) (lf 85767142047772) (lf 990893079265738788))) (node (node (node (lf 9597722763) (lf 134154512400466) (lf 9597722763) (lf 9597722763)) (lf 1108004270018969750) (lf 3522833) (lf 990868890211549196)) (node (lf 86441664369572614215221262) (lf 1876069) (lf 3178845) (lf 1044946171204460618)) (node (lf 93696104730989123407855638) (lf 16577896691) (lf 14362894422) (lf 294932)) (node (lf 57730333745161) (lf 8255332411) (lf 12482773050) (lf 1098986069003108388)))) (node (node (node (node (lf 77978150488493595035746308) (lf 127554489745446) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 50033618231379) (lf 1153060609606975724) (lf 16643981390)) (node (node (lf 12013723795) (lf 8707908145663846449220) (lf 12013723795) (lf 12013723795)) (lf 120410684874907) (lf 3309875) (lf 120952655151140)) (node (lf 1324114369164140578) (lf 6912794663) (lf 3457393) (lf 801715503818375176)) (node (lf 137451504287914) (lf 139104933028083) (lf 117660831105102) (lf 15570108436))) (node (node (node (lf 2483134469) (lf 107764488110136) (lf 2483134469) (lf 2483134469)) (lf 64327672045651) (lf 8658067577) (lf 5637783616)) (node (lf 1761431) (lf 14832853149) (lf 3260741) (lf 909828286174543928)) (node (lf 130853293572238) (lf 136355080093924) (lf 3391869) (lf 8560262102494514708488)) (node (lf 1663171) (lf 16712130775) (lf 524304) (lf 1098999263142838292))) (node (node (node (lf 13355786375) (lf 120959433146436) (lf 13355786375) (lf 13355786375)) (lf 48934106587207) (lf 3318163) (lf 882780300131205128)) (node (lf 14698111123) (lf 106994141370981130044981282) (lf 3227987) (lf 972885278027612228)) (node (lf 64324987412501) (lf 2072813) (lf 963877533110681628) (lf 8707691942095406694412)) (node (lf 117661100425350) (lf 136905641238745) (lf 1134992876326518812) (lf 13288128548))) (node (node (node (lf 7453250302387237781643) (lf 127558113624156) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 66526426882133) (lf 3326229) (lf 97862910623764)) (node (lf 10335993998) (lf 7047258149) (lf 3342685) (lf 1044950569250971730)) (node (lf 1107986675685277846) (lf 16577880275) (lf 16913031292) (lf 127550328438804)) (node (lf 12175328519691862294538) (lf 16980599019) (lf 639040) (lf 972892974139195428)))) (node (node (node (node (lf 1597573) (lf 101167015591986) (lf 1597573) (lf 1597573)) (lf 102158438020456222074355730) (lf 1153060609204256988) (lf 14362214486)) (node (node (lf 14161436819) (lf 8117513257211776352326) (lf 14161436819) (lf 14161436819)) (lf 1126020867820175514) (lf 3522875) (lf 909818390569893926)) (node (lf 1400875) (lf 15638257831) (lf 3277173) (lf 9002812823478508863496)) (node (lf 532543) (lf 139104664461493) (lf 117660831105108) (lf 972885277557686292))) (node (node (node (lf 4630814725) (lf 129754720993336) (lf 4630814725) (lf 4630814725)) (lf 64327135158293) (lf 8658034753) (lf 119852807864392)) (node (lf 14429905047) (lf 778331) (lf 3211591) (lf 990893079467360312)) (node (lf 133602945179827) (lf 7315742763) (lf 3383707) (lf 882782497342128140)) (node (lf 11953868501719538221060) (lf 16577781975) (lf 16643981328) (lf 11945787428))) (node (node (node (lf 13355901063) (lf 118760544075846) (lf 13355901063) (lf 13355901063)) (lf 103367511432038939215151126) (lf 3326217) (lf 990866691188293640)) (node (lf 51129237020685) (lf 1876163) (lf 3178841) (lf 909835982755938374)) (node (lf 64324987297813) (lf 1657386792662171752) (lf 1597504) (lf 115458116829196)) (node (lf 57729259987013) (lf 9445854497302812360920) (lf 12080283700) (lf 14764703780))) (node (node (node (lf 1206980094170578948) (lf 134155988795496) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 1549287205854937160) (lf 3440927) (lf 108858027065364)) (node (lf 303139) (lf 7852564549) (lf 3228003) (lf 1062968266563772504)) (node (lf 35737953558581) (lf 16309182643) (lf 107214866546746) (lf 882803388063301652)) (node (lf 1810635) (lf 16846250171) (lf 917568) (lf 1062977062656868388)))) (node (node (node (node (lf 1597575) (lf 127555295051826) (lf 1597575) (lf 1597575)) (lf 1089988771729391762) (lf 115457138689183988937637950) (lf 138555109113976)) (node (node (lf 10182981059645553156114) (lf 9003056054142271029322) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 51133398294557) (lf 3440961) (lf 1062940778773078054)) (node (lf 15772115115) (lf 9076870068535266164902) (lf 3408249) (lf 111059801817096)) (node (lf 11806492703664705568800) (lf 1135041812513980596) (lf 138551552344148) (lf 990900775847247892))) (node (node (node (lf 107761535877253) (lf 8117513249515194957880) (lf 107761535877253) (lf 107761535877253)) (lf 64327403610181) (lf 2105593) (lf 119852807913550)) (node (lf 14496743560) (lf 2105565) (lf 3195211) (lf 13288333382)) (node (lf 8929061900174174208146) (lf 15772246187) (lf 13086818320) (lf 6789149493632830849036)) (node (lf 125357547602052) (lf 66528306077785) (lf 10469670940) (lf 1044932977064558628))) (node (node (node (lf 9195012228) (lf 134153975529546) (lf 9195012228) (lf 9195012228)) (lf 135804116164807) (lf 3293453) (lf 76972189581324)) (node (lf 14765236364) (lf 1892515) (lf 3359067) (lf 1062958370959122502)) (node (lf 16376045746) (lf 7986913395) (lf 1335374) (lf 129751768203276)) (node (lf 57729259986953) (lf 9445854497302006923448) (lf 12214403126) (lf 891820483057057828))) (node (node (node (lf 1224988445433233416) (lf 7969939303522319876164) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 1777879) (lf 3195173) (lf 120952655151124)) (node (lf 1368227) (lf 16443580645) (lf 3211625) (lf 630578715964833800)) (node (lf 12416639157) (lf 68727597867093) (lf 13086867528) (lf 12348489748)) (node (lf 1941701) (lf 68727329366109) (lf 688200) (lf 7453313359374526644262))))) (node (node (node (node (node (lf 90119) (lf 115459861659686) (lf 90119) (lf 90119)) (lf 1062970471896088716) (lf 141304224719085) (lf 16912449608)) (node (node (lf 3422724115) (lf 9002983993249698086980) (lf 3422724115) (lf 3422724115)) (lf 104576584825608357357961242) (lf 3162407) (lf 111057050353700)) (node (lf 1315106069256880132) (lf 1892455) (lf 3285391) (lf 9126969352)) (node (lf 11585104751532957909018) (lf 112434528969722038816768052) (lf 136352529055816) (lf 14093533204))) (node (node (node (lf 2483101701) (lf 9002902918560800620594) (lf 2483101701) (lf 2483101701)) (lf 64327403610195) (lf 2056431) (lf 981883680853753908)) (node (node (lf 1237139) (lf 9003056061838852423768) (lf 1237139) (lf 1237139)) (lf 1567320846287716380) (lf 3178821) (lf 1044932977064927282)) (node (lf 1400999) (lf 136355080093924) (lf 3187075) (lf 134149546344456)) (node (lf 680003) (lf 7986667575) (lf 1135026965952036954) (lf 990910671452045332))) (node (node (node (lf 9597689991) (lf 111063828348996) (lf 9597689991) (lf 9597689991)) (lf 64327672045589) (lf 3227907) (lf 74773166325768)) (node (lf 6107144219) (lf 942181) (lf 3440975) (lf 16375513183)) (node (lf 64325255864371) (lf 16980484325) (lf 107212853280796) (lf 7748461250260765179916)) (node (lf 98531217821732469624815622) (lf 113643749955258445950812216) (lf 85767544700956) (lf 1044936275599491108))) (node (node (node (lf 10403029131) (lf 120960775323736) (lf 10403029131) (lf 10403029131)) (lf 1108003719927611542) (lf 3178773) (lf 1062926485121916940)) (node (lf 1269911) (lf 7315726437) (lf 3244381) (lf 1062960569982378058)) (node (lf 101717107957927) (lf 16846332147) (lf 1335408) (lf 107756703219732)) (node (lf 12175328519692063694914) (lf 8255266875) (lf 12482838586) (lf 972886377069330468)))) (node (node (node (node (lf 1138821) (lf 129753513033766) (lf 1138821) (lf 1138821)) (lf 102158438020456222141603906) (lf 1153060609606975708) (lf 917588)) (node (node (lf 14161207443) (lf 9003056050843736145988) (lf 14161207443) (lf 14161207443)) (lf 1126020867820241098) (lf 3359031) (lf 127550328922148)) (node (lf 1324114368157466630) (lf 16040927463) (lf 3482023) (lf 9127100424)) (node (lf 137451504287898) (lf 139104664576181) (lf 119859854393422) (lf 15838576660))) (node (node (node (lf 4630618117) (lf 118759604551736) (lf 4630618117) (lf 4630618117)) (lf 51132995624981) (lf 8658067569) (lf 119852807864384)) (node (lf 12282159251) (lf 16980353243) (lf 3293509) (lf 945857083193573432)) (node (lf 1466419) (lf 16644907238) (lf 3416479) (lf 8560280116893024223240)) (node (lf 1728707) (lf 16712130743) (lf 589840) (lf 1099005860212703252))) (node (node (node (lf 11208351879) (lf 127556503011396) (lf 11208351879) (lf 11208351879)) (lf 65426915254355) (lf 3178761) (lf 891787499385962504)) (node (lf 14698373275) (lf 1892581) (lf 3277139) (lf 990899676537126980)) (node (lf 31339638464533) (lf 7584211023) (lf 981891931620196380) (lf 107761535320076)) (node (lf 126457193447558) (lf 136905641238713) (lf 12080119860) (lf 13556596772))) (node (node (node (lf 1155085) (lf 129757136912476) (lf 1155085) (lf 1155085)) (lf 66526426882121) (lf 3490077) (lf 101161445556244)) (node (lf 2214830097) (lf 7852630117) (lf 3318163) (lf 1062964968028889170)) (node (lf 1107986675685179542) (lf 16577880243) (lf 107214463991860) (lf 828753594659684372)) (node (lf 15772377291) (lf 16980599003) (lf 688192) (lf 990910671452045348)))) (node (node (node (node (lf 1138823) (lf 107764085456946) (lf 1138823) (lf 1138823)) (lf 133605361377491) (lf 1056879) (lf 14630649946)) (node (node (lf 46732801187861) (lf 8560235114981610897478) (lf 46732801187861) (lf 46732801187861)) (lf 1126020317460381850) (lf 3350935) (lf 972868785353195558)) (node (lf 1342130965958639626) (lf 16040911047) (lf 3309941) (lf 101164197019656)) (node (lf 516155) (lf 1135043461982863588) (lf 119859854393428) (lf 990899676335603732))) (node (node (node (lf 9463472261) (lf 134152767569976) (lf 9463472261) (lf 9463472261)) (lf 51133264076869) (lf 8657969217) (lf 136347495825480)) (node (lf 14563860617) (lf 778327) (lf 3227975) (lf 1044936275599810616)) (node (lf 6863008549520194945170) (lf 7181262891) (lf 3408255) (lf 828739301008506892)) (node (lf 11953940559313576148996) (lf 16577781943) (lf 98961684070416) (lf 882803388063301668))) (node (node (node (lf 13356032135) (lf 120959567364166) (lf 13356032135) (lf 13356032135)) (lf 103367511432038939215052822) (lf 3178765) (lf 1044909887320743944)) (node (lf 10478164982626875818004) (lf 1925351) (lf 3211609) (lf 972886377539240006)) (node (lf 134702591025331) (lf 1657395039200723048) (lf 1335368) (lf 118756651761676)) (node (lf 40136939708425) (lf 9445854497302812360888) (lf 12080513076) (lf 15570108452))) (node (node (node (lf 1155205) (lf 134156257230956) (lf 1155205) (lf 1155205)) (lf 1549304248486510676) (lf 3490079) (lf 111057050353684)) (node (lf 319523) (lf 7852564517) (lf 3260771) (lf 1044956066809110620)) (node (lf 66524816023607) (lf 2007157) (lf 107214866595898) (lf 891810587452260372)) (node (lf 1941707) (lf 16846119099) (lf 16643981376) (lf 1099005860212703268)))) (node (node (node (node (lf 1597587) (lf 134152364916786) (lf 1597587) (lf 1597587)) (lf 1089990970752647314) (lf 2105595) (lf 819754093865517108)) (node (node (lf 10182981059645083369476) (lf 9002984000946279481426) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 68725718605853) (lf 3473729) (lf 882798991828877354)) (node (lf 1400973) (lf 1908841) (lf 3424633) (lf 118756383326216)) (node (lf 1441222253865320480) (lf 1135043461982748852) (lf 981902379597906006) (lf 1098987168514752532))) (node (node (node (lf 1105927) (lf 8707809059874974351416) (lf 1105927) (lf 1105927)) (lf 48933972254741) (lf 3162371) (lf 7516880974)) (node (lf 14497022102) (lf 2105561) (lf 3244363) (lf 13556768842)) (node (lf 8929061901273685835922) (lf 1941613) (lf 13086916624) (lf 91268860657676)) (node (lf 1630279) (lf 66528306077753) (lf 10469900316) (lf 12348489764))) (node (node (node (lf 2885787659) (lf 118761349382226) (lf 2885787659) (lf 2885787659)) (lf 1108004270019068102) (lf 3326221) (lf 9396019212)) (node (lf 270351) (lf 1990891) (lf 3391835) (lf 945866978798223434)) (node (lf 16376070325) (lf 7852679251) (lf 1335380) (lf 134149814779916)) (node (lf 57730333745221) (lf 9445854496202495295672) (lf 12214501430) (lf 972885277557686308))) (node (node (node (lf 1224996691971784716) (lf 8117513256112264724548) (lf 1224996691971784716) (lf 1224996691971784716)) (lf 16711885015) (lf 3227941) (lf 127550328922132)) (node (lf 1400995) (lf 15638241477) (lf 3309929) (lf 630578717038575624)) (node (lf 136901614297269) (lf 68727597867061) (lf 13086916680) (lf 1044936275599491092)) (node (lf 1613965) (lf 14020102025499227619436) (lf 14362001480) (lf 7748461264554416341030))))))
set_option maxRecDepth 524288 in
private def p13854 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xe1c2838480891b04c4246846b013d245617f81bc8933065c1f184f6891f123c24c407f886e03cc03f436f86e60dba489c0310205244605682c1084209921e2c3a304de0f12487c0ad017922160ef8884921b009c17b815100b60f7c0854293819e0fdc149490b887a0f620c3c0c507c6061a23cc48508f1242617c81b8920f02d4133449387460f1a047c093011e03b20c4c1890663124c24d4325864a06da197c32f059e0cc2482c1190321240e0208110815f02bc0b548e1815a0992148c1af035a0a42263c8e1098d117e22f84b0864b0c9422284a8920321ac3c48249109523fe05580be81b7032c15680da88df067c06c846f094123f646e81b891f7032c06d48f9860a0e6a47bc421084a10421f9c3b10855063e1f9818f06df0dbc21548f5864a111423e43f587ea0642479c3ef05561042478c34d07e210ec477c2b1082123b618288b291d7145424d48e189a2095a46ec48509610a5e1fb829691a701ec10481dd06ad01fe0cf88a300fd234607580bc919b10c40cf48c986360742463c8c90685105e06783f705290d66214826486ab0d6420b8354917703c421b819e9147118c25046ff85fa0cb229dc50d06ad14e61f782948a6f0d3c0e082088a27128c28940498092017229ac0c707c208341434533862a03f2232c08108ca0d5a297c4cf095914b61f082868093011c02480ec88cb1194289452980f60202293c09506ea04f227fc1dd09fd14863d088a2822f009408b451b85de231a064c2b50191143e01488dc89fb065446644f181ea2342277c1a111a50cde0d084fc80c70cdc03144e1806222ea084c0f50211129601b805c820703d408141c38346070a0e3c1a3038d044607b8110821b03dc086410f81ee043a0f5c1a503d5041607a8104821703d4085419d832a06720cdc195033506de0d081b6841f00cc37f41b3834206ca0ddc1a1037507160d181c48393068c0e441a7834e083a10ac1a7042908460d3821088eb129423a44a3894a128a24ac4a509291196252846481cb13c4072446f89e211ba264c4f10991125e27884e088c713c42314485892e121222fc49708bd115624b8454801b13bc00644eb89de13aa22ec4ef08b91436287850c89a3148426845158a5e14b226fc52f09bd124e297849289ef14d427b44dd8a6a1372247c535091d141e283851489d3141c27444d98a0e1362248c5070921139e28d84e6897f146c25f44598a36116226bc52909ad10fe293843e8997149c265441d8a76107227dc537083913e629c841c89ef14cc20e42cd89ee0b3227ac4f5059911e627d82cc88ef13e416640e588ee039223ac47901c9112e23a80e4801b112c0064447888e0032221c443001910fe21f800c830f065c0c34189832e0622143c2b5050d095615b825484af0adc12b4209857208220f4c1a503d107b60d281ec83cf06940f34213834e084a456c23f115906f60d481bc81fb03f447048bf834222fa461c2f311851406026850083e306b40f84219835e0862089c0fd022504de08081368277040409d4221835e088210dc1af043507460d581d0827f040409f4139820204e209ec1010279073e0d581ce839706ac0e541cd8356073210fc1af043d23a60c088e889e70404279416981fa05a2239c47301c9134e27884d28a2f11ac28b41b9834206e2474c3af02db02ac0b647a18f42089c120823d0f251e863d0823504621e523d0c7a1049221f210ec1af0439035e06280d691cf08d443f4471894a11c2064c0c907d2083414348e587e206320dec0390379147e290851e86530c5419448a38f36221c114888091171eb44458233114508761ba821c91c71e44432823310a1087604a821c91c3012c089413181f604c246fc1af043913fe1848043064a016c229c4ff09de114a44cc0ab02dd22161758324836b06840da4879913222140ee88789133078c0eb889891bb078c17581b891b7109420f83dc91b302b413148d7805e234a46ac0e70179234e17881ba895f13bc25740c181ce0302468c0890062055411a88bb116a027a235c4ef08d5233e258846d892e11b2466c4310339045e120809e80c7018c08b448b8a4e122a448c8cd05ee0bcc44848cd8fc60bbc3f241658332059227ec029036d131627e84c487db0fb41f582e291970bf41e7832889e70dd404a813a88a30b34279834282130bb408443df88fa14a422843db87be10841ed48c98a0611fa463c3fd0685231622084a68a030b5416781ce89e7140429384f2918703d4016810a86830ccc1a045038a36140a226c4af089a120c0834449889214541c444bb8976149c2534017802e003c02e48c18976149c23d48bf85ea00cc12481ba917b08d404480a091770bdc0aa810a91730ee405a8262916f028445ac48108d3141c2344169862a05a40298112882b0ccc1a144138826107c20a40bb815605f405d4509883a0d5c29984fd8a6a1422259c5270975110622084b2899f11242674445888a13f225ac445096922ce0d481bc91630d0c25d85270a01121e2938486915f0c2c192439f8152029c010419f832a067a1ccc39f05a60e62395c1d503c6077c395410781ea041a0a3c8af028e1f6c0a1881e828f051c0a887b4915f1efc40a814b106d22b611282370f451bfe0d0823f03691bf637f86fd0046009c39846fd8dfe1c0c01686fc8dff009401580310dfd) (ReplayFast.packedGroup 6 0xdc63b3814d0f6d0db61b8836d085523be1d8842b06e2099a1b2c36706ca10aa249c0f3086a124c0ce43a987560ea41714345868a23ba4d6c0ab030202fa232c0f300f610dc1a784649357060c19749a9830222624d3c3ad04c9269601d89a385fe22ca4ccc9990bf9187618c842a864f0c44193437f86fe1872181c3031165229621e8281058118762ec86110706187244ec3230bad014602881cc8f4703cc0cf451181e610dc040819e8a1722744548285114901e603c82b301b90d5e21987a281c70d3c219832306ae142c28884d10992038a4d0c36904311db616c832685bb0b743b6499f84d6166a4cec36b027d08261a782089337013402e49998c220c8c3074997869a104a051c2f90466022445a409d8146001404e49958c5218842db89570c4924b6189832a820724b40814991835626424b0c2eb12c1108617884208feb0be43fa4983867e260a4c9c2f312dd04d61d98134816b0ee405a4991862e0b8a2d0c5a10b4a08342cc498f8a421e8411f82250f49263618181bc89cf06ec15184ab89ce12aa3ddc5eb0c0a05dc2ee43c986460f22397c7bb0e5d0f7e1ef810291bb251c46e89108feb0bc417587f4911b0bb417982f911190e261b0838893170d7c1c4498984de09c42ca498785f60caa3b4c7690c3121e61ba88788e1300c4384498585e6042a4c1c2f1112126062138423082114ee21b853b117511be062846e879303c41e447a386460d5a118c7a304621e5a4bfc437033925ae17c87ea873f04fc0ae406d81ce03ac036839e8a4b011408844938a4a124a49dc27d017d1fde1a687f6902b1df440a81490f7d23be1a482e290f3025410f440b8556102a1e4c3a502ee0f223fbc427084623ba0b7c04502dd1ef61b5813a879310d41e4443f810e10fa3ddc7bb03be079438c47bb909e0784391472f90d2212c0f1871e8c6f0c5c0e54257886a10dc31b406786461cbc44d81d711110196033806501d9038e1d181c101c6095a3bbc4c909410c3e187832a8edb006c0e7413582fa04d212fc0f109fa149412f449989320f8c295c52b080113ee26f84fa84bf10b41be83c68167098c12f80b3039d04d609a816c8e5b05343dd420980f60822389c3e30e0b0df4200437f87020dfc3094209814a08221ffc51f0a2a0dfc1ff420983820e9c104450d814a095214ac50d0e5a0a543fb44c78e0a1c4a1ffc3ff08320f1a14ac14d02aa1ef2104c4c70411033614a828f019a237a396c50d0ed91ca63bb872c81c7038c10444f790f21ca21fdc3fb09ed05be18681c8816b02d40b748c1927611ea3f5c03512d51ee607884fc8e2b137c24d470b87a60cba382c7050e16052438a47af918207b23b4c5f502ee178a396c7eb0ed205343dc472b819e064a389c7050e250f260ce852507911ca6396872b0e511e663cc877b0f5d1c46012871092fb01344a8497b809a073a4bcc0a1001601d245bc02d116d12360a9848c92c300bc4b04421805e10824b7c02d020d259e018896e92c700bc0dd4535853a14d2488c2f912cd235e0138962919b09f4488450f81e223320d0c1a111ad03e60d0850e80c703e403144e181ea138219bc2eb066d25de17c82450a3525d617e83cd06510c4618783110855250e0a1894291a704640c8482b85b60b541934827862e073a3cfc05101d91dee12182490f551dde3bb814b02921e7a3bbc77702aa209a286c50d105605543bd450d829605243d7449f86de04f2040c34f00f6128424f846309921434469808092e701ec1a7820882630d84098497182ae04ea4b7c14f0215254e14289530e1925b600081b892d711340db4969846a0e1a227c487089d23f601a88fc8273059c09c4967806a06da4b2c03b1165117e0dd845f00e90cde0f18336821f0c2c020810e92c70bb4083496183be06da4a3c2f9128d017e02f845f09dd257e25d84ee899b0ccc26684cf097e12b40f6800309dd112622484ac84430b7c110409f813e12c2035c06b067a07c24aec36b0279256e01a844d037525661b5839c919f233c04d44d784ea12a626b84a892af10dc1a780f30a7606724aac437033514ee29d849e926b01340e6419187ee033c0c848c980ae2322386c06112691c16382814b029a1c0a382c70502aa1c324a9c2cb0425254618981ce929f11a422d48b7916e230a0f5c061066607aa4a6c30b1205252e0b3813a813f11b404f4949815a0982210c1d3036d0e562128421072a1032483c3b9120d251e01a810a9163018419988b103d5251601a82f9037511be078846e9287058c0bd494185f2146e01a851a8a4b128c292493f886a0f1c29284a3033924f621a819c9277121c087493985b20b4c19645198a321214085451b8a36042a49bc04100b5146e24184af03750cd619a851a926b0a140f6493386d2237a498c1510215247e014891e925f0efc2ec48fd91fa042a48fc1b708ab12c422a805a8a2f24bc0834117810e053448f8517022d247e174814d123d24be1ef805a888712d4221491f86c2247a496c00d090524ae17e832a92530184241845d00e9249e18481c2924b0964491c04d03a124860308074923f0ef41208386923b0da41cb4459812a0dd409f407388b201ca246c361010e12340bb809f0a2e0e1a02fc05f00e9116622c847e838f07741848043038d22d6018809f116a042a48dc31303a1246618281bc922f)) (q (ReplayFast.packedGroup 6 0x39e07380cb018a23c42ba40e78196031407381c111e215e2073c1af0356007c44982bb112a032c157856b00f220ac44b83230b32169414e8550819703142b581ab035a06bc2b080e7019615ec14b85a704c2168c10685a91056162419181c1112d032e2b080c5030e0a840658255030e158415080790a9d09562b0829b030d032e0d681af052e032c2a24197835a06bc41141878ac215ac1be856105c20b541cb801f035206bc44382bb111505961a7835681c3083412a80e10a59039e2be856105c20b541cb80c50ad6007c0d681af0b2220ac2c9857706460df414b88a70b1e0aec28540d9894e22fa06bc3a502ee0f1a062c0790a8609bc2b681970ad606ac0d681af07c610b40628299053e0a842cb81650a7e1664148828f01ce10942c586ff0ef2099c15c84f90b2a132429b857e818b03140788554818b21ec159858b02ca15ac2aa80c5069e0acc2cc40c5885a0f8c0628197083a126423884a3092a0dec06c80d70f7212340c342b385c20b5413783970ad60df40d481af11c509be15781970ad609bc15a83e90566123c0b2857f08ea1662247c26f056615ac247829d04c212a41f482b5032e16142c08433069e0e8c27d80c8895309bc24782b104c20a74415879d0ad606a40d7887f11120c8c2d0448f856615ac158882b04c201e42a585510a8e153419181c10f5511d6219834f06461422159c2b308e701e42a442b384de15ac0d4858b053a0ac42c8882b0afa0c8c3ce888884f308342c641658ad606ac0d7816484df15ac2d28597056220ac2c1858f06461eac0e082610b3d093e106850c82cb0e8c1d2852a803f09a43ca8269003e226c127816484a708a443f422384461e4a127c24f0b0e09b42bf424f84de267a126c0e7017d06d613c80e5895206d200fc253003e0ac4097847304d609bc14c859b0b3a0acc15488e9049e09342b980c707c20664052853f0b32162c077842f00f60d3c0724473856e0ac415982a90b1215fc127824d0a6a09b406384e30b0e23a42b88199014a14f42be80ef00f611d2129c2690f2a159200fc821003e094c159854c84a7007c159824f8a9609ac2a3424d8b2e09ac2c1401f803e0934136826f0afd093600f88211312160200fc821003e05962ca81a904a611cc3c0401f849a11cc2cd82b10b3a137c0b2801f0add05961268473049e057c0b9817f0aaa15cc3dc83a7091e059226fc24d08e60b8416a839d09be074c2bf44df828206ac4a087cc88e706bc12982250f0d094e0d481af04a308a411f8848849b06a40d581af10920934422424f835606bc128825310a5039615a80e508e613e426f824e904309a43ca401f828209a4170801f035626b409d857f1042074c39448238af20a5c2cf4821835206ac0d78823049a20823cac1ab035e2522198c331030d1236015848c8ab721540ea8868842b0adc15a821489ef0eec4a1447981ea0bcc199847902150b6e17c895a803b21f41178794802b0b6c00e801500b90b6e16a81a905b606ac2ad832b09ed226e21e82c08fdb16043f6820d0afd223617c81068a4b109420f83d8861b0c342924887835206bc3d088870f531ea4119889e850f09a44c7424f849e0a1a130c0ad04c11dce3b988a290f706ac0d782b70572163413e894884c306ac0d7827d04c11fb60d681af0aea0a5c2c147ab835206ac0d7889b10f608ac44b42ad90c621b4115884e81970ab406542af835a06bc1f782af051d1e760d581af0f5607543ce47ab914208cc3d5479d912a08cc3ce40cb81960a423bcc34f0b151bfe03d858a8a5715cc483859489bb0f8429a842d06fa137429543b98f1e1f640aa887686330c641dc892286e30c641d6892286770dc437f433986720cec215444d85f211323b5c7a90ed6052c3bc42638fbe1fb4119876a816302c413147f586d2087a3f1c42908460f721c8c88d0fea1f8c17387e0871b0e341c882e2889b00d422681b8920324044ed8781047a1e424edc23f04822142131c3ad04c5276601981b691fb0be447e47e5815a0eb413f82628dff1bfc3f249bb937612e24d4c3150655262e182839c9177002404d4773829605543b948a38f22052440f437f82820dfa1d7c871049221321b7c3af135101f6451807c81bf090c4b1409f8066027a041c36f027d01f603e80df010501fe03d807e831322ec0628188904b03fc09246ff86e220940a4879a8a330bfc196c313065913f61e686fe89370bdc28c898a87ff10c40bc84fd093a0ffc24d49d7811208d4109c35f04251fae17c81e10fd52306460810693ab0c4c0e549d386d22362475c4ab054919c636186bb048a19c2200c40111d624f24e8c17704bd273e1898922939b0c14459801305c5272e36989190cb127260c180c2842f085c1d880b2852f033c14b49c7890a264a31ec2b9056a18f2001c2b9056a000a4e2c9b901aa130427482a489b7121426d49c3805e26e425d81b6936326f44d889be800712dc22084bf094e07a400181b693730ae415a89b8937f0ad44df49c18032237a4dfc3fd054526f615c82b50666079a493c2b9056e249a4ddc4d904e926e603081e88a5f14bc4da49b781aa0a924dac2b5056e022410849b383d226c625984e4934f010c0e241ed866607b23bac27f134d0c6e1d7842a80af015c18d437186e205540a5877486370c6c0e749af876a09923dbc1db0e51) (q (ReplayFast.packedGroup 6 0xb02031c1d901720d540c1817d060213bc48e88cb00c60804111826286ab150c16bc2010581076605c812106aa05f40c189ab02ba0a2c0d480638242048c0a082d70bfa07644a0820103ee018a1aac0b902e60dfc19f84890a6a240431085b70c520704289835486ff02e40a683b503520d34244832f030a22e449a85fd092a0dfa244c20111490ed643c88d30a4d0d661da8358885f14fc27c87ca876b05244b5881686b31d944b5878085af004c4cd8011126a25ec1da82cf05ae236420e828b02ba13bc20383ef06b10dfe1bf886a85170a2c22c442d8faa1d9406a8738883b21e4286821e831b04cc0b6842503190fd600c891a831f063c20e83f488530c4c27e43a58bd618142ee86070b760e942fe43f5831e0fd21b6c36d0431107608e826687530ea442543e18bd617440bc8604869f20b44b587be83330ad41f0842f069e066428443e983f622921acc0ad07d20d6421489d313210fd61fa8266882f105c43c4091812204fa1c5c4ad077a10721c2c38b058e0e12202c4c512e50d9e1b38405051d0abe24687be816304ec27980b084a7052440b410d890e0432111c8ad04a608ec1114253915a094c1574263891e212a00ec53d04c6237400e442385ee22aa1f9c4230259018e4238781109a204c3a7806301aa1124244423187e608c4123842c83b3076424c4543887a10ec1cc451b8a360a42076c2ed11ea041a048c091011a03b229ac5d9113a1742295c7990a8614d227dc52b0fad0d661ac84fa8a7f00d429f45378a6e17d22a1c7990ef60914454454191be06a2195c2d705a20caa27cc02f09f114fe01680310e6914f644188dd0fdd0b8e17185be8a6f0c8c2fb4535911e091c444452d90d61e2412388668a5720740a4878c835708cc0d540d7886a035a02fc02f00bd14861b5897089bb00d4484444f853a1372216c22f089e2202200c42d080110ae3c487d3029220621f9c88b07e6239c11843e987d210aa28dc72903a60cea285c50b017d14361b4815c8a170f340af43f7849208d4424419b886a066a149c293043a0fda23cc1a508f1028611780a082db04cc0b6446f886a11ba27dc8ef135e099a27cc0330e6113d60098015081913be16782d9072d138e0218041100905d62e885eb02ea177212dc05504b603b226fc29106760784263416982d202f2075c0eb017d027e124809e89930bd417c89830ff10f56214842307b109e613c83d487ef0fdc39543a5874a2742095c133025512a613e81cc82db05f40b6444f848a08c21f9c2310492222a1f4c3f3076a099a14ac2950676077c148c76b07d21cb43f941d985221f740ec87e08523077c0e987e880b7113c02d408f811e237a0e7c291039d0ece1db83b304cd12663f887df03aa1f9a20fc41f093221d41e0886889330efc1e1886a892b125442781d9108912560e981df10b1123e4568867048a1e220c3c187091e211220fc83710660ef441743d7884a107c1eb448f90b2078c38d448d906e05543be425b84b6073223ac7d703c61c3a239c1550ebd11c60a987da88cb120c224c02b08d611744bc4431907a03543a3441d89b209ca059c3ad01650fb619987ae859b062c092428582aa21aa04ec06101aa00ac03a894f0139028604480d500560c6423380a080e70184039421385de0ccc0d2828506be13d416684bf099e084a1f4c76b02aa052441443c78e6e1f1406a876287531c7c0eb88548517064443c414d8ee605343b2428985f624b212ec25d05120a2c2158055104d0e9e21d82b105810e36150838c80a702b449d404f80a6013c0764375812a0dd44a5439d83c623f2174c2e9115d08c6118839d0f4a090c3c9439d845608b43cd423184621eb21cac76d072d04161798104871b10b4382438988b207cc20b42a389d20a8a039c8c3005a01ca1bdc2d905a60caa1abc12702490d160138936861b058c18643198966132c4a9422185f2053c28d41f1844207c2109c1ed0016084a18bc2f702960e22171c3230b810b8617580330375027e04f88be85ab0bd412183fd089213ba159c3ad07b10abe3d388ad0f2d0a6e14f829a851f0bf41ce405580aa1e7a0a6c7db029a1ed20c9c28f023a0e54133412b832604ac076429b818e14b438a87b8820703d40814297804a016a148c3170c39005600a838c851f00541a24287802a273213cc015075101b600a806c84df00541f64021802a0082133c01505c5098621887a2842f0b6410b4255806a223206fc2f501bd093e1768966841b10c43894171887623ca071c0ab02e1006e056877480270834009889b0402080c41240138026006c02e890f01c6157c2ab826b0ac5083616e82690576229446680e38ace15742ab856901c6158a0e0c0f312fd032614e80c882030fbc20740ff820203fc47241af84b223220d6c8c9063222620d5c0330112233c0dc41a98f42148414387a8832f00e402e4187830e1c640ee884e830f075c0ea872281970bd40dc40678502032a00fc2811359005600f80150502019a073c3a7049d032e158889a818b0804207406784c2019c06280cb055e15ac0d7857d0562162c239858f0b2220ac14e83231141031603380cb055e162c13c858e80cf032c157856b003e039c15885a11056061c03c806701c61652033c56b064603140d481ab0f5607040cb85410a9a155414e846500b2019a0c3c0c50fd9) (ReplayFast.packedGroup 6 0x153e3638243048e153436383fd05de19cc0f982b9116219da2a6c3cf0d8e1534369854f03f61be412386808aab018415c82b5136615122a8c2b9056e076c02189bb0389153e1e7854d0da607cc3738061079e153436982b9056a07a426084e90d0215140fd86f88a9b0f3c363802f0a9a1bd411e838b0df6032c034c0690db9032e363823d056e074c26b80ca80d30ae44be865903c218c202ac259039a01a402a454d879e153415d86f88a9b0f3c36382b501be090c25684e9054a0354340454b83e61b8a1c5c23d0715152636881dd0c99151e4b681c487170adc1c54545856a26da2a1c2b50ca2271432a453d937212ec4b1444383aa032c208c8c5124d0e2e0ef838b01950f3e10283cf0d8d0fae24284ec879f08040fb81fd0cbe1aec36180df094e12cc4dc86be8737090c124867c872b0ae415b804303ae07121c7c2b9088607aa1a3c27d11b2238421e825d11490c7601683eb0729099e208802c84b707043bb8972831b0eac4c340ff826a063407f816c82530f3c197400f856210ec160853d084607fc18e834d056210ec0b887f70a7a0e3c4788347002601e409281291166003c00880d1024e099c12d82c0863b019c29e834708761fdc1b2839a84cf23dc18e82668a7b0ac40fe84128217042408545378ffe1cf43b787fd014220021a3c34705620c1420943af8c1e17bc1d785fc8a6b14442e943c98a6e17aa1d9c3c905760eca0c5c4950092062c09e450f85020e5a1dec16109e50ea61d483bd03b6074c38c43bd908a078438d402d8eca01143c0802d0f1e07fc0f981fb0e661e141f6878a8247012c1ab4045808a25ac3b24045808a048c3c14045808a1e340e9878903b30a04197412382461c1c022897d0f190116091870703aa1e0c0d8831f008a143a091c765024607643c6412383620ef44b581d70f060c4c38584fd02460aec3c543bd8fd61e2217dc2ff1259048e3c087650f220abc0718940808b1e043c681df01721e22016c0450f1a1d94016870711ae120c25781fd066e1e02016c0450f1a1d9417681230e6600b44c68781092a041c24184af05f61e240ef891085f71d940918733005a01143c682ed020e120c257878104021e2c06f896b077a1e440ea836911be09643c1404585f607f43c0812309521d9417c82891352261c3c18771060e011446043bf8e661ce40a78744870b093c2408507029e0efc12383fd0709142624085070a110c96175832487bb0c441ee445384b224ca1dec7810f161e1c11582da85d314d43c7429780820a5c1de82e8852f079414b42e988a60ba229ac75d01aa21ba296c86d01aa1d6a1fbc3f711c514ae078893c882314b4120823b10e10ce624a821e84df06f4167892484cf099c137833908210fb617983ec881710ec20544a9836212a20c7c013031d145e158899688170fbc20543d187a20532005c00b0135144e02082f103c6247a287c05312690fb6030899307da0ccc262829f0919117e01b899a8887271c26141f18086110c0e3405180a207c2180c02f08bd088e18082228a1b087c10c8495121d142e1dd832e8a130d7c4b440a3829e028a27fc2f7004e24c2025c04b094913e617681dd0086126203ec07d038113d608f812c8993010424c44c785fe26a2255c4ab03751316016892912dd052e40887b302961fea251c0ad017d0986251826084270c2c10944a98a7e13e2198c3310a1d127e11589448933009c28b4193879a064a24ac01100320172249c4930bfd123e265821088e71ccc239873886930d243e5411186160442053c0a7017d123617988c7132512262ff826d0c0911c64cc82e3012e14d2171c2e30b7510e6264889088470f3419740cd87de0332129c2530f950a360a9892e83e3232431b812c80d3024c034828d03e1105e420877f01aa1d2a1fdc3c309fd042e085898508450d461a883fa83df07bc133439590d6217c11a878886b70d6c10c422d8306142a109c22d0425064e17e839481ff03fc0c9440f887213d2080c43b05560402157c2af081e11c43b2440f829e05443c8401d83fa00721cfc011073d101e3c587d502aa21c2142c789050a1f4a201c4170a4d0ffe26387b70521065e025819687d708a41208864807b00f40c243c9892a156c42540e3848e038a1d9c85710da075442643498f02055442842798f96205c0a4878084c7090c4a042238806101c1934191887a09e209cc02900661c0a01ec3b30079038e1218780817b1e44122885080c71f5c3e983bd0fb500f60718184803b122400e832f00c61cbc01e801d065e018c13e834d09de072c0c3401d807a0074036c34d0731007601e806d02820c041a6891d040217f4111801c80db05f409182bb01ba09a41a683a4807b080403c813900c6004c0908123007a02f40fb806c82731c2c1318191067e0f2409c8269114a17bc30985bd0c22175407883fe8273004c1a4843b081e109421383eb04de0fc424f8139063a0064254440984f607321e4c191114a05f413485ef0c1e16f42ef8611079217f21d7c6090a2216c2131c19102ba05342ea419182420ebc131819104610ebe0ae837f029a1c2c29588a50a690dfe1bf83af046e08e442843af90d6090c425437f90ce21c411e884c84c705f4131815c85170ebc3c54263851608c20c8c19110f107660f1896a83230644293406383b202e40318409080e)))) (q (q (ReplayFast.packedGroup 6 0x2442014c04d040a07e401486d2806f00dc06d804d004208140fc86d30d9226f425e84b502de249c34989750da100de01b84b7088212fc253891100be1a444de89110d0e07260fc804c806f013415c82b7038a00fc25282b9056e070c183802109fa00da06dc1ff009903664a6866a813f080c378406980961a6a02fc2050099015e026865300961a5a026c22303ea036402680570cf6017c0ef81d303c219fc33a897d0c89017e02f82b9056a18d202fc04d00ae19ec17a822301b207dc34082f100be119433a405f8042015c02f867f05fa013411182dd13aa0c4c10b81ee80bf036402b804d0cf60bd40ef848480af013417a80d90cbe106c15c805701b612142e5862d00d218fa02bc057009a088c06c865f08360ae415a806b0c6a18bc321805f00d3035429d81df0de1017e17a80d90cbe068425684e9056a0a9402f86a080af015c03481f7044501a602682f50cbe036401782b50df21bd437d82a711d6027a02bc04d05ea088c06c82b503ee1be437a82a7054a13a4256820f03a601a2026c2f50446197c06c82b50d86072402680d5054a139427484cb095a08540d081f704461b7402a86ee809b088c06c80210cea015c0fb804d0cd61a043228513085219fa0e4c65f01b2088c0108243039219fc0fb868103420bac25341c98cbe036401782b9056a0adc06a82a509ca13b4274844108da12b44b182c311760722026c2bf0042013441385010812073c1b2863d07de0e5a175c44102de25d4335424381b20bac32f802f03aa10440db422381b20c44111824305df08fc11b867c8487197c1888243137212cc25380d9128a0d8c3344243844609a418880d90cbe0ad437186770486035415284e9095a251434342238622197c06c8021056a0bbc37186770dc2035412282a509d212b417081a10dca088c37342ef8622197c06c802f004226e426084e906ce0c9c1f582ef066e088e1e6822303250cde06c865f0a7a0bac37b85450cfd0c9e32f8311137212cc25380d9071619f41158679064e19fc1758337138619140ea83830ce90c9e193802087170c4406c8021048a08cc375838b0dee0c9e193827d13410e2e18880d905d60cdc4ec865503aa1b641c1c25912690c9e15f82fd03260f341f7832686cf036432f86f10cf609142a24347846626d2188c2a9062218f2121c0d9048619da188c2bb01b2197c01083110cee19ec4dc8225096619e410084a706d2087c34089610842006433f89510ce90c4606c823f0d810bd606c81b10ce10a9e32f868101aa1be2147c1d50df5090e11f86e083bb0eb41a3401587960a3c1b383110029036632f80d90d76090c01081f303fa0a9c48c81dc85df0bd434041dd83ba19dc340838f0cd107760fd81dd0a860bd417783638d1a155434342f58df2155437342ef856a0e3c46b86e30906035427582a483bb008418288b300220774371868d071e1be20eec021047608bc177836306d2237c1c1825905ea07744e5838f0ca10e0e370838f0de90d8e36f838f0ddd0bd636e838f0da90bbe01086470d161a240ee836911be096434242a78dca1bec1c7868e84871aec0f982430d8a07f435d42438d76197c0fd86bf00420ae415a81eb071e1304334868d09d203542aa82a704760fe40c9868a842b08bc4da40d98d7607ec06e865f03f6085406c80d50d8508560fd81f303fa0ae433e86810cee036424282a10cd20bcc45841538476154206cc2b90b8900de49380370cad032e189892b0041022e1b1808b0429027e0ef82eb0371019615a824500660bc4273404585d6077c26b81b880430bbc010804500ca07ec332406585de011432d83cf0cce00843638247136207cc331404583fe008201bc2b9056e269a010c0210d7500a64de86c8804301141c18037004200a428283cf03f2019437c83eb0dc5019636383cf05ea1b1201bc38305de0f3c36386610da60194367402187060bbc1e786c70042198436986cf006e01964d881f90d9100de01083830d9e1b1c123867280430e0c363839b04860e0c1e780210df21a3401a83eb0955008612183cf0d8e151c01982f50cb200dc01086f50196102a010c3cf0d8e00cc17a80210df6012c34e80650dba05bc22080d880cb09f44e74021806e1b1c01982f500260f3c1c584430dea1b7402680b70172019435c802102a6021404f45478cd20f3c363803505ea1a02121c6c707060bbc33282430a0a00d432e44ab83f21b8a17ac2f50955141636382f505de0f3c3338665095712ac4df44c3805200cc322446585720adc0e9827509aa136422084ad0a8d102e4cd86dc87d7257c4de438384060bbc32f433589c2055423242ef87060cd4363854d05de14f41f5840b03ea19da242c2b90c61102e01782ef037612b427489bf0d850fae363854d07060cd401782ef037612c424284e1095a13a44df83eb03ea1a321f5c2ef0a7a1afa19ac3830a9a1b1c261833503e607ec34386e30cee26fc1f584e0866b130c36483830a9a0f3c36382b90a961b3c1fe89bf09d2141419a869f00d6102c320454b8a96130e1c186c70a9a1aec0fd82b903d6130427489bf0d1a0ae40f584c3090a138433e454b83ea1b221c1c3830d7601163638249008905be15c82b702dd0e0e2a7854d0d8e155c1c181fb05721a34461847b096607ac2a545578a9a1b1c177854f057207ec0f988b10dc5) (q (ReplayFast.packedGroup 6 0x1cfc0a880930e0213fc0208481121a12440f0894302f61d3c3a1816100e613cc0fd8239044e1d82049c2690ebe1d141e081510bb20f6c17b809f0902141c0498387047a0262049c75f06be024c3aa409f928e026648a874e81271d7c1b0874306de13ca039c4ff00e611ec164835f090e240c1de8754811f00b440a814f028a1ed2045c02d09f610ac0ef825280f7079414b407385ee05441e0891709fd00de03d84d1006d01c601a813880d300cc018871080cb00ac032809900e2040a032c4690902244a022c1f310b90006000804503fe1cda022c1fb03fe01943be80010e921d1c1178045123220da032c77d0002065c48a898d123220dc03280690902141c0ff8749048e0ff418b874110f2087405a838880d30554018810a80cb26340ff874c8003065c48a898d00b21df448c883703f6019417b81f30002210c41d80d5098900063be815500561384241845d000211244908247107100063be84e108fe140c23d84b302aa0bdc015806f01aa034c20b86b3100220e4185833300e611e40f58341091a0d74294835300021182032c1fb123220dc037877d0f8a0f1c12381bd05a6019403785bd11f60ce2032c91900ca065c48a883703f607cc3be808b107a091c034408b8efa00ac037808906be08d40458155116e14dc06a8417061611e441c408b8f8a1f1c3d887c101ee084a034c06f08620cd43e140658efa246441b898d107e07ec0f98843107602840aa87c8809b00ac06a804c80bf087405a84f280af10ec1604055811e06a2027c0270e1101160188044809b0c6422b8920808b1384241846b08f6132c0aa849b13ae0a7c45e400180020d4201bc001089500a60208454804314cc0b44019809e044a002c28b01c602f2001c31301662752000c0010196000a000c0010d79000e00086bd000a00a4001801900421bb435b80a30cfd008601480370572078c2fd4019800a00a401b868f0d1201143344005805200dc00282b700321a2c010868e803300a40018037000a0adc00c86b10d6e008612c81e30bfd006600280210032114c3604019805200dc0028095009a251c46e848103c6124437986a7035e006427b869a809b053c0a1866c8053000c01082b70052036c04586a90d9e0134365825908a606bc10e8693015e1a8c0b185e0809b036c368868305da000c354804d01b619ca026c14f011208bc45a40038006036200cc08b00420da412c845300aa086400c80930a7213bc0e84003806e001402b86f30d16000c00286e9008a19ea001c0050cf600140268003000a03e41ce84a70282052424386a509e60dd40b0894d0d2d015e15c82b70116015c37b867f048a017c37682590c75017e3478347099e12b424f4057811600dc0f1805700be011433e822b00c9017e01b81e3039d015e15c82b704b218ca01bc0570c9600dc002800101721b5a02bc05f000a000402682b500ae1ac432486ab011607e435a86ad0cde08141c182450d721abc26689b480af192c00080370cea01a4000805f006e1a14026824f090612bc04f824500ad027e02f82e100d3000402686db08be195a02fc0210052017c48c81d480bf0134010809f0c9900a600280210d9a0c140144045846614bc07c4029800a01344b286cc800b03640028033047e00a40f080e4805300a40548646805301140548069000a036411f8021056e0be4014865702a6192402f83bb12ce136c13b415382a600a600280d9047e07840144153808a02a401081290cad011600280d9047e00cc15b8044815300dc034c00100d2054c327804d04d2129405480be80d305bc00080d903be01a436d416f800a036411f803301cb0adc072827482a7000400280d9047e0784014868481b3036c35d4005809a00840028673013f0c144b2408b8406013202bc2030db1001602b864503c2022c0008675000a0ae415a86350c620bbc15e825c81170ae415b863280d304a40104057800219d401bc45f0099001615a82b70cf2089401b80690cfe077c02b8275000a123c26a4069800225f433a40378cf2089415b84c30c8a01a40f0867f006e142c1394069898619e40ef805680cb008415a82b701f2129c24384cb0422022c042866d0a4205840b380d880bf0bf41964029856e00a202bc2b7044a09d401bc2b5056e135426c84cb095a069c16381b88053135c26e400787862212001c245013d000601b80db009a080c00086cd0d9e00a425e84b502de1a4c339815300961932000c04d03f2080c02f8037000212dc25f800303a61bd44de86e0800711042538003000e1b82001c4b7097e0ae415a8003058a079a003c6e70dc60bc411b81b2800301340fc803705720ad415b839502de015c0e981c50386001c00082c3036e129c25981e90ca2012c34a403780d2008401b819307f2017c02682b50406019437c89750d3a1a040b78245054612e2032c04d040601a4010803703260fe40e481d703de05bc25b84bf137a1b8c032867683df1a64032866a83af25d40104069804200dc1e682fd01b600a425e84b502de0ca43494037806e0134034820501b607ba034c03703ae036c03481d58da202e435486830ce6093c23d84b3005101a6026803703ae07240ea86e5137a12f425a816f00d1075e0fa81d503ae195a0fac0db0a9107be14786d2839f072436f81ef039e1a220f7c04d040a1bba0e7c9bd0976) (ReplayFast.packedGroup 6 0x35406e85c680bf00343e980070e1e1f340ed804b00871f6c01681ff0e72010c02ac1fb0fa9010e19f829907fa035420980dd0b91008e19f837707fa104c2e6400d801a07fc39c400d83fa1f640f987cf03f61f54003870f004601bc016842d001a01d43e88467011208bc04d400d8fb21f3c39c8061008607b400682830016268c008821f043609ec49c404380861ce43e78061004612f425f84b500aa021c3da821d049609643e681c700160bfc21189a90e16017a021c04100861ecc0d787cc80ab1f3c0d2844701ee03ec3d987b5035e08743e6824b038e131c005400d866601840d282e7004607b4141807310f21f343da8043061203ec043800d00aa11dc125835a80eb0ccc03081a5004612cc38681ed0fa20a0c03988790f9a1ed402180fb087d013602c8269009a0284092404d805a1f5411d842d0e72008c19e87cf00c2047403a804d013a116c3e8814108d2149c04d80870f6900be1f6871c801700bc005886d016e213c05a82bb0e5d00be05e88330fae02dc427802d017221a411f82da801700b414c80bd1066007443980b3016e213c01782f100de14b412281a1096211b4005830081671d6c3eb80b3005902f605b884f005a0314434823f0179031605b884f005a1f5c0a78977057621b205ec0b7109e00b411087d6816f02dc0ff81fb10da1d6c0f9885b07da1f5a05bc1fd10e502d64b587d68107056c20f8082816707fc427820310da02c612282da815f0f8c1c640ab8f7602ec02c85eb0b5e095c079819f0153128423185290bf502962f38607066216ea051c0ef01e6170a050c01d0185027e09d80b107e902661fb802c80bf057c02f4065864600e2024c19b093a147c06b4017892a012400b80d0809704a421182fd00ca030c075804b061e13d2049c20311490196211812900ca030a048c02707be0d12040c80910060894403406980d21d9a026c089009901ce12c8090808f0c2c192403784fa243a018c03100f216fa018c081006e00e430785f5008e05cc0bc87690bae00c430b829d0176180c19781ad000e0eca018c037007217d401885e90b66183c039861b05420834130853080e717d401b8039008e05e42eb8769026a020415580cd03ee05c2023c037007217d421a80310bd2020430a83a30c1e09b42d980ef033a097c49f84a10c360ddc24b81010192185a018c0810c2a00dc01c83a30c1e09b42d980ef0062175c1c085f502f224fa018c0310c36020430a803700720e8c307826d0bea097c0b98769089e02ac0b680470c2e1094067812a806310ec2fa83f10102185401b80390746183c13685b301de00c43b4893f06ee01ca01bc0810c2a183c301826b0bea065445285b301de007c2f180a50552185c01b860a810309f42fa80810c36024c3f2820b094605cc14d81dd0c2d024e01c809302e6014a049c5b301de17d4040861b0c1e0a841be8401083224fc13886028123072c0e682d91381020e1ed85d8806f039c0638036810309f41d34073818a1032032c009065d00c6018816c80bb0eac1ee404f806a013a02ac1a303e1011e099816a807317dc03c85c101e2186421b819f0c0a17dc30c84370b6a02043064031876e03fa015c82f047e1df200ac1190249002621e800903060a0424a801507260c3c4d4836f01d604b40ac811901050056004818302bd0026140837b0656125448a80130776229400a803902e60604004802b0276245418f897d0062265201cc01306f60cac4528015050214941ea83d905660c6c1d0837101d612541bd813b00260cac4528015122a0c7c1dd805500120ac415480310c4a18a430f8627033218aa018c2910676146c0da402b8a8206a41bf801b04ba087a004c4a907d214fc39d802b0ecd001e003803911660b4c181891900ba0124023800902ba05f404881ff0599002600380b9006200b401c8303123224540fd841304ce17541dc899900121f5a018c1fb000e00e445981811232060c1698495027605340c180b904ce1752004c87510da0554018400780720c0c48c800703f607fc049400783f600b448c82af02be245400383d7007222cc16882cf0606103c032803110da20c400487d480630ff4123862a801300b4018891900720c0c45982e5000e0eec032815f055e04241c2807308f621840cb880b00be002440d406590ee1f6c0fd81f303fe21c442e83ed0ebd001e0ff891902be0abc016803911660b4c181805d032e00fc2a985ab000e049404c818b0fb6207c0438064813324640af802d00720c0c48a809910e60a3441a4099923224540af82af0bb2107c0168099051a000204cc91902be00b448a87d710662034278899310c611ec137805f090e2164186881c812721bc43b802d01ba0ba412385bc80e71424270400780e61d6c39c875d024a024c04c83bf00e61d6c3a7874504aa11f422280070eae1d3c016897705761d6204cc0730eb61d1439c82ed12321d7c0a8810508fe140c0fd875907fa10540f9875281270c2c093873e80e71d1404980990eae0cbc039809f062a049c4c38124813f0dbc0ba40738e7224543a781d30ea20a24496812505fa049c0394099922a1d3c049802d077e108c3af82490ba9024e04980b7045a0cba049c15f05fa00b43ab8141122a1d3c11f873911fa24543a781d3125a1d42004c48b090e058c0988009022101ce3af87450782))) (q (ReplayFast.packedGroup 6 0x13c0c1804f000e000402080150042008c09484de80470084000872e8043010400383d0802b0fa4027400f80a2000401b400d806200642d785fb001a0152004c001005d001e00381ff0012003c1b580071316019c47c400f8012016c00e8041000e00b423983b902aa07ec20383ed0089002600481ff000d002600c8009003a049408c818300f2013c007812f01490026003800102be0dac182800f0a1e030a003c015000e0024025804f0082016c385834912021132004c007002a00840c083d3009600041bd809f07520022010c04100960aba00ac141000e012c0008015003a10e40be818312721c2c46a88d1004604644828125084e008427a402388b204fc0d48085116a00b200ac0070096057a004c041002a014a003c043000e00741c88001004600ac0c284f3077600bc005872f004e132424c80ed007e0c1c0898081001100ae0118043000e00741c881670302013c0208009076a00aa011c04300d6010401183b50131010e021800702ae05f40c1804f00ae06a42fe40438086001a02bc095083a234c22c404384d205f40c18079009e003c1d24007800e0004061805702be0ddc02c82690032177402182810071016600d804e80af000405d4009800200bc22680088047008c029c44d069100ae0168251012e212c0d5885e804700041a48061005d00262648802800f0004020806d005e20b400581e3069d0006003800900820164000806f00da024c02785af006201f400c4001892a00240028001009e25ac0118125008204644ae8278804700241a480408003008c24a842f000200240028041030200ac02585210722041c24184af0856022c016820f04a500ae000800900760102011c00900020104036802280030a0405c800900b2013c4b583e10001008e02c800100560b6a004c009003f060c03c8019007205cc02c804f0b7616bc05180a90a550026004815f06ee014c00d80190072013c02b83af0912124c2d7401b82be10f4140801f0726093405380230fc6006c02e818e801300241974057809e02aa00ac041029a13cc04c40118096016c02b81d9122a018c020801105f60ffa008c063003a0bfc1bd89a51166004400a813c80c70cbc17f806280af0cbc17f805b00ae018e0ff817f06f600740928119073e22ca02bc05b003a131c48a81b100820bec01780490772138c1798498809f00e403180708037016c4ce80688013229410180088033006400785f8803300642f8803100360eec1e485eb086601e42dc85ef06fa0a841e285230a3a134c24b851500ae02bc2f985e50552013a00cc0310b5a17ac00d85ed003209f40568265119a25241d882a90a19006e00d85f10072007c2ed85eb0b5a00c42f68065075d006e01c801b04fe1f9400f83e90946060c02084f30bd6077401b849512fa1fd414a4071865e002a031c3bb00c501b60a7802c80d7003c140839880d30564047804080b70abc0af804080af0e8c13680e0809f046414940418b9e174401885350b55008e46d804b0a49005e087804100b5003e158800f069a05c4034843b1302013c1b6805711e2145c0338079024a01bc00b84230bfa0ab41718601053a008a00bc00f069a05c4034812500ee10ec027851700ae108c478807900a2005c0c3406980d6047c103406584d60822031c065006101860f1800a807705340a083b5029a0abc01d8181063a0cbc030403b892a0abc0a0818502760b4c16f837b007500ae015800080c326640054001905a0004017405f82821ef202ac52912ae13e412d404f84fa0b02026c475009100660b281bf08090016002801d040207dc0fe834b069a2564157804f080608c2002c019050201b40fe8201009a0014027c623006216dc31285110c41013600e808e803300641aa801d009a0634485404d865e00661aa801d0032051c041401980aa0134027813b05b2007400c4055809a013c09d8373026e048448280e907e60b5a00cc0fd01820062027c08d003a02fa026c01d11fd012600187ca808705dc024403d80e2013c0344013802600f201dc013032100be0178719007607f4392403b805e1c640f9871d00861c0401d872107da1c3a01dc02f03f61c62017c70f036200bc4b582db0e5e00ec122802c80871c3c10181ff0e421c64058802c806b07fc397402f8e1e00d40178718806b0cbc387803505f2012c393804d0e0201541e9871702a2251c241847f095e140c06f87210402010c392405580961c9c38f823d05b61c3a026c04b0e4e1c3c026871f047a25040aa802c809b012c393832f0e1e0f4c10187170e420544131404380860b2c0dd83790685010e16a803b85761c82017c1ff03fa07ec0f987010e4a00bc39040238b7600e42f5846f0bcd003603c80a28007000c0fe87d8800700343e980070e1e008c01d81db03ca1f3400580030a3100ee0fd80230fa2010c0168089001a1f4c11480070e1e009418287d512ca1ce4216809b03e6119c18c87ce804700b400687d3007601343ed824103f607fc3ea80dd085a008a026c36900aa0c144b28739001a1f4c003870f053208ec06a80dd009a171c14381e50626002a01dc02d00c200ec47687cd00be002c00687d305ce001c387802d004a0fec3df81fb0faa076c19f87db00c6104c08b83fd00f618e43da87b313920dd2030c7390f9a07ec3ea800d0fa6001c38781db0476) (q (ReplayFast.packedGroup 4 0x2c00040078006016c0258013009e00340004003803a000c025870b001200ec00e8003065e012c1bd870b03020024008814d000e003c1d44007850a240401e83bb036a001a00ac05f011d004e00d8040800b0504002400f8282027a006c0ab0081002e0a083e0801326ac020400180021efa003c0010091000e0038141000602e424a8009009e0fa40c0803b0f7a022a004c001000600241dd8123001601243d9802d0066011a004c001000e050400180b9030a0584091800b00921f4c3d9802d041e0c2c08684a6800701e400180010099000e001802d0002001c0a0802f004a002c1c88049036e00243d98357012611c2004c029005d001e020801f0082060c0188019009e001c03785af00fe17ea001c0010005001e0208183009e1bf41ab8001001600bc00b87b28003000400e80148003001c034800102e600c40c1804f003216bc0e084a108c60032000c00902e6047c0188013004200644aa84a108c6003400080350022003c1d440138082013c0ff80128013002400ac00700d1002609280150012060c0a08127022a0cbc08c80190062000407a8559007201e42f385bb005e002c0c483e707ca0244176832107c6114440740098012010400a8013800e0d62004c3e90082002400a8125000e0d5c08d801305ca0c14264814a802b) (ReplayFast.packedGroup 1 0x18001000a0a0406140058002001c0028003092a048c1b7801500b5000602780070006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13854 : (runProg 6 (evenMask 217) (s13854,get4 s13854 0) p13854).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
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
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h30 h74 h76 h82 h84 h88 h94 h96 h102 h104 h106 h112
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u112 (R u79 (R u76 Z791 76) 79) 112)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u112 (R u104 (R u102 Z2058 102) 104) 112)
  have u100 := (R u112 (R u104 (R u102 Z2067 102) 104) 112)
  have u120 := (R u112 (R u104 (R u102 Z2070 102) 104) 112)
  have u72 := (R u112 (R u104 (R u102 Z2071 102) 104) 112)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u87 := (R (R (R u88 (R (R Z1233 u72 72) u84 84) 88) u96 96) u120 120)
  have u86 := (R (R (R u88 (R (R Z1234 u72 72) u84 84) 88) u96 96) u120 120)
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have u22 := (R u86 Z1076 86)
  have u23 := (R u87 Z1129 87)
  have good : Claims4 f s13854 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z7339,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u104 (R u102 Z1964 102) 104),(R Z3200 u30 30),(R (R (R Z5272 u20 20) u84 84) u100 100)⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z7758,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,(R u112 (R u76 Z2287 76) 112),Z3493,(R Z6163 u74 74)⟩,⟨(R u113 (R u65 Z857 65) 113),(R u113 Z2572 113),Z3810,(R (R Z6720 u30 30) u94 94)⟩,⟨(R u76 Z1430 76),Z2981,(R Z4568 u100 100),(R (R (R Z7118 u30 30) u74 74) u94 94)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z7588,(R u65 Z34 65),(R u65 Z34 65)⟩,Z2135,(R u127 Z3249 127),(R (R Z5535 u96 96) u106 106)⟩,⟨⟨Z484,Z7837,Z484,Z484⟩,Z2367,Z3618,Z6335⟩,⟨(R u88 (R u86 Z1106 86) 88),Z2652,Z3861,(R (R Z6835 u30 30) u94 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z3018,(R Z4684 u120 120),(R Z7158 u74 74)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z7682,(R u1 Z91 1),(R u1 Z91 1)⟩,Z2152,Z3318,(R (R Z5822 u103 103) u106 106)⟩,⟨(R (R u76 Z616 76) u80 80),(R u112 (R (R Z2503 u80 80) u111 111) 112),Z3666,(R (R Z6515 u30 30) u94 94)⟩,⟨Z1288,(R (R Z2776 u22 22) u38 38),(R Z4028 u72 72),Z6959⟩,⟨Z1770,Z3087,(R (R Z5071 u20 20) u84 84),(R Z7230 u82 82)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z7719 u30 30) u94 94),(R u1 Z201 1),(R u1 Z201 1)⟩,(R Z2237 u111 111),Z3392,Z6063⟩,⟨(R u15 Z731 15),(R u113 Z2537 113),Z3739,Z6611⟩,⟨Z1341,(R u49 Z2921 49),(R (R (R Z4228 u20 20) u84 84) u106 106),Z7023⟩,⟨Z1833,(R u63 Z3127 63),(R (R Z5241 u20 20) u84 84),(R Z7254 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z7348 u30 30) u94 94),(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z2002 u40 40),Z3220,(R (R (R (R Z5285 u20 20) u84 84) u103 103) u106 106)⟩,⟨⟨(R u1 Z415 1),Z7763,(R u1 Z415 1),(R u1 Z415 1)⟩,Z2327,Z3524,(R Z6211 u82 82)⟩,⟨(R Z888 u20 20),(R u49 Z2597 49),Z3826,(R Z6738 u74 74)⟩,⟨(R Z1471 u30 30),Z2990,(R Z4588 u100 100),(R (R (R Z7123 u30 30) u74 74) u94 94)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z7626,(R u1 Z39 1),(R u1 Z39 1)⟩,Z2140,(R u127 Z3257 127),(R (R Z5569 u106 106) u120 120)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z7850,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,(R u112 (R u102 Z2376 102) 112),Z3633,Z6455⟩,⟨(R u88 (R u87 Z1158 87) 88),(R (R Z2695 u84 84) u120 120),Z3868,Z6843⟩,⟨(R u113 (R u65 Z1695 65) 113),(R u127 Z3045 127),(R Z4728 u120 120),(R Z7166 u74 74)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z7691 u30 30) u94 94),(R u65 Z116 65),(R u65 Z116 65)⟩,Z2156,Z3324,Z5983⟩,⟨(R u15 Z634 15),(R u49 Z2515 49),Z3686,Z6539⟩,⟨Z1296,(R u86 Z2797 86),(R Z4160 u103 103),Z6978⟩,⟨Z1791,Z3096,(R Z5156 u100 100),(R Z7236 u82 82)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z7724 u30 30) u94 94),(R u65 Z238 65),(R u65 Z238 65)⟩,Z2242,Z3417,(R (R Z6103 u74 74) u82 82)⟩,⟨(R u79 Z748 79),(R u49 Z2543 49),Z3746,Z6655⟩,⟨Z1375,(R u113 Z2946 113),(R (R Z4246 u20 20) u84 84),(R (R Z7044 u74 74) u82 82)⟩,⟨(R Z1893 u38 38),(R u63 Z3140 63),(R (R (R Z5255 u20 20) u84 84) u120 120),(R Z7262 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7352 u30 30) u94 94),(R u65 Z21 65),(R u65 Z21 65)⟩,Z2105,(R Z3227 u94 94),(R (R (R Z5296 u20 20) u84 84) u106 106)⟩,⟨⟨(R u65 Z449 65),Z7768,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z2343 u111 111),Z3585,(R Z6227 u82 82)⟩,⟨(R Z941 u20 20),(R u113 Z2622 113),Z3831,(R Z6754 u82 82)⟩,⟨(R (R Z1497 u94 94) u95 95),Z3002,(R (R Z4640 u103 103) u120 120),(R (R (R Z7127 u30 30) u74 74) u94 94)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z7639 u30 30) u94 94),(R u1 Z43 1),(R u1 Z43 1)⟩,Z2144,(R u63 Z3268 63),(R (R (R Z5761 u100 100) u103 103) u106 106)⟩,⟨(R u79 Z551 79),(R u112 (R u102 Z2388 102) 112),Z3641,Z6475⟩,⟨Z1259,(R (R (R Z2699 u84 84) u100 100) u120 120),Z3879,(R (R Z6884 u74 74) u82 82)⟩,⟨Z1712,(R u127 Z3056 127),(R (R (R (R Z4777 u20 20) u72 72) u84 84) u106 106),(R Z7176 u82 82)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z7696 u30 30) u94 94),(R u65 Z127 65),(R u65 Z127 65)⟩,Z2193,Z3352,Z5999⟩,⟨Z669,(R u113 Z2526 113),Z3719,Z6559⟩,⟨Z1303,Z2860,(R Z4180 u120 120),(R (R Z6983 u30 30) u94 94)⟩,⟨(R Z1815 u100 100),Z3113,(R (R (R Z5225 u20 20) u84 84) u100 100),(R (R (R Z7242 u30 30) u82 82) u94 94)⟩⟩,⟨⟨⟨Z249,(R (R Z7729 u30 30) u94 94),Z249,Z249⟩,Z2256,Z3458,(R (R (R Z6127 u30 30) u74 74) u94 94)⟩,⟨(R u15 Z761 15),(R u49 Z2547 49),Z3763,Z6675⟩,⟨(R Z1393 u95 95),(R u113 Z2955 113),(R Z4432 u100 100),(R (R (R Z7057 u30 30) u74 74) u94 94)⟩,⟨(R Z1923 u103 103),(R u127 Z3154 127),(R (R (R Z5262 u20 20) u84 84) u96 96),(R Z7284 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z7583 u30 30) u94 94),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z2130 u106 106),(R u63 Z3237 63),(R (R (R Z5310 u20 20) u84 84) u120 120)⟩,⟨⟨(R Z480 u12 12),Z7788,(R Z480 u12 12),(R Z480 u12 12)⟩,Z2348,Z3614,Z6279⟩,⟨(R u87 (R u86 Z1051 86) 87),(R u113 Z2634 113),Z3849,(R (R Z6829 u30 30) u94 94)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z3014 u106 106),(R (R Z4664 u106 106) u120 120),(R Z7134 u74 74)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z7663,(R u65 Z65 65),(R u65 Z65 65)⟩,Z2148,(R u127 Z3291 127),(R Z5788 u100 100)⟩,⟨(R u76 Z611 76),(R u63 (R u15 Z2421 15) 63),Z3647,Z6487⟩,⟨Z1283,(R u113 Z2727 113),Z3885,(R (R (R Z6906 u30 30) u82 82) u94 94)⟩,⟨Z1736,(R u127 Z3063 127),(R (R (R Z5062 u20 20) u84 84) u96 96),(R Z7218 u82 82)⟩⟩,⟨⟨⟨Z141,(R (R Z7702 u30 30) u94 94),Z141,Z141⟩,Z2217,Z3375,Z6023⟩,⟨(R Z695 u30 30),(R u113 Z2531 113),Z3729,Z6587⟩,⟨(R (R (R Z1335 u74 74) u82 82) u94 94),(R (R Z2885 u24 24) u40 40),(R (R (R Z4215 u20 20) u84 84) u100 100),(R (R Z6988 u30 30) u94 94)⟩,⟨Z1826,Z3120,(R (R Z5233 u20 20) u84 84),(R (R (R Z7246 u30 30) u82 82) u94 94)⟩⟩,⟨⟨⟨(R u102 (R u86 Z293 86) 102),Z7736,(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,(R (R Z2268 u12 12) u48 48),Z3467,(R Z6147 u74 74)⟩,⟨(R u49 (R u1 Z830 1) 49),(R u49 Z2551 49),Z3773,Z6695⟩,⟨Z1407,Z2971,Z4492,(R Z7102 u74 74)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z3177,(R (R (R Z5267 u20 20) u84 84) u96 96),(R Z7292 u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z7343 u30 30) u94 94),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u104 (R u102 Z1965 102) 104),Z3208,(R (R (R (R Z5274 u20 20) u84 84) u100 100) u120 120)⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z7759,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,Z2295,Z3495,(R Z6195 u82 82)⟩,⟨(R (R Z885 u20 20) u22 22),(R u113 Z2573 113),Z3813,(R (R Z6731 u74 74) u82 82)⟩,⟨(R u76 Z1436 76),Z2984,(R Z4572 u100 100),(R (R (R Z7119 u30 30) u74 74) u94 94)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z7591,(R u1 Z36 1),(R u1 Z36 1)⟩,Z2137,(R u127 Z3250 127),(R (R Z5544 u100 100) u106 106)⟩,⟨⟨(R Z485 u12 12),Z7839,(R Z485 u12 12),(R Z485 u12 12)⟩,(R (R Z2369 u38 38) u48 48),Z3619,Z6411⟩,⟨(R u88 (R u86 Z1118 86) 88),Z2664,Z3863,(R (R Z6836 u30 30) u94 94)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R u63 Z3024 63),Z4692,(R Z7159 u74 74)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z7683,(R u1 Z92 1),(R u1 Z92 1)⟩,Z2153,Z3319,(R (R Z5829 u103 103) u120 120)⟩,⟨(R (R u76 (R Z617 u74 74) 76) u80 80),(R u49 Z2509 49),Z3670,(R (R Z6519 u30 30) u94 94)⟩,⟨Z1290,(R (R Z2778 u22 22) u38 38),(R (R Z4124 u20 20) u84 84),(R (R Z6960 u30 30) u94 94)⟩,⟨Z1786,Z3091,(R (R Z5138 u96 96) u100 100),(R Z7232 u82 82)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z7720 u30 30) u94 94),(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z2238 u111 111),Z3397,Z6071⟩,⟨(R u15 Z735 15),(R u113 Z2540 113),Z3741,Z6615⟩,⟨Z1343,(R u49 Z2932 49),(R (R Z4230 u20 20) u84 84),(R (R Z7041 u74 74) u82 82)⟩,⟨Z1834,(R u63 Z3128 63),(R (R (R Z5244 u20 20) u84 84) u120 120),(R Z7255 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z7349 u30 30) u94 94),(R u1 Z12 1),(R u1 Z12 1)⟩,Z2083,Z3224,(R (R (R (R Z5289 u20 20) u84 84) u103 103) u120 120)⟩,⟨⟨(R u1 Z426 1),Z7765,(R u1 Z426 1),(R u1 Z426 1)⟩,Z2328,Z3553,(R Z6215 u82 82)⟩,⟨(R Z889 u22 22),(R u49 Z2598 49),Z3828,(R Z6747 u74 74)⟩,⟨Z1490,Z2991,(R (R Z4624 u103 103) u106 106),(R (R (R Z7124 u30 30) u74 74) u94 94)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z7631,(R u1 Z40 1),(R u1 Z40 1)⟩,Z2141,(R u127 (R (R Z3263 u95 95) u111 111) 127),(R Z5571 u106 106)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z7852,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,(R u112 Z2377 112),Z3635,Z6459⟩,⟨(R u87 Z1167 87),(R (R (R Z2696 u84 84) u100 100) u120 120),Z3873,Z6851⟩,⟨(R u113 (R u65 Z1701 65) 113),(R u127 Z3049 127),(R (R (R Z4770 u20 20) u72 72) u84 84),(R Z7167 u74 74)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z7692 u30 30) u94 94),(R u65 Z117 65),(R u65 Z117 65)⟩,Z2189,Z3325,(R (R Z5987 u30 30) u94 94)⟩,⟨(R u79 Z648 79),(R u49 Z2518 49),Z3697,Z6547⟩,⟨Z1297,(R u102 (R u86 Z2798 86) 102),(R Z4164 u106 106),Z6979⟩,⟨(R (R Z1812 u100 100) u103 103),Z3108,(R (R Z5165 u103 103) u106 106),(R (R (R Z7238 u30 30) u82 82) u94 94)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z7726 u30 30) u94 94),(R u65 Z239 65),(R u65 Z239 65)⟩,Z2244,Z3418,(R Z6107 u74 74)⟩,⟨(R u79 Z751 79),(R u49 Z2544 49),Z3747,Z6659⟩,⟨(R Z1388 u95 95),(R u113 Z2947 113),(R (R Z4248 u20 20) u84 84),(R (R Z7048 u74 74) u82 82)⟩,⟨(R Z1894 u38 38),(R u127 Z3151 127),(R (R (R (R Z5258 u20 20) u84 84) u96 96) u100 100),(R Z7264 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z7434 u30 30) u94 94),(R u65 Z22 65),(R u65 Z22 65)⟩,Z2108,(R Z3228 u94 94),(R (R (R Z5297 u20 20) u84 84) u106 106)⟩,⟨⟨(R u65 Z450 65),Z7782,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z2344 u111 111),Z3591,Z6255⟩,⟨(R Z967 u84 84),(R u113 Z2623 113),Z3832,(R Z6763 u82 82)⟩,⟨(R Z1499 u95 95),Z3006,(R Z4648 u103 103),(R Z7131 u74 74)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z7640 u30 30) u94 94),(R u1 Z44 1),(R u1 Z44 1)⟩,Z2145,(R u63 Z3269 63),(R (R Z5762 u100 100) u103 103)⟩,⟨(R u79 Z556 79),(R u112 (R u102 Z2389 102) 112),Z3642,Z6477⟩,⟨Z1262,(R u49 Z2706 49),Z3880,(R (R (R Z6890 u30 30) u74 74) u94 94)⟩,⟨(R Z1733 u38 38),(R u127 Z3057 127),(R (R (R (R Z4781 u20 20) u72 72) u84 84) u120 120),(R (R (R Z7177 u30 30) u82 82) u94 94)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z7699 u30 30) u94 94),(R u65 Z128 65),(R u65 Z128 65)⟩,Z2198,Z3357,Z6011⟩,⟨Z682,(R u113 Z2527 113),Z3722,Z6563⟩,⟨Z1304,Z2870,(R (R Z4199 u20 20) u84 84),(R (R Z6984 u30 30) u94 94)⟩,⟨Z1820,Z3117,(R (R (R Z5227 u20 20) u84 84) u103 103),(R (R (R Z7243 u30 30) u82 82) u94 94)⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z7730 u30 30) u94 94),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,(R Z2263 u48 48),Z3462,(R Z6131 u74 74)⟩,⟨(R u15 Z766 15),(R u49 Z2548 49),Z3765,Z6679⟩,⟨Z1394,(R u113 Z2956 113),(R Z4444 u106 106),(R (R (R Z7096 u30 30) u74 74) u94 94)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R u127 Z3163 127),(R (R (R Z5263 u20 20) u84 84) u96 96),(R Z7286 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z7584 u30 30) u94 94),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z2131 u106 106),(R u63 Z3244 63),(R (R (R Z5311 u20 20) u84 84) u120 120)⟩,⟨⟨(R Z481 u12 12),Z7791,(R Z481 u12 12),(R Z481 u12 12)⟩,Z2354,Z3615,Z6283⟩,⟨(R u87 (R u86 Z1053 86) 87),(R u113 Z2636 113),Z3854,(R (R Z6830 u30 30) u94 94)⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z3015 u106 106),(R Z4668 u106 106),(R Z7136 u74 74)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z7665,(R u65 Z68 65),(R u65 Z68 65)⟩,Z2149,(R u127 (R u112 Z3293 112) 127),(R (R Z5817 u103 103) u106 106)⟩,⟨(R (R u76 (R Z612 u74 74) 76) u80 80),(R u112 (R u104 Z2491 104) 112),Z3661,(R (R Z6495 u30 30) u94 94)⟩,⟨Z1285,(R u113 Z2731 113),Z3886,(R Z6907 u82 82)⟩,⟨(R Z1737 u38 38),Z3071,(R (R (R Z5063 u20 20) u84 84) u100 100),(R Z7222 u82 82)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z7709 u30 30) u94 94),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,Z2224,Z3376,(R Z6031 u74 74)⟩,⟨(R (R Z721 u80 80) u94 94),(R u113 Z2532 113),Z3732,Z6591⟩,⟨(R (R Z1336 u82 82) u94 94),Z2912,(R (R (R Z4216 u20 20) u84 84) u100 100),(R (R Z6989 u30 30) u94 94)⟩,⟨Z1827,Z3121,(R (R (R Z5236 u20 20) u84 84) u96 96),(R (R (R Z7247 u30 30) u82 82) u94 94)⟩⟩,⟨⟨⟨(R u15 Z309 15),Z7738,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u112 Z2274 112),Z3488,(R Z6151 u74 74)⟩,⟨(R u49 (R u1 Z831 1) 49),(R u113 Z2568 113),Z3774,Z6703⟩,⟨(R (R Z1418 u12 12) u20 20),Z2976,Z4512,(R Z7104 u74 74)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z3182,(R (R (R (R Z5269 u20 20) u84 84) u100 100) u103 103),(R (R Z7321 u30 30) u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z7344 u30 30) u94 94),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u104 (R u102 Z1966 102) 104),Z3209,(R (R (R Z5275 u20 20) u84 84) u100 100)⟩,⟨⟨Z406,Z7760,Z406,Z406⟩,Z2300,Z3496,(R Z6199 u82 82)⟩,⟨(R (R Z886 u20 20) u22 22),(R u113 Z2575 113),Z3814,(R Z6735 u74 74)⟩,⟨(R (R Z1442 u84 84) u96 96),Z2988,(R (R Z4580 u100 100) u120 120),(R (R (R Z7120 u30 30) u74 74) u94 94)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z7596,(R u1 Z37 1),(R u1 Z37 1)⟩,Z2138,(R u127 Z3253 127),(R (R Z5559 u103 103) u106 106)⟩,⟨⟨(R u15 Z531 15),Z7841,(R u15 Z531 15),(R u15 Z531 15)⟩,(R (R Z2370 u38 38) u48 48),Z3620,Z6431⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R Z2671 u20 20),Z3864,(R (R Z6837 u30 30) u94 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R u63 Z3025 63),(R Z4700 u120 120),(R Z7162 u74 74)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z7688 u30 30) u94 94),(R u1 Z104 1),(R u1 Z104 1)⟩,Z2154,Z3320,(R Z5959 u74 74)⟩,⟨(R u15 Z621 15),(R u49 Z2510 49),Z3680,(R (R Z6527 u30 30) u94 94)⟩,⟨Z1291,(R u86 Z2788 86),Z4144,(R (R Z6971 u30 30) u94 94)⟩,⟨Z1787,Z3092,(R (R Z5149 u100 100) u103 103),(R Z7234 u82 82)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z7722 u30 30) u94 94),(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z2240 u111 111),Z3399,Z6087⟩,⟨(R u15 Z741 15),Z2541,Z3742,Z6619⟩,⟨Z1364,(R u113 Z2940 113),(R (R Z4232 u20 20) u84 84),(R (R (R (R Z7042 u30 30) u74 74) u82 82) u94 94)⟩,⟨Z1838,(R u63 Z3137 63),(R (R (R Z5247 u20 20) u84 84) u96 96),(R Z7256 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z7350 u30 30) u94 94),(R u1 Z18 1),(R u1 Z18 1)⟩,Z2084,(R Z3225 u94 94),(R (R (R Z5290 u20 20) u84 84) u103 103)⟩,⟨⟨(R u65 Z446 65),Z7766,(R u65 Z446 65),(R u65 Z446 65)⟩,Z2339,Z3560,(R Z6219 u82 82)⟩,⟨(R (R Z939 u20 20) u23 23),(R u49 Z2610 49),Z3829,(R Z6751 u82 82)⟩,⟨(R (R Z1495 u94 94) u95 95),Z2992,(R Z4628 u103 103),(R (R (R Z7125 u30 30) u74 74) u94 94)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z7633 u30 30) u94 94),(R u1 Z41 1),(R u1 Z41 1)⟩,Z2142,(R u63 Z3265 63),(R (R (R Z5725 u96 96) u103 103) u106 106)⟩,⟨(R u79 (R u76 Z545 76) 79),(R u112 Z2378 112),Z3637,Z6463⟩,⟨(R (R u87 Z1181 87) u95 95),(R (R Z2697 u84 84) u100 100),Z3874,Z6875⟩,⟨(R u113 (R u65 Z1704 65) 113),(R u127 Z3050 127),(R (R (R (R Z4773 u20 20) u72 72) u84 84) u96 96),(R Z7169 u74 74)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z7693 u30 30) u94 94),(R u65 Z118 65),(R u65 Z118 65)⟩,Z2191,Z3326,Z5991⟩,⟨(R u79 Z657 79),(R u49 Z2524 49),Z3701,Z6551⟩,⟨Z1298,(R u102 (R u86 Z2799 86) 102),Z4168,Z6980⟩,⟨(R (R Z1813 u100 100) u103 103),Z3111,(R Z5177 u106 106),(R (R (R Z7239 u30 30) u82 82) u94 94)⟩⟩,⟨⟨⟨Z244,(R (R Z7727 u30 30) u94 94),Z244,Z244⟩,Z2245,Z3420,(R Z6119 u74 74)⟩,⟨(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111),(R u49 Z2545 49),Z3749,Z6663⟩,⟨(R Z1390 u95 95),(R u113 Z2952 113),(R (R Z4252 u20 20) u84 84),(R (R Z7050 u74 74) u82 82)⟩,⟨(R Z1896 u38 38),(R u127 Z3152 127),(R (R (R (R Z5260 u20 20) u84 84) u96 96) u103 103),(R Z7278 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z7567 u30 30) u94 94),(R u65 Z23 65),(R u65 Z23 65)⟩,Z2109,(R Z3229 u94 94),(R (R (R Z5300 u20 20) u84 84) u120 120)⟩,⟨⟨(R u65 Z452 65),Z7783,(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z2345 u111 111),Z3596,Z6263⟩,⟨Z1023,(R u113 Z2624 113),Z3847,Z6817⟩,⟨(R u63 (R u15 Z1563 15) 63),Z3009,(R Z4652 u106 106),(R Z7132 u74 74)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z7641 u30 30) u94 94),(R u1 Z45 1),(R u1 Z45 1)⟩,Z2146,(R u63 Z3271 63),(R (R Z5763 u100 100) u103 103)⟩,⟨(R u79 Z557 79),(R u63 (R u15 Z2417 15) 63),Z3644,Z6479⟩,⟨Z1265,(R u49 Z2707 49),Z3881,(R Z6891 u74 74)⟩,⟨(R Z1734 u38 38),(R u127 Z3061 127),(R (R (R Z4782 u20 20) u72 72) u84 84),(R (R (R Z7216 u30 30) u82 82) u94 94)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z7700 u30 30) u94 94),(R u65 Z129 65),(R u65 Z129 65)⟩,Z2212,Z3359,Z6015⟩,⟨Z689,(R u113 Z2528 113),Z3725,Z6571⟩,⟨Z1308,(R (R Z2882 u24 24) u40 40),(R (R (R Z4212 u20 20) u84 84) u96 96),(R (R Z6986 u30 30) u94 94)⟩,⟨Z1821,Z3118,(R (R (R Z5228 u20 20) u84 84) u106 106),(R (R (R Z7244 u30 30) u82 82) u94 94)⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z7731 u30 30) u94 94),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,(R (R Z2264 u12 12) u48 48),Z3463,(R Z6135 u74 74)⟩,⟨(R u49 (R u1 Z821 1) 49),(R u49 Z2549 49),Z3769,Z6683⟩,⟨Z1395,(R u113 Z2958 113),(R Z4476 u100 100),(R Z7097 u74 74)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R u127 Z3165 127),(R (R (R (R Z5265 u20 20) u84 84) u96 96) u120 120),(R Z7290 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z7585 u30 30) u94 94),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z2133 u106 106),(R u63 Z3247 63),(R (R Z5312 u20 20) u84 84)⟩,⟨⟨(R Z482 u12 12),Z7816,(R Z482 u12 12),(R Z482 u12 12)⟩,Z2355,Z3616,Z6287⟩,⟨(R u86 Z1058 86),Z2645,Z3859,(R (R Z6831 u30 30) u94 94)⟩,⟨(R Z1629 u30 30),(R Z3016 u106 106),(R Z4672 u106 106),(R Z7141 u74 74)⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z7674,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,Z2150,(R u127 (R u112 Z3296 112) 127),(R (R Z5818 u103 103) u106 106)⟩,⟨(R (R u76 (R Z613 u74 74) 76) u80 80),(R u112 (R u104 Z2494 104) 112),Z3663,(R (R Z6499 u30 30) u94 94)⟩,⟨Z1286,(R u113 Z2745 113),(R (R Z4012 u72 72) u100 100),Z6920⟩,⟨(R (R Z1762 u100 100) u106 106),Z3085,(R (R (R Z5066 u20 20) u84 84) u106 106),(R Z7224 u82 82)⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R (R Z7711 u30 30) u94 94),(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,Z2229,Z3378,(R Z6035 u82 82)⟩,⟨(R (R (R Z723 u74 74) u80 80) u94 94),(R u113 Z2533 113),Z3733,Z6595⟩,⟨(R (R (R Z1339 u74 74) u82 82) u94 94),(R u49 Z2914 49),(R (R (R Z4222 u20 20) u84 84) u103 103),(R (R Z6990 u30 30) u94 94)⟩,⟨Z1828,Z3122,(R (R (R Z5237 u20 20) u84 84) u100 100),(R Z7248 u82 82)⟩⟩,⟨⟨⟨(R (R Z376 u24 24) u40 40),Z7754,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,(R u112 (R u76 Z2275 76) 112),Z3489,(R Z6155 u74 74)⟩,⟨(R u113 (R u65 Z853 65) 113),(R u113 Z2569 113),Z3794,(R Z6713 u74 74)⟩,⟨(R u76 Z1423 76),Z2977,(R (R Z4560 u100 100) u103 103),(R (R (R Z7107 u30 30) u74 74) u94 94)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z3194,(R (R (R (R Z5270 u20 20) u84 84) u100 100) u106 106),Z7335⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z7347 u30 30) u94 94),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u102 Z1975 102),Z3214,(R (R (R Z5276 u20 20) u84 84) u100 100)⟩,⟨⟨(R u1 Z414 1),Z7762,(R u1 Z414 1),(R u1 Z414 1)⟩,Z2318,Z3498,(R Z6203 u82 82)⟩,⟨(R (R Z887 u20 20) u22 22),Z2594,Z3823,(R (R (R Z6737 u30 30) u74 74) u94 94)⟩,⟨(R Z1470 u30 30),Z2989,(R Z4584 u100 100),(R (R (R Z7122 u30 30) u74 74) u94 94)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z7604,(R u1 Z38 1),(R u1 Z38 1)⟩,Z2139,(R u127 Z3254 127),(R Z5567 u106 106)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z7847,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,(R (R Z2372 u38 38) u48 48),Z3632,Z6439⟩,⟨(R u88 (R u87 Z1156 87) 88),(R (R Z2694 u100 100) u120 120),Z3866,(R (R Z6838 u30 30) u94 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R u63 Z3037 63),Z4708,(R Z7163 u74 74)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z7689 u30 30) u94 94),(R u65 Z115 65),(R u65 Z115 65)⟩,Z2155,Z3321,(R Z5963 u82 82)⟩,⟨(R u15 Z622 15),(R u49 Z2511 49),Z3683,(R (R Z6531 u30 30) u94 94)⟩,⟨Z1292,(R u102 Z2796 102),(R Z4152 u100 100),Z6976⟩,⟨Z1789,Z3094,(R (R Z5150 u100 100) u106 106),(R Z7235 u82 82)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z7723 u30 30) u94 94),(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z2241 u111 111),Z3412,Z6095⟩,⟨(R u79 Z747 79),(R u49 Z2542 49),Z3745,Z6623⟩,⟨Z1369,(R u113 Z2943 113),(R (R (R Z4242 u20 20) u84 84) u120 120),(R (R Z7043 u74 74) u82 82)⟩,⟨(R Z1892 u38 38),(R u63 Z3139 63),(R (R (R Z5248 u20 20) u84 84) u100 100),(R Z7260 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7351 u30 30) u94 94),(R u65 Z20 65),(R u65 Z20 65)⟩,Z2104,(R Z3226 u94 94),(R (R (R (R Z5295 u20 20) u84 84) u106 106) u120 120)⟩,⟨⟨(R u65 Z447 65),Z7767,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z2342 u111 111),Z3572,(R Z6223 u82 82)⟩,⟨(R (R Z940 u20 20) u23 23),(R u113 Z2621 113),Z3830,(R (R (R Z6753 u30 30) u82 82) u94 94)⟩,⟨(R (R Z1496 u94 94) u95 95),Z2998,(R Z4632 u103 103),(R (R (R Z7126 u30 30) u74 74) u94 94)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z7638 u30 30) u94 94),(R u1 Z42 1),(R u1 Z42 1)⟩,Z2143,(R u63 Z3266 63),(R (R Z5727 u96 96) u103 103)⟩,⟨(R u79 Z550 79),(R u102 Z2382 102),Z3639,Z6471⟩,⟨Z1235,(R (R (R Z2698 u84 84) u100 100) u120 120),Z3875,Z6878⟩,⟨(R u113 (R u65 Z1705 65) 113),(R u127 Z3051 127),(R (R (R (R Z4774 u20 20) u72 72) u84 84) u100 100),(R Z7171 u74 74)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z7694 u30 30) u94 94),(R u65 Z126 65),(R u65 Z126 65)⟩,Z2192,Z3351,Z5995⟩,⟨(R u79 Z660 79),(R u113 Z2525 113),Z3703,Z6555⟩,⟨Z1302,(R u63 Z2814 63),Z4172,(R (R Z6982 u30 30) u94 94)⟩,⟨(R (R Z1814 u100 100) u103 103),Z3112,(R (R (R Z5224 u20 20) u84 84) u96 96),(R (R (R Z7240 u30 30) u82 82) u94 94)⟩⟩,⟨⟨⟨Z247,(R (R Z7728 u30 30) u94 94),Z247,Z247⟩,Z2250,Z3456,(R Z6123 u74 74)⟩,⟨(R u15 Z760 15),(R u49 Z2546 49),Z3756,Z6667⟩,⟨(R Z1392 u95 95),(R u113 Z2953 113),(R Z4396 u106 106),(R Z7056 u74 74)⟩,⟨(R u102 Z1905 102),(R u127 Z3153 127),(R (R (R (R Z5261 u20 20) u84 84) u96 96) u106 106),(R Z7283 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z7578 u30 30) u94 94),(R u65 Z24 65),(R u65 Z24 65)⟩,Z2121,(R u63 Z3234 63),(R (R (R Z5304 u20 20) u84 84) u120 120)⟩,⟨⟨Z478,Z7784,Z478,Z478⟩,(R Z2347 u111 111),Z3613,Z6275⟩,⟨(R (R Z1046 u22 22) u23 23),(R u113 Z2632 113),Z3848,(R (R Z6818 u30 30) u94 94)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z3012 u106 106),(R Z4656 u106 106),(R Z7133 u74 74)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z7642 u30 30) u94 94),(R u65 Z62 65),(R u65 Z62 65)⟩,Z2147,(R u63 Z3273 63),(R (R Z5786 u100 100) u120 120)⟩,⟨(R u76 Z600 76),(R u63 (R u15 Z2420 15) 63),Z3645,Z6483⟩,⟨Z1282,(R u49 Z2719 49),Z3882,(R Z6905 u82 82)⟩,⟨(R Z1735 u38 38),(R u127 Z3062 127),(R (R Z4819 u72 72) u106 106),(R Z7217 u82 82)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z7701 u30 30) u94 94),(R u65 Z130 65),(R u65 Z130 65)⟩,Z2214,Z3372,Z6019⟩,⟨(R Z694 u30 30),(R u113 Z2530 113),Z3726,Z6583⟩,⟨Z1318,(R (R Z2884 u24 24) u40 40),(R (R (R Z4214 u20 20) u84 84) u100 100),(R (R Z6987 u30 30) u94 94)⟩,⟨Z1822,Z3119,(R (R (R Z5232 u20 20) u84 84) u120 120),(R (R (R Z7245 u30 30) u82 82) u94 94)⟩⟩,⟨⟨⟨(R u102 (R u86 Z292 86) 102),(R (R Z7732 u30 30) u94 94),(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,(R (R Z2265 u12 12) u48 48),Z3465,(R Z6139 u74 74)⟩,⟨(R u49 (R u1 Z827 1) 49),(R u49 Z2550 49),Z3771,Z6691⟩,⟨Z1401,Z2965,(R Z4484 u103 103),(R Z7098 u74 74)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R u127 Z3166 127),(R (R (R Z5266 u20 20) u84 84) u96 96),(R Z7291 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z7587 u30 30) u94 94),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z2134 u106 106),(R u127 Z3248 127),(R Z5514 u106 106)⟩,⟨⟨(R Z483 u12 12),Z7836,(R Z483 u12 12),(R Z483 u12 12)⟩,Z2358,Z3617,Z6311⟩,⟨(R u88 (R u86 Z1105 86) 88),Z2647,Z3860,(R (R Z6834 u30 30) u94 94)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z3017 u106 106),Z4676,(R Z7144 u74 74)⟩⟩,⟨⟨⟨Z88,Z7676,Z88,Z88⟩,Z2151,Z3317,(R (R (R Z5820 u103 103) u106 106) u120 120)⟩,⟨(R (R u76 (R Z614 u74 74) 76) u80 80),(R u112 (R u104 Z2497 104) 112),Z3665,(R (R Z6503 u30 30) u94 94)⟩,⟨Z1287,Z2753,(R (R Z4024 u72 72) u106 106),(R (R Z6921 u30 30) u94 94)⟩,⟨Z1765,Z3086,(R (R (R Z5070 u20 20) u84 84) u120 120),(R (R (R Z7227 u30 30) u82 82) u94 94)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z7718 u30 30) u94 94),(R u1 Z200 1),(R u1 Z200 1)⟩,(R Z2236 u111 111),Z3380,(R (R Z6059 u30 30) u94 94)⟩,⟨(R u15 Z728 15),(R u113 Z2534 113),Z3735,Z6607⟩,⟨(R (R (R Z1340 u74 74) u82 82) u94 94),(R u49 Z2920 49),(R (R (R Z4226 u20 20) u84 84) u106 106),(R (R Z6991 u30 30) u94 94)⟩,⟨Z1832,Z3123,(R (R (R Z5240 u20 20) u84 84) u106 106),(R Z7252 u82 82)⟩⟩,⟨⟨⟨(R (R Z377 u24 24) u40 40),Z7755,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,(R u76 Z2278 76),Z3491,(R Z6159 u74 74)⟩,⟨(R u113 (R u65 Z856 65) 113),(R u113 Z2570 113),Z3799,(R Z6714 u82 82)⟩,⟨Z1424,Z2978,(R (R Z4564 u100 100) u106 106),(R Z7115 u74 74)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z3199 u30 30),(R (R (R Z5271 u20 20) u84 84) u100 100),Z7337⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13854 ok13854)
