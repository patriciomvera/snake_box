import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s33668 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522881) (lf 945849385739436068) (lf 57349)) (node (lf 88859811084653856798556166) (lf 105557411430416) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1044953874094915720) (lf 963883578008715342) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16175177963) (lf 1044957722250641476) (lf 16175177963) (lf 16175177963))) (node (node (lf 2885787659) (lf 3441009) (lf 8560199068592405823526) (lf 2885787659)) (node (lf 7315267597) (lf 15033171984) (lf 7315267597) (lf 7315267597)) (node (lf 12470512453668770955282) (lf 122604942032908) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8121131109) (lf 7969624018563054534664) (lf 8121131109) (lf 8121131109))) (node (node (lf 1220629) (lf 119857706909720) (lf 1044946171204288560) (lf 1220629)) (node (lf 1499191) (lf 92369446043676) (lf 1499191) (lf 1499191)) (node (lf 15101305051) (lf 122606955348004) (lf 15101305051) (lf 15101305051)) (node (lf 17249050861) (lf 9002677717688710758412) (lf 17249050861) (lf 17249050861))) (node (node (lf 10537361549) (lf 963875884313002048) (lf 10537361549) (lf 10537361549)) (node (lf 12886425756) (lf 864786794020339758) (lf 12886425756) (lf 12886425756)) (node (lf 6778560549) (lf 1062954526829281322) (lf 6778560549) (lf 6778560549)) (node (lf 3211529) (lf 882786895388770324) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335435) (lf 3244363) (lf 134148203610148) (lf 1335435)) (node (lf 26940786663461) (lf 783718697226534928) (lf 26940786663461) (lf 26940786663461)) (node (lf 120410416439435) (lf 131956428636256) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943823) (lf 1098987173548294214) (lf 16040943823) (lf 16040943823))) (node (node (lf 1140957195) (lf 3391869) (lf 1062942977795948586) (lf 1140957195)) (node (lf 855780147877691534) (lf 85769960259608) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 103367511432038939215151126) (lf 122604942393356) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781975) (lf 801715503818375176) (lf 16577781975) (lf 16577781975))) (node (node (lf 5838659603) (lf 981874339434151964) (lf 1062977062656868400) (lf 5838659603)) (node (lf 9076653869361651925158) (lf 131951865233436) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843423) (lf 12818448420) (lf 1843423) (lf 1843423)) (node (lf 974943) (lf 8560036924712169029644) (lf 974943) (lf 974943))) (node (node (lf 221207) (lf 113262784872526) (lf 221207) (lf 221207)) (node (lf 11806492703664705568800) (lf 7600923349557583544374) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577798375) (lf 14965932080) (lf 16577798375) (lf 16577798375)) (node (lf 3490073) (lf 828743699055116308) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9463472261) (lf 3359063) (lf 1062957271447273508) (lf 9463472261)) (node (lf 31339370061833) (lf 981880382318559248) (lf 31339370061833) (lf 31339370061833)) (node (lf 1062970471896088716) (lf 122605479125012) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 111225344864161882050265136) (lf 127558314950736) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 927837190347636870) (lf 13086425104) (lf 828760191729549360) (lf 927837190347636870)) (node (lf 7583834161) (lf 864791188308672536) (lf 7583834161) (lf 7583834161)) (node (lf 66526963769431) (lf 860278798225293332) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643749955258445145505848) (lf 8560036922513145774088) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 84628054252196339615170568) (lf 1135014319756378152) (lf 1044936275599687736) (lf 84628054252196339615170568)) (node (lf 8120639529) (lf 102265856147496) (lf 8120639529) (lf 8120639529)) (node (lf 1153045214564909216) (lf 134148203995172) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 1827007) (lf 990868890009862156) (lf 1827007) (lf 1827007))) (node (node (lf 1237135) (lf 983107) (lf 1237135) (lf 1237135)) (node (lf 178125514752004) (lf 9298239977124063477814) (lf 178125514752004) (lf 178125514752004)) (node (lf 13282196226605860028456) (lf 882810542271004722) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3391789) (lf 8707664924895688933396) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13355835527) (lf 3490145) (lf 1099008059235991588) (lf 13355835527)) (node (lf 7181033515) (lf 1080966172666970128) (lf 7181033515) (lf 7181033515)) (node (lf 1071978770998018190) (lf 105012487913480) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8255332403) (lf 1062970465587028060) (lf 8255332403) (lf 8255332403))) (node (node (lf 1812111379) (lf 123156241842192) (lf 1044936275599491120) (lf 1812111379)) (node (lf 1089973376418857106) (lf 113257751363608) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 121510733373595) (lf 1004413777510744084) (lf 121510733373595) (lf 121510733373595)) (node (lf 2072701) (lf 828737103596027912) (lf 2072701) (lf 2072701))) (node (node (lf 14698111123) (lf 1080963977066709046) (lf 14698111123) (lf 14698111123)) (node (lf 67623924883483) (lf 138549740404776) (lf 67623924883483) (lf 67623924883483)) (node (lf 1892515) (lf 1062972118746890278) (lf 1892515) (lf 1892515)) (node (lf 17248952545) (lf 9002902897670079692812) (lf 17248952545) (lf 17248952545))) (node (node (lf 6510092321) (lf 1080987063388209187) (lf 6510092321) (lf 6510092321)) (node (lf 14430036103) (lf 12885884992) (lf 14430036103) (lf 14430036103)) (node (lf 16846266603) (lf 1004418177973239864) (lf 16846266603) (lf 16846266603)) (node (lf 3424567) (lf 9003074038853966594068) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 155655) (lf 3227973) (lf 1098971775351734308) (lf 155655)) (node (lf 96218610196615) (lf 123151744958480) (lf 96218610196615) (lf 96218610196615)) (node (lf 58829979639883) (lf 9298167932724164952142) (lf 58829979639883) (lf 58829979639883)) (node (lf 16980517101) (lf 909835982755938374) (lf 16980517101) (lf 16980517101))) (node (node (lf 5033517067) (lf 3539313) (lf 9002983976757023670310) (lf 5033517067)) (node (lf 1351139264657915916) (lf 1080981565829988368) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 133605361344659) (lf 1004396184787566604) (lf 133605361344659) (lf 133605361344659)) (node (lf 16913441010) (lf 666607514057605128) (lf 16913441010) (lf 16913441010))) (node (node (lf 1946329093) (lf 131954482479128) (lf 120952453726256) (lf 1946329093)) (node (lf 93696104730989123407855654) (lf 783712105122873372) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14832853149) (lf 105015306240036) (lf 14832853149) (lf 14832853149)) (node (lf 16980549853) (lf 801717702841630732) (lf 16980549853) (lf 16980549853))) (node (node (lf 121506840682645) (lf 1080971125838446656) (lf 121506840682645) (lf 121506840682645)) (node (lf 16913006748) (lf 117659421818926) (lf 16913006748) (lf 16913006748)) (node (lf 16443613413) (lf 1098971775352168490) (lf 16443613413) (lf 16443613413)) (node (lf 3375377) (lf 1044916484390027284) (lf 3375377) (lf 3375377)))) (node (node (node (lf 7158066364012550996100) (lf 3359055) (lf 97861903990820) (lf 7158066364012550996100)) (node (lf 31339370061863) (lf 927833887449874448) (lf 31339370061863) (lf 31339370061863)) (node (lf 13624713357) (lf 138554572243056) (lf 13624713357) (lf 13624713357)) (node (lf 16040714415) (lf 1004418179181199434) (lf 16040714415) (lf 16040714415))) (node (node (lf 10537246859) (lf 3539325) (lf 9002812842170206535722) (lf 10537246859)) (node (lf 8781505959233624260750) (lf 927833887449874456) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804250415315) (lf 1004423672578670604) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528440393833) (lf 909801896485879816) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14429642899) (lf 1134996726765027356) (lf 7969822200036403380274) (lf 14429642899)) (node (lf 1515577) (lf 981870488727535644) (lf 1515577) (lf 1515577)) (node (lf 1843297) (lf 122609640030244) (lf 1843297) (lf 1843297)) (node (lf 2105583) (lf 6789167508031340363788) (lf 2105583) (lf 2105583))) (node (node (lf 516119) (lf 14362894422) (lf 516119) (lf 516119)) (node (lf 17248559289) (lf 113261912113206) (lf 17248559289) (lf 17248559289)) (node (lf 16040911015) (lf 122610042732592) (lf 16040911015) (lf 16040911015)) (node (lf 3391773) (lf 81369229557780) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221601413) (lf 3227993) (lf 1044946171204288548) (lf 13221601413)) (node (lf 101716168335497) (lf 1135002771930857488) (lf 101716168335497) (lf 101716168335497)) (node (lf 61028331806795) (lf 666607518017028104) (lf 61028331806795) (lf 61028331806795)) (node (lf 132507192107241) (lf 1044950569250971730) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 26939175854089) (lf 100066497314832) (lf 972875381952888880) (lf 26939175854089)) (node (lf 62126769446929) (lf 1080963973643681816) (lf 62126769446929) (lf 62126769446929)) (node (lf 1549304248956297302) (lf 1004396185324437524) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 8389615675) (lf 801715503818473480) (lf 8389615675) (lf 8389615675))) (node (node (lf 3959660571) (lf 13087653934) (lf 9002983986652628320312) (lf 3959660571)) (node (lf 66524816023577) (lf 8855301938875533361192) (lf 66524816023577) (lf 66524816023577)) (node (lf 843843) (lf 860285396503117862) (lf 843843) (lf 843843)) (node (lf 8658067569) (lf 8707664920497642422284) (lf 8658067569) (lf 8658067569))) (node (node (lf 1826959) (lf 16912449603) (lf 1826959) (lf 1826959)) (node (lf 1876165) (lf 123157785346106) (lf 1876165) (lf 1876165)) (node (lf 16175145189) (lf 122607492530226) (lf 16175145189) (lf 16175145189)) (node (lf 3359023) (lf 9002839851673342902292) (lf 3359023) (lf 3359023)))) (node (node (node (lf 7305658333200028598407) (lf 3309923) (lf 828753594659766310) (lf 7305658333200028598407)) (node (lf 1053944579064422562) (lf 1008911876090232848) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 62127843434513) (lf 1004423672310235144) (lf 62127843434513) (lf 62127843434513)) (node (lf 16443662547) (lf 1062977062656868447) (lf 16443662547) (lf 16443662547))) (node (node (lf 5570256915) (lf 13087211536) (lf 972885277557686320) (lf 5570256915)) (node (lf 7852204083) (lf 16107044888) (lf 7852204083) (lf 7852204083)) (node (lf 9224371956933029675162) (lf 1004423673115541524) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14020102025499227619420) (lf 972852292208951304) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 51129237069837) (lf 1135014320695902262) (lf 51129237069837) (lf 51129237069837)) (node (lf 11585104751532957843482) (lf 1080956277599633448) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1990851) (lf 122606955397162) (lf 1990851) (lf 1990851)) (node (lf 3162371) (lf 1062926485121794060) (lf 3162371) (lf 3162371))) (node (node (lf 123158188531868) (lf 123156242038880) (lf 123158188531868) (lf 123158188531868)) (node (lf 15637995717) (lf 8855446067257749012544) (lf 15637995717) (lf 15637995717)) (node (lf 16040943787) (lf 1062972119954849848) (lf 16040943787) (lf 16040943787)) (node (lf 3359035) (lf 882796790993436708) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 108856349163556) (lf 1204357)) (node (lf 100617059360903) (lf 756690501989793808) (lf 100617059360903) (lf 100617059360903)) (node (lf 12175328513094792527882) (lf 123159664394326) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584211023) (lf 1004418178912763974) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624254603) (lf 3408249) (lf 828755793683021866) (lf 13624254603)) (node (lf 25841409253391) (lf 119854821228560) (lf 25841409253391) (lf 25841409253391)) (node (lf 1089990970752647314) (lf 860285394758287372) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2023543) (lf 7231790284410349322248) (lf 2023543) (lf 2023543))) (node (node (lf 10470203538) (lf 878294296783290396) (lf 1062964968028782640) (lf 10470203538)) (node (lf 101717107957911) (lf 105563585773596) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103322218653) (lf 107758515421220) (lf 139103322218653) (lf 139103322218653)) (node (lf 1056887) (lf 76971182948364) (lf 1056887) (lf 1056887))) (node (node (lf 121506572181645) (lf 13826023502) (lf 121506572181645) (lf 121506572181645)) (node (lf 516143) (lf 11677925422) (lf 516143) (lf 516143)) (node (lf 1892455) (lf 107764957872176) (lf 1892455) (lf 1892455)) (node (lf 3490065) (lf 9002758786880050085908) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2483101701) (lf 3178833) (lf 882806686598234148) (lf 2483101701)) (node (lf 57728185999399) (lf 1008898681950502928) (lf 57728185999399) (lf 57728185999399)) (node (lf 15906611397) (lf 981902374564741206) (lf 15906611397) (lf 15906611397)) (node (lf 62129856946257) (lf 1044957722653294666) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 3154255887) (lf 3441023) (lf 9002839863767970807850) (lf 3154255887)) (node (lf 7583703087) (lf 1008898681950502936) (lf 7583703087) (lf 7583703087)) (node (lf 135804116164807) (lf 1062926485121916940) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528306077753) (lf 990866690986508296) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 963870385950048390) (lf 13087604776) (lf 9002920932959310135346) (lf 963870385950048390)) (node (lf 8120639543) (lf 95668786282536) (lf 8120639543) (lf 8120639543)) (node (lf 106389051217826615441096736) (lf 122610311200804) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 2056431) (lf 9002776796880513089548) (lf 2056431) (lf 2056431))) (node (node (lf 1319063) (lf 15033720928) (lf 1319063) (lf 1319063)) (node (lf 614467) (lf 131953610063926) (lf 614467) (lf 614467)) (node (lf 9076870068535266164902) (lf 129749620351024) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522845) (lf 1062930883168043028) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617319431) (lf 3490139) (lf 129749620490276) (lf 2617319431)) (node (lf 101166412513416) (lf 12214255632) (lf 101166412513416) (lf 101166412513416)) (node (lf 100949364644899552838074382) (lf 1004393985495842824) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507124990184) (lf 1099000918718709842) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 44531361882121) (lf 107215269134352) (lf 1098976173398310960) (lf 44531361882121)) (node (lf 7717969971) (lf 12885426200) (lf 7717969971) (lf 7717969971)) (node (lf 1794139) (lf 860285395295158292) (lf 1794139) (lf 1794139)) (node (lf 16980599003) (lf 972852292208689160) (lf 16980599003) (lf 16980599003))) (node (node (lf 6107127819) (lf 864791194952532022) (lf 9002983994349209714758) (lf 6107127819)) (node (lf 105565532897448) (lf 8265069178910537269288) (lf 105565532897448) (lf 105565532897448)) (node (lf 1892581) (lf 1004411579695415334) (lf 1892581) (lf 1892581)) (node (lf 8658034785) (lf 7969822179145682452492) (lf 8658034785) (lf 8658034785))) (node (node (lf 2214830097) (lf 1008923977362178134) (lf 2214830097) (lf 2214830097)) (node (lf 12027736550504854511682) (lf 113262583201856) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1080992019110461608) (lf 1044940128856637490) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3522863) (lf 1044916484390387732) (lf 3522863) (lf 3522863)))) (node (node (node (lf 22541666230281) (lf 3228009) (lf 972868784883105830) (lf 22541666230281)) (node (lf 3288686629) (lf 13825064976) (lf 3288686629) (lf 3288686629)) (node (lf 1513271052884099088) (lf 1062924286098661384) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16846315731) (lf 1099005867393450088) (lf 16846315731) (lf 16846315731))) (node (node (lf 12013707411) (lf 100066497314840) (lf 108857020432432) (lf 12013707411)) (node (lf 3825508373) (lf 1008923970718318616) (lf 3825508373) (lf 3825508373)) (node (lf 68725987057755) (lf 1062930883168428052) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599029) (lf 666609713080860684) (lf 16980599029) (lf 16980599029))) (node (node (lf 85837127537679366701088780) (lf 13087752250) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12550758555) (lf 8855256906177794457646) (lf 12550758555) (lf 12550758555)) (node (lf 1876069) (lf 891817740988891178) (lf 1876069) (lf 1876069)) (node (lf 3227907) (lf 8707836057283482812428) (lf 3227907) (lf 3227907))) (node (node (lf 417827) (lf 131952335061104) (lf 417827) (lf 417827)) (node (lf 15637995657) (lf 119860592590926) (lf 15637995657) (lf 15637995657)) (node (lf 9224444023324234301610) (lf 1004411581708681284) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3506491) (lf 990883183660941348) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204359) (lf 3293511) (lf 118753161773092) (lf 1204359)) (node (lf 8486285992611741450374) (lf 10469212176) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13893197963) (lf 123159932829786) (lf 13893197963) (lf 13893197963)) (node (lf 16175194347) (lf 1044943972181205062) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624369291) (lf 3539321) (lf 93463857463338) (lf 13624369291)) (node (lf 96218744414351) (lf 131949449314320) (lf 96218744414351) (lf 96218744414351)) (node (lf 65426915254355) (lf 1004410478438940684) (lf 65426915254355) (lf 65426915254355)) (node (lf 7986798647) (lf 9002677715489687502856) (lf 7986798647) (lf 7986798647))) (node (node (lf 1237015) (lf 927831143905607708) (lf 1062968266563715120) (lf 1237015)) (node (lf 100617327796375) (lf 927827293198991388) (lf 100617327796375) (lf 100617327796375)) (node (lf 794719) (lf 122608834625572) (lf 794719) (lf 794719)) (node (lf 1007735) (lf 1098955282677268492) (lf 1007735) (lf 1007735))) (node (node (lf 270363) (lf 1008919579315667022) (lf 270363) (lf 270363)) (node (lf 1564847) (lf 8855446057362144362542) (lf 1564847) (lf 1564847)) (node (lf 7986798663) (lf 111057050353712) (lf 7986798663) (lf 7986798663)) (node (lf 3375385) (lf 7969759133148945661972) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630618117) (lf 3293521) (lf 1044936275599491108) (lf 4630618117)) (node (lf 57727649128485) (lf 819750793317302288) (lf 57727649128485) (lf 57727649128485)) (node (lf 129757137682628) (lf 1008926171352268890) (lf 129757137682628) (lf 129757137682628)) (node (lf 70926084153425) (lf 1099000918181838922) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 13892706443) (lf 10939293712) (lf 8117540263416377835562) (lf 13892706443)) (node (lf 4362477609) (lf 864786790262095896) (lf 4362477609) (lf 4362477609)) (node (lf 9076798002144061571222) (lf 1099000914021089292) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 113643749955258445950943320) (lf 747672308155727880) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 48932092846101) (lf 1080956280485314600) (lf 9003074055346641010738) (lf 48932092846101)) (node (lf 4362543145) (lf 9297942731852075089960) (lf 4362543145) (lf 4362543145)) (node (lf 1153045214564942040) (lf 129755190755364) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 2023647) (lf 891789696731316236) (lf 2023647) (lf 2023647))) (node (node (lf 1269911) (lf 16107044931) (lf 1269911) (lf 1269911)) (node (lf 1663171) (lf 8265123229802647207990) (lf 1663171) (lf 1663171)) (node (lf 13282196226605860044900) (lf 134153237332016) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3490079) (lf 7305712375291212873748) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10134560903) (lf 3375457) (lf 1062968266563715108) (lf 10134560903)) (node (lf 127555698237576) (lf 100063611633680) (lf 127555698237576) (lf 127555698237576)) (node (lf 131405532684431) (lf 1004411577682149384) (lf 131405532684431) (lf 131405532684431)) (node (lf 1990771) (lf 1062972122102333528) (lf 1990771) (lf 1990771))) (node (node (lf 82209907429036952849072140) (lf 1597456) (lf 101160438923312) (lf 82209907429036952849072140)) (node (lf 133603213598867) (lf 13825064984) (lf 133603213598867) (lf 133603213598867)) (node (lf 51133398212635) (lf 882786897200971796) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846250203) (lf 1098953083654111240) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537361547) (lf 13087719478) (lf 10537361547) (lf 10537361547)) (node (lf 12886417576) (lf 119858042454056) (lf 12886417576) (lf 12886417576)) (node (lf 1876131) (lf 1004421475300212774) (lf 1876131) (lf 1876131)) (node (lf 8657838145) (lf 7969876222341210996748) (lf 8657838145) (lf 8657838145))) (node (node (lf 4362346521) (lf 1008926176385433690) (lf 4362346521) (lf 4362346521)) (node (lf 14430101703) (lf 117660629778496) (lf 14430101703) (lf 14430101703)) (node (lf 7449960523) (lf 1099000916571226162) (lf 7449960523) (lf 7449960523)) (node (lf 3391797) (lf 8707836061681529323540) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11342520453) (lf 3260781) (lf 9002812839971183280166) (lf 11342520453)) (node (lf 7315218469) (lf 113257751363600) (lf 7315218469) (lf 7315218469)) (node (lf 50033618214931) (lf 666609717040283660) (lf 50033618214931) (lf 50033618214931)) (node (lf 2007157) (lf 630578717038575624) (lf 2007157) (lf 2007157))) (node (node (lf 12013756563) (lf 113262784528408) (lf 1062958370958917680) (lf 12013756563)) (node (lf 1387139474911428628) (lf 1080987063388209176) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 1567320846489067610) (lf 91263693275172) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 141304224719085) (lf 666609716033650700) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10478164982626875768844) (lf 102265521111098) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 12953542813) (lf 8855274920576303972398) (lf 12953542813) (lf 12953542813)) (node (lf 7047258149) (lf 1004421475568648234) (lf 7047258149) (lf 7047258149)) (node (lf 3318163) (lf 747678904554389524) (lf 3318163) (lf 3318163))) (node (node (lf 335909) (lf 85763786211344) (lf 335909) (lf 335909)) (node (lf 15638143113) (lf 138552290541646) (lf 15638143113) (lf 15638143113)) (node (lf 8389533805) (lf 990899676537126980) (lf 8389533805) (lf 8389533805)) (node (lf 3408193) (lf 93461709930532) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 90117) (lf 3547567) (lf 972870983906312228) (lf 90117)) (node (lf 88859811120682653817520134) (lf 113254932348944) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127557845958792) (lf 8855419053356566134862) (lf 127557845958792) (lf 127557845958792)) (node (lf 16980484331) (lf 1062957271447494724) (lf 16980484331) (lf 16980484331))) (node (node (lf 5033271307) (lf 3457393) (lf 972868784883367974) (lf 5033271307)) (node (lf 7315169293) (lf 16107044880) (lf 7315169293) (lf 7315169293)) (node (lf 133605361377491) (lf 860278797688422412) (lf 133605361377491) (lf 133605361377491)) (node (lf 13724936103172250681444) (lf 8117197971152999383048) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1946329107) (lf 123156241842200) (lf 1098989367538040880) (lf 1946329107)) (node (lf 30239992635415) (lf 8855193845887406506012) (lf 30239992635415) (lf 30239992635415)) (node (lf 139103322218715) (lf 12818186276) (lf 139103322218715) (lf 139103322218715)) (node (lf 17249050845) (lf 747674506507878412) (lf 17249050845) (lf 17249050845))) (node (node (lf 14832345243) (lf 981890282822516800) (lf 14832345243) (lf 14832345243)) (node (lf 16913006778) (lf 113261375242286) (lf 16913006778) (lf 16913006778)) (node (lf 15906709733) (lf 1062942977796333610) (lf 15906709733) (lf 15906709733)) (node (lf 3293449) (lf 891794094777729044) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597579) (lf 3260747) (lf 828760191729549348) (lf 1597579)) (node (lf 31338833174565) (lf 819747494782369808) (lf 31338833174565) (lf 31338833174565)) (node (lf 8634058124478159274122) (lf 15033368672) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943791) (lf 1098987168514957382) (lf 16040943791) (lf 16040943791))) (node (node (lf 1140957189) (lf 3416479) (lf 1098971775351783466) (lf 1140957189)) (node (lf 1071961176664260774) (lf 783718697226534936) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 103367511432038939215052822) (lf 945832893937762316) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577781943) (lf 828737101985251336) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838659591) (lf 1008895937198424092) (lf 1099005860212703280) (lf 5838659591)) (node (lf 9076653869361651925142) (lf 10469965852) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827035) (lf 14965932068) (lf 1827035) (lf 1827035)) (node (lf 115457138689183988937637950) (lf 8707610877302113878028) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 221199) (lf 1135020366734786638) (lf 221199) (lf 221199)) (node (lf 11806492703664705503264) (lf 8265006136212335362102) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 15638257863) (lf 115455096930352) (lf 15638257863) (lf 15638257863)) (node (lf 3522841) (lf 882786895388868628) (lf 3522841) (lf 3522841)))) (node (node (node (lf 10000343173) (lf 3424599) (lf 1098986069003108388) (lf 10000343173)) (node (lf 57728186064937) (lf 1008901980485435408) (lf 57728186064937) (lf 57728186064937)) (node (lf 129757137633420) (lf 14965792816) (lf 129757137633420) (lf 129757137633420)) (node (lf 111225898279995991998988336) (lf 129757338239056) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 9346855575561) (lf 89620666875920) (lf 882803388063301680) (lf 9346855575561)) (node (lf 7583703057) (lf 927841584031383576) (lf 7583703057) (lf 7583703057)) (node (lf 53332287348761) (lf 1004393986301149204) (lf 53332287348761) (lf 53332287348761)) (node (lf 113643749955257345633878072) (lf 765686706665242632) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 84628054252200188107210760) (lf 11677319203) (lf 1062950674377605176) (lf 84628054252200188107210760)) (node (lf 8120639513) (lf 837761897721184296) (lf 8120639513) (lf 8120639513)) (node (lf 843877) (lf 134155384815652) (lf 843877) (lf 843877)) (node (lf 9445859000902036996286) (lf 1044912086343614476) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1564823) (lf 1597560) (lf 1564823) (lf 1564823)) (node (lf 1459221259480481796) (lf 105565599039546) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16175145191) (lf 1004410480989077554) (lf 16175145191) (lf 16175145191)) (node (lf 3440941) (lf 828743700665794580) (lf 3440941) (lf 3440941)))) (node (node (node (lf 11208417415) (lf 3514795) (lf 765703199339659302) (lf 11208417415)) (node (lf 102816082649227) (lf 102262634922000) (lf 102816082649227) (lf 102816082649227)) (node (lf 8781650092016033906830) (lf 945830694914506760) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7718199347) (lf 1062972122370768988) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570207763) (lf 131952334995472) (lf 1062950674377408560) (lf 5570207763)) (node (lf 8929061901273685835922) (lf 14362001432) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003407855819) (lf 122605479264276) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727732084845) (lf 8560117987306438590472) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14698111115) (lf 1080971125167358006) (lf 14698111115) (lf 14698111115)) (node (lf 11584834533905444192282) (lf 8855401018067335692328) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1990891) (lf 1098983323579875366) (lf 1990891) (lf 1990891)) (node (lf 17248952513) (lf 9002920912068589207564) (lf 17248952513) (lf 17248952513))) (node (node (lf 12953329821) (lf 1080987066810892384) (lf 12953329821) (lf 12953329821)) (node (lf 127008023109831) (lf 138551351017536) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906726091) (lf 1004421476508172344) (lf 15906726091) (lf 15906726091)) (node (lf 3473719) (lf 91262686642212) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260741) (lf 97859890708516) (lf 77978150488493595035746308)) (node (lf 127005338443943) (lf 131948911722512) (lf 127005338443943) (lf 127005338443943)) (node (lf 50033081278475) (lf 1080977168320561230) (lf 50033081278475) (lf 50033081278475)) (node (lf 16980484325) (lf 1004413780866187334) (lf 16980484325) (lf 16980484325))) (node (node (lf 9597722763) (lf 3277173) (lf 8560280133385698639910) (lf 9597722763)) (node (lf 1433647) (lf 117655797940240) (lf 1433647) (lf 1433647)) (node (lf 1089990970954113218) (lf 105012756086796) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16443654372) (lf 666607514862911496) (lf 16443654372) (lf 16443654372))) (node (node (lf 10182728842672787832836) (lf 10939727896) (lf 127550328799280) (lf 10182728842672787832836)) (node (lf 93696104730989123407855638) (lf 100066027552796) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 139103053766813) (lf 122607492284452) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980484317) (lf 828739301008506892) (lf 16980484317) (lf 16980484317))) (node (node (lf 10805813389) (lf 105564055994432) (lf 10805813389) (lf 10805813389)) (node (lf 532543) (lf 119858445107246) (lf 532543) (lf 532543)) (node (lf 15906676933) (lf 1099000916034355242) (lf 15906676933) (lf 15906676933)) (node (lf 3408145) (lf 1062930883167944724) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1089541) (lf 3457359) (lf 972875381952888868) (lf 1089541)) (node (lf 26940786663433) (lf 11274616848) (lf 26940786663433) (lf 26940786663433)) (node (lf 15906611403) (lf 16912449656) (lf 15906611403) (lf 15906611403)) (node (lf 8855513644349823500462) (lf 1004421477716131914) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10537246853) (lf 3359103) (lf 7969822195638356869162) (lf 10537246853)) (node (lf 3288719401) (lf 11274616856) (lf 3288719401) (lf 3288719401)) (node (lf 135804250415303) (lf 1044940126306500620) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528440295481) (lf 74772159692808) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12282159239) (lf 878304193193394216) (lf 9002839868166017318962) (lf 12282159239)) (node (lf 4362543159) (lf 8855446047466539712540) (lf 4362543159) (lf 4362543159)) (node (lf 53332555800657) (lf 118753631862820) (lf 53332555800657) (lf 53332555800657)) (node (lf 2105567) (lf 765688907835981836) (lf 2105567) (lf 2105567))) (node (node (lf 778263) (lf 14631067738) (lf 778263) (lf 778263)) (node (lf 1153027620231119008) (lf 8855364996966898057270) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16577781959) (lf 120952655151152) (lf 16577781959) (lf 16577781959)) (node (lf 3440925) (lf 972858889278455828) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221666949) (lf 3277145) (lf 1098989367538040868) (lf 13221666949)) (node (lf 128105521160359) (lf 837769590141796368) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535523139599) (lf 1004384089891045384) (lf 44535523139599) (lf 44535523139599)) (node (lf 141303419347177) (lf 1044957723190165586) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 44531361898505) (lf 107214597963792) (lf 990889780730806320) (lf 44531361898505)) (node (lf 91882494649641645491159056) (lf 100063611633688) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1549291054346977304) (lf 105013292957716) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 8255135803) (lf 828737101985349640) (lf 8255135803) (lf 8255135803))) (node (node (lf 6107144219) (lf 981891932828155950) (lf 8707908139066776682552) (lf 6107144219)) (node (lf 66524279021593) (lf 864783495485456424) (lf 66524279021593) (lf 66524279021593)) (node (lf 843811) (lf 1004400584578973734) (lf 843811) (lf 843811)) (node (lf 8658067553) (lf 7231952416195958210572) (lf 8658067553) (lf 8658067553))) (node (node (lf 8191210140627507527822) (lf 16913031292) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1613957) (lf 12483231802) (lf 1613957) (lf 1613957)) (node (lf 132506789388457) (lf 1004418177570586674) (lf 132506789388457) (lf 132506789388457)) (node (lf 3408175) (lf 9002893894868871446548) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1122313) (lf 3342691) (lf 891803990382477350) (lf 1122313)) (node (lf 1053937981793255562) (lf 1080969471201902608) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 62128917192721) (lf 1044909887320743944) (lf 62128917192721) (lf 62128917192721)) (node (lf 16443662515) (lf 1062977070374420584) (lf 16443662515) (lf 16443662515))) (node (node (lf 5570453523) (lf 138549404860432) (lf 1044942872669356080) (lf 5570453523)) (node (lf 3422855189) (lf 983064) (lf 3422855189) (lf 3422855189)) (node (lf 9224371956933029609626) (lf 1044916484390510612) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14020102025499227553884) (lf 990866690986868744) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 51129505521677) (lf 864793393975787578) (lf 51129505521677) (lf 51129505521677)) (node (lf 12550824107) (lf 9298239969427482083368) (lf 12550824107) (lf 12550824107)) (node (lf 1990819) (lf 860285396771553322) (lf 1990819) (lf 1990819)) (node (lf 3187075) (lf 1098955282677628940) (lf 3187075) (lf 3187075))) (node (node (lf 1335331) (lf 123158389522528) (lf 1335331) (lf 1335331)) (node (lf 13356277897) (lf 1008911877701107776) (lf 13356277897) (lf 13356277897)) (node (lf 16846250187) (lf 1098983324787834936) (lf 16846250187) (lf 16846250187)) (node (lf 3391803) (lf 909818389160312868) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 111055640854564) (lf 1335429)) (node (lf 127005875364007) (lf 783712100156669968) (lf 127005875364007) (lf 127005875364007)) (node (lf 12175328519691862294538) (lf 131955757547606) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584210991) (lf 1004421477447696454) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476787339) (lf 3424633) (lf 882798990016774186) (lf 11476787339)) (node (lf 91276186993368266130636814) (lf 1080987063388209168) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8929206034056095482002) (lf 1004400582834143244) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147495) (lf 7969660047360073564168) (lf 8121147495) (lf 8121147495))) (node (node (lf 10000416900) (lf 878301993364799516) (lf 1098993765584617520) (lf 10000416900)) (node (lf 135802102669491) (lf 113260167282716) (lf 135802102669491) (lf 135802102669491)) (node (lf 16980353181) (lf 122608700391460) (lf 16980353181) (lf 16980353181)) (node (lf 1056879) (lf 972854491231846412) (lf 1056879) (lf 1056879))) (node (node (lf 14832345237) (lf 981897979403911246) (lf 14832345237) (lf 14832345237)) (node (lf 1581247) (lf 138550143057966) (lf 1581247) (lf 1581247)) (node (lf 7986815079) (lf 107758515421232) (lf 7986815079) (lf 7986815079)) (node (lf 3522833) (lf 765693303735009300) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4630585349) (lf 3211601) (lf 891813885987192868) (lf 4630585349)) (node (lf 57727112241161) (lf 1080956277062172688) (lf 57727112241161) (lf 57727112241161)) (node (lf 14832672909) (lf 8855446079352376918102) (lf 14832672909) (lf 14832672909)) (node (lf 62129722695761) (lf 1062960569982378058) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5301739535) (lf 3473791) (lf 8707746001783609655338) (lf 5301739535)) (node (lf 26941189333009) (lf 1080956277062172696) (lf 26941189333009) (lf 26941189333009)) (node (lf 135804116066455) (lf 1062972117002059788) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528305946681) (lf 1044909887320260616) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 48929945346069) (lf 981891932425502760) (lf 1098976173398556722) (lf 48929945346069)) (node (lf 35737953558553) (lf 8264925063722461151272) (lf 35737953558553) (lf 35737953558553)) (node (lf 106390194929471084095537184) (lf 127556167467044) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2056415) (lf 801717702841729036) (lf 2056415) (lf 2056415))) (node (node (lf 1319055) (lf 15033983072) (lf 1319055) (lf 1319055)) (node (lf 680003) (lf 12214796342) (lf 680003) (lf 680003)) (node (lf 1908841) (lf 129755190755376) (lf 1908841) (lf 1908841)) (node (lf 3359007) (lf 1098959680723877908) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764803079) (lf 3178845) (lf 134148203872292) (lf 4764803079)) (node (lf 127555698237606) (lf 963870381587218448) (lf 127555698237606) (lf 127555698237606)) (node (lf 131405532717255) (lf 860280996443275272) (lf 131405532717255) (lf 131405532717255)) (node (lf 140753663541484) (lf 1004423677678944344) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 44533509398541) (lf 113260637044752) (lf 882806686598234160) (lf 44533509398541)) (node (lf 102816619585683) (lf 1008911876090232856) (lf 102816619585683) (lf 102816619585683)) (node (lf 51133398278219) (lf 1004400583371014164) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980598971) (lf 990866690986606600) (lf 16980598971) (lf 16980598971))) (node (node (lf 6107389979) (lf 927841589735833654) (lf 9003074066341757288518) (lf 6107389979)) (node (lf 12886417590) (lf 8855364989270316662824) (lf 12886417590) (lf 12886417590)) (node (lf 1925349) (lf 1004413778718703654) (lf 1925349) (lf 1925349)) (node (lf 8658034753) (lf 8560117989505461846028) (lf 8658034753) (lf 8658034753))) (node (node (lf 4362346525) (lf 1080981569252753494) (lf 4362346525) (lf 4362346525)) (node (lf 12027664488512300269574) (lf 8265069192104676802624) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1925227) (lf 1044957721042681906) (lf 1925227) (lf 1925227)) (node (lf 3178801) (lf 1062930883168305172) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9740061023700435124228) (lf 3309929) (lf 1044926379994775590) (lf 9740061023700435124228)) (node (lf 3288686605) (lf 981897974504865808) (lf 3288686605) (lf 3288686605)) (node (lf 1513271053890756624) (lf 1098983321566609416) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16846315699) (lf 1099008059235991647) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161191059) (lf 102265520603160) (lf 945864778902454320) (lf 14161191059)) (node (lf 7852204069) (lf 1080981565829988376) (lf 7852204069) (lf 7852204069)) (node (lf 53332555816989) (lf 1062972117538930708) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067180253) (lf 666609713886167052) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10478164982626875818004) (lf 1008908582051905594) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 16845856939) (lf 819750797746552878) (lf 16845856939) (lf 16845856939)) (node (lf 7315726437) (lf 1004411579963850794) (lf 7315726437) (lf 7315726437)) (node (lf 3260675) (lf 9002983962463372509196) (lf 3260675) (lf 3260675))) (node (node (lf 1368227) (lf 131954482544752) (lf 1368227) (lf 1368227)) (node (lf 15638143173) (lf 123159127523406) (lf 15638143173) (lf 15638143173)) (node (lf 1941613) (lf 909834883244310596) (lf 1941613) (lf 1941613)) (node (lf 3522875) (lf 1044926379994693668) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335431) (lf 3342663) (lf 120952453464100) (lf 1335431)) (node (lf 8486322021408760414342) (lf 1008892084880637968) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15772377291) (lf 131956025983066) (lf 15772377291) (lf 15772377291)) (node (lf 16175194343) (lf 1044957722384859206) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624500363) (lf 3187075) (lf 972870983906361386) (lf 13624500363)) (node (lf 131403384971431) (lf 1135039055815114768) (lf 131403384971431) (lf 131403384971431)) (node (lf 65426915254343) (lf 1004411577950584844) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986667575) (lf 747672307484622856) (lf 7986667575) (lf 7986667575))) (node (node (lf 3691192343) (lf 927848736091652124) (lf 1098997064119550000) (lf 3691192343)) (node (lf 135801968418983) (lf 117658213859356) (lf 135801968418983) (lf 135801968418983)) (node (lf 778331) (lf 111063492804644) (lf 778331) (lf 778331)) (node (lf 1007727) (lf 747674507178983436) (lf 1007727) (lf 1007727))) (node (node (lf 270359) (lf 1080977171206242382) (lf 270359) (lf 270359)) (node (lf 1581121) (lf 1080959576134516782) (lf 1581121) (lf 1581121)) (node (lf 7986798631) (lf 122609103093808) (lf 7986798631) (lf 7986798631)) (node (lf 3408153) (lf 8707628896098669903892) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2483200005) (lf 3162451) (lf 1062950674377408548) (lf 2483200005)) (node (lf 31338833158153) (lf 837765192095219728) (lf 31338833158153) (lf 31338833158153)) (node (lf 120959836651660) (lf 1080987063925211232) (lf 120959836651660) (lf 120959836651660)) (node (lf 62129454063665) (lf 122609640030288) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11745222791) (lf 92369916026920) (lf 8707836073776157229098) (lf 11745222791)) (node (lf 3288670225) (lf 11677319192) (lf 3288670225) (lf 3288670225)) (node (lf 9076798002144061472918) (lf 105013292859412) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 113643749955258445950943288) (lf 6567788562548890320904) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 48932092846089) (lf 92369916461096) (lf 8707746009480191049784) (lf 48932092846089)) (node (lf 4362543129) (lf 7084369471799921393704) (lf 4362543129) (lf 4362543129)) (node (lf 1013431976714764448) (lf 129749620613156) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 2023615) (lf 909804095509233676) (lf 2023615) (lf 2023615))) (node (node (lf 1269903) (lf 16107724912) (lf 1269903) (lf 1269903)) (node (lf 1728707) (lf 8855446061760190873654) (lf 1728707) (lf 1728707)) (node (lf 13282160193960349040680) (lf 134148203995184) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3162407) (lf 801722102901522452) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208302727) (lf 3408225) (lf 1098997064119549988) (lf 11208302727)) (node (lf 1400875) (lf 1135007169977434128) (lf 1400875) (lf 1400875)) (node (lf 1071978770998051014) (lf 909832137216704520) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7852679251) (lf 1099000919121363032) (lf 7852679251) (lf 7852679251))) (node (node (lf 82209907429036952849072136) (lf 117658683621392) (lf 945857082320945200) (lf 82209907429036952849072136)) (node (lf 837769598262853778) (lf 963883575726948376) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 67626072694811) (lf 1004410478975811604) (lf 67626072694811) (lf 67626072694811)) (node (lf 16846250171) (lf 6789203534629336137736) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550643867) (lf 963870386754863158) (lf 12550643867) (lf 12550643867)) (node (lf 1531963) (lf 123156577386536) (lf 1531963) (lf 1531963)) (node (lf 1925351) (lf 1004423674323501094) (lf 1925351) (lf 1925351)) (node (lf 17249050865) (lf 8707745985290935238668) (lf 17249050865) (lf 17249050865))) (node (node (lf 6509830169) (lf 1080983768276009050) (lf 6509830169) (lf 6509830169)) (node (lf 15503843527) (lf 119859653066816) (lf 15503843527) (lf 15503843527)) (node (lf 8255266891) (lf 1004410481391730744) (lf 8255266891) (lf 8255266891)) (node (lf 3424565) (lf 9002983966861419020308) (lf 3424565) (lf 3424565)))) (node (node (node (lf 92368171745412) (lf 3285391) (lf 7969822193439333613606) (lf 92368171745412)) (node (lf 7315218445) (lf 1135020364117164048) (lf 7315218445) (lf 7315218445)) (node (lf 63228026183699) (lf 1004384090159480844) (lf 63228026183699) (lf 63228026183699)) (node (lf 8121131123) (lf 6272523563778688778248) (lf 8121131123) (lf 8121131123))) (node (node (lf 14161240211) (lf 1335320) (lf 1098987168514752560) (lf 14161240211)) (node (lf 1387172460663029796) (lf 123153356161048) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 1567305453124927516) (lf 105014500835364) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 141304224719069) (lf 7969660049559096819724) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 86322065875085) (lf 927847087293972544) (lf 86322065875085) (lf 86322065875085)) (node (lf 16980123835) (lf 105564793733166) (lf 16980123835) (lf 16980123835)) (node (lf 7315693637) (lf 1004423674591936554) (lf 7315693637) (lf 7315693637)) (node (lf 3326211) (lf 765693303332306964) (lf 3326211) (lf 3326211))) (node (node (lf 303109) (lf 92361661284368) (lf 303109) (lf 303109)) (node (lf 127557845958852) (lf 8043744299713359953998) (lf 127557845958852) (lf 127557845958852)) (node (lf 8389501029) (lf 1004423676336767044) (lf 8389501029) (lf 8389501029)) (node (lf 3440961) (lf 801734195516096548) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 286725) (lf 3178821) (lf 1044928579017981988) (lf 286725)) (node (lf 88859811120685952352403462) (lf 196624) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127557845942408) (lf 8855446074954330406990) (lf 127557845942408) (lf 127557845942408)) (node (lf 139104396091621) (lf 1098986074036666436) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 2885902347) (lf 3482023) (lf 1044926379995037734) (lf 2885902347)) (node (lf 1351139265060618276) (lf 983056) (lf 1351139265060618276) (lf 1351139265060618276)) (node (lf 120410953375891) (lf 1004393985764278284) (lf 120410953375891) (lf 120410953375891)) (node (lf 138554908754148) (lf 8707493781512778776584) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1946361877) (lf 123158389325848) (lf 115454224498736) (lf 1946361877)) (node (lf 65424633258023) (lf 95667980976156) (lf 65424633258023) (lf 65424633258023)) (node (lf 123709890977949) (lf 6375735332) (lf 123709890977949) (lf 123709890977949)) (node (lf 139104664527069) (lf 765688905285795852) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 88521223348365) (lf 1008911880586788928) (lf 88521223348365) (lf 88521223348365)) (node (lf 138551351525532) (lf 8043708253324154880046) (lf 138551351525532) (lf 138551351525532)) (node (lf 16443580645) (lf 1062972119015325738) (lf 16443580645) (lf 16443580645)) (node (lf 3326217) (lf 81369229459476) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335443) (lf 3293515) (lf 882803388063301668) (lf 1335443)) (node (lf 22542605918217) (lf 837761893560287248) (lf 22542605918217) (lf 22542605918217)) (node (lf 14832722117) (lf 138553498501216) (lf 14832722117) (lf 14832722117)) (node (lf 16040911055) (lf 1099000917913403462) (lf 16040911055) (lf 16040911055))) (node (node (lf 1946296333) (lf 3441021) (lf 801734197529428010) (lf 1946296333)) (node (lf 1071961176664260750) (lf 819747494782369816) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 103367511432038389123694614) (lf 1004418175020449804) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577650871) (lf 882780298319003656) (lf 16577650871) (lf 16577650871))) (node (node (lf 5838921751) (lf 1008913529384468508) (lf 1099008059235991600) (lf 5838921751)) (node (lf 9076653869361651826838) (lf 138548935098396) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827031) (lf 115461539381284) (lf 1827031) (lf 1827031)) (node (lf 2105595) (lf 765688905688498188) (lf 2105595) (lf 2105595))) (node (node (lf 778267) (lf 1135020368882270286) (lf 778267) (lf 778267)) (node (lf 96718788228421268019740704) (lf 8855301946572114755638) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15638257831) (lf 122609640030256) (lf 15638257831) (lf 15638257831)) (node (lf 3244315) (lf 891794094777827348) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13221568645) (lf 3490135) (lf 1062958370958917668) (lf 13221568645)) (node (lf 57727649128457) (lf 1080959575597105168) (lf 57727649128457) (lf 57727649128457)) (node (lf 1695823) (lf 127558314950719) (lf 1695823) (lf 1695823)) (node (lf 111225898279995991730552880) (lf 1004421478253002834) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 26939175854093) (lf 92369915805712) (lf 891810587452260400) (lf 26939175854093)) (node (lf 35737416572945) (lf 12214255640) (lf 35737416572945) (lf 35737416572945)) (node (lf 66526426882073) (lf 860280997248581652) (lf 66526426882073) (lf 66526426882073)) (node (lf 2056315) (lf 7969759126551875895304) (lf 2056315) (lf 2056315))) (node (node (lf 84628054252200188107194376) (lf 11678277678) (lf 1098979471933440056) (lf 84628054252200188107194376)) (node (lf 35737953443865) (lf 105564391079976) (lf 35737953443865) (lf 35737953443865)) (node (lf 876647) (lf 1004396186532397094) (lf 876647) (lf 876647)) (node (lf 2105473) (lf 1062926485121531916) (lf 2105473) (lf 2105473))) (node (node (lf 1826967) (lf 16912449571) (lf 1826967) (lf 1826967)) (node (lf 1459221259480481796) (lf 113262180548666) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 132506789404841) (lf 1004411580500721714) (lf 132506789404841) (lf 132506789404841)) (node (lf 3457325) (lf 7969822183543728963604) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13355901063) (lf 3539297) (lf 8707628905994274553894) (lf 13355901063)) (node (lf 129205167055019) (lf 927847081589604368) (lf 129205167055019) (lf 129205167055019)) (node (lf 62128917192783) (lf 1004418174752014344) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577896691) (lf 1099000919389798492) (lf 16577896691) (lf 16577896691))) (node (node (lf 5570224147) (lf 131954482479120) (lf 1098979471933243440) (lf 5570224147)) (node (lf 3825623077) (lf 14630469656) (lf 3825623077) (lf 3825623077)) (node (lf 9224371956933029675210) (lf 1004418175557320724) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329366109) (lf 8707691939896383438856) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698373275) (lf 100066497855542) (lf 14698373275) (lf 14698373275)) (node (lf 11585104751532957909034) (lf 8855419032465845207080) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1925315) (lf 1099000915765919782) (lf 1925315) (lf 1925315)) (node (lf 17248821441) (lf 972854491232206860) (lf 17248821441) (lf 17248821441))) (node (node (lf 15100813469) (lf 1080987063388209219) (lf 15100813469) (lf 15100813469)) (node (lf 8486466157489704943750) (lf 8043744292016778559552) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726059) (lf 1004423675531460664) (lf 15906726059) (lf 15906726059)) (node (lf 3506487) (lf 801731996492808228) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1106053) (lf 3293509) (lf 101158828245028) (lf 1106053)) (node (lf 100616656707719) (lf 8053260304) (lf 100616656707719) (lf 100616656707719)) (node (lf 12175328519692063694914) (lf 9298239990318203011150) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1135039063399416036) (lf 122608834707526) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10403029131) (lf 3252619) (lf 9003074048749571244070) (lf 10403029131)) (node (lf 26941189349415) (lf 1008926169741606928) (lf 26941189349415) (lf 26941189349415)) (node (lf 981902380672499858) (lf 76972189679628) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 138554908754148) (lf 6567707497755597504520) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 85771907383428) (lf 13087211544) (lf 129749620490288) (lf 85771907383428)) (node (lf 93696104730989123407757334) (lf 8855256896282189807644) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16980386013) (lf 105015708942372) (lf 16980386013) (lf 16980386013)) (node (lf 9445872513900345131228) (lf 882782497342259212) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14832378013) (lf 1135012670153392192) (lf 14832378013) (lf 14832378013)) (node (lf 516155) (lf 123156980039726) (lf 516155) (lf 516155)) (node (lf 16443547845) (lf 105015306240048) (lf 16443547845) (lf 16443547845)) (node (lf 3440913) (lf 1098959680723779604) (lf 3440913) (lf 3440913)))) (node (node (node (lf 872488965) (lf 3490127) (lf 1044932977064558628) (lf 872488965)) (node (lf 57727649128487) (lf 963862685005709328) (lf 57727649128487) (lf 57727649128487)) (node (lf 14832722061) (lf 8265123247394833252438) (lf 14832722061) (lf 14832722061)) (node (lf 1974385) (lf 1004423676739420234) (lf 1974385) (lf 1974385))) (node (node (lf 85771370446980) (lf 3383707) (lf 8560118005998136262698) (lf 85771370446980)) (node (lf 4362477615) (lf 963862685005709336) (lf 4362477615) (lf 4362477615)) (node (lf 119311441649815) (lf 1044957718492545036) (lf 119311441649815) (lf 119311441649815)) (node (lf 70926621122665) (lf 945830694041714696) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14429642887) (lf 927833893154439208) (lf 9002893911361545863218) (lf 14429642887)) (node (lf 3825655849) (lf 1080949680529866780) (lf 3825655849) (lf 3825655849)) (node (lf 70925010280529) (lf 122610042732580) (lf 70925010280529) (lf 70925010280529)) (node (lf 2105535) (lf 7969759128750899150860) (lf 2105535) (lf 2105535))) (node (node (lf 86441664369572614215221262) (lf 14631329882) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 565315) (lf 927841586850152502) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 122610311200816) (lf 16577781927) (lf 16577781927)) (node (lf 3473693) (lf 990873288056373268) (lf 3473693) (lf 3473693)))) (node (node (node (lf 882786900221427845) (lf 3359067) (lf 118753162035236) (lf 882786900221427845)) (node (lf 128104447402121) (lf 864791188308672528) (lf 128104447402121) (lf 128104447402121)) (node (lf 100949364644900102929465358) (lf 105012487553032) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1153054011731837160) (lf 1062964968028889170) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 18143082815497) (lf 102265520603152) (lf 1044932977064558640) (lf 18143082815497)) (node (lf 1466419) (lf 12482723864) (lf 1466419) (lf 1466419)) (node (lf 15101272279) (lf 81370236190740) (lf 15101272279) (lf 15101272279)) (node (lf 16980599027) (lf 882780298319101960) (lf 16980599027) (lf 16980599027))) (node (node (lf 3959644179) (lf 1008913530592428078) (lf 972885277557784644) (lf 3959644179)) (node (lf 106115288719529) (lf 9298023796645367906344) (lf 106115288719529) (lf 106115288719529)) (node (lf 876579) (lf 1004403883113906214) (lf 876579) (lf 876579)) (node (lf 8658067521) (lf 7305739392490930634764) (lf 8658067521) (lf 8658067521))) (node (node (lf 1318945) (lf 981902379597906006) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 8855446063959214129210) (lf 1630279) (lf 1630279)) (node (lf 15638241449) (lf 1004421476105519154) (lf 15638241449) (lf 15638241449)) (node (lf 3457327) (lf 9002902902068126203924) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13745036271623) (lf 3178857) (lf 91264834207782) (lf 13745036271623)) (node (lf 1053944578863022218) (lf 105561169854480) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1513271053890756686) (lf 1044957718224109576) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16577880275) (lf 1099005865245966440) (lf 16577880275) (lf 16577880275))) (node (node (lf 10134659219) (lf 107212852920344) (lf 1062957271447273520) (lf 10134659219)) (node (lf 7852154917) (lf 16912449560) (lf 7852154917) (lf 7852154917)) (node (lf 9224371956382669815962) (lf 1044957719029415956) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020102025498824900700) (lf 8707836055084459556872) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 51129237020685) (lf 927843788759089210) (lf 51129237020685) (lf 51129237020685)) (node (lf 12550824091) (lf 100067235512366) (lf 12550824091) (lf 12550824091)) (node (lf 1597603) (lf 860288695306485802) (lf 1597603) (lf 1597603)) (node (lf 3195139) (lf 8117540246923703418892) (lf 3195139) (lf 3195139))) (node (node (lf 303139) (lf 1135030262339436640) (lf 303139) (lf 303139)) (node (lf 15638143175) (lf 1080969471739166784) (lf 15638143175) (lf 15638143175)) (node (lf 16846250155) (lf 1099000916973879352) (lf 16846250155) (lf 16846250155)) (node (lf 3440955) (lf 91264834125860) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1597573) (lf 3227975) (lf 5369102372) (lf 1597573)) (node (lf 6715398561535624495238) (lf 819740897712504848) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14698537163) (lf 14362280022) (lf 14698537163) (lf 14698537163)) (node (lf 7449960495) (lf 990900776048754758) (lf 7449960495) (lf 7449960495))) (node (node (lf 13624270987) (lf 3449251) (lf 891806189405732906) (lf 13624270987)) (node (lf 91277957943850287122169870) (lf 123153356161040) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1761367) (lf 1004403881369075724) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 8117233999950018412552) (lf 8121147479) (lf 8121147479))) (node (node (lf 85771907383428) (lf 837759151358033948) (lf 990910671452045360) (lf 85771907383428)) (node (lf 101717107859607) (lf 8265069172313467502620) (lf 101717107859607) (lf 101717107859607)) (node (lf 1135030266232520860) (lf 108864469516324) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1056863) (lf 1044912086343516172) (lf 1056863) (lf 1056863))) (node (node (lf 14832345229) (lf 981897981551394894) (lf 14832345229) (lf 14832345229)) (node (lf 1564859) (lf 8855401021365870575662) (lf 1564859) (lf 1564859)) (node (lf 7047274567) (lf 108858027065392) (lf 7047274567) (lf 7047274567)) (node (lf 3178773) (lf 6567806583544469602324) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1409392645) (lf 3244369) (lf 101160438923300) (lf 1409392645)) (node (lf 31339370061861) (lf 92367030124560) (lf 31339370061861) (lf 31339370061861)) (node (lf 15906414733) (lf 9298167937122211463254) (lf 15906414733) (lf 15906414733)) (node (lf 62129722695729) (lf 1062972121162809418) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5301985295) (lf 3506559) (lf 8707755008982864412714) (lf 5301985295)) (node (lf 35737416622097) (lf 92367030124568) (lf 35737416622097) (lf 35737416622097)) (node (lf 9076798002144061571270) (lf 1098983321835044876) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 70926621024345) (lf 1062924286098178056) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 31337759285257) (lf 1008898686447255592) (lf 9002983983354093436978) (lf 31337759285257)) (node (lf 66524816023607) (lf 8855220874082240544808) (lf 66524816023607) (lf 66524816023607)) (node (lf 106390194929471084095471648) (lf 127550328922148) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2056383) (lf 828739301008605196) (lf 2056383) (lf 2056383))) (node (node (lf 1564833) (lf 16107044899) (lf 1564833) (lf 1564833)) (node (lf 1614019) (lf 138550679928886) (lf 1614019) (lf 1614019)) (node (lf 66528037642343) (lf 129749620613168) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440927) (lf 6789203541226405904404) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4765048839) (lf 3277149) (lf 990910671452045348) (lf 4765048839)) (node (lf 127554691580040) (lf 1008906378532012048) (lf 127554691580040) (lf 127554691580040)) (node (lf 113813078204559) (lf 860288693024784392) (lf 113813078204559) (lf 113813078204559)) (node (lf 140753663541480) (lf 1044957723592818776) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 44533509398537) (lf 113262784528400) (lf 891813885987192880) (lf 44533509398537)) (node (lf 133603213631667) (lf 1080969471201902616) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133398278171) (lf 860288693830090772) (lf 51133398278171) (lf 51133398278171)) (node (lf 16846315739) (lf 1044909887320358920) (lf 16846315739) (lf 16846315739))) (node (node (lf 85232590957988797898440714) (lf 927848737836482614) (lf 1044953867785797712) (lf 85232590957988797898440714)) (node (lf 12416630952) (lf 927833890268758056) (lf 12416630952) (lf 12416630952)) (node (lf 1990885) (lf 122606687223846) (lf 1990885) (lf 1990885)) (node (lf 8657969249) (lf 8707691942095406694412) (lf 8657969249) (lf 8657969249))) (node (node (lf 6509830173) (lf 1135024766928781398) (lf 6509830173) (lf 6509830173)) (node (lf 12027736546106338197510) (lf 8855365002464456196160) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315742795) (lf 1062954527366152242) (lf 7315742795) (lf 7315742795)) (node (lf 3309873) (lf 1098959680724140052) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9740061028098481635332) (lf 3342697) (lf 1062940778772693030) (lf 9740061028098481635332)) (node (lf 7315267627) (lf 1008919572671741968) (lf 7315267627) (lf 7315267627)) (node (lf 1728595) (lf 1098953083654496264) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 1099008066416705644) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013723795) (lf 105564055535640) (lf 972886377069330480) (lf 12013723795)) (node (lf 7852204053) (lf 1008926169741606936) (lf 7852204053) (lf 7852204053)) (node (lf 68725718605853) (lf 1098983322371915796) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599021) (lf 6789068428839538032652) (lf 16980599021) (lf 16980599021))) (node (node (lf 10478164982626875817996) (lf 1008913531397734458) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 102816351084699) (lf 9297978763947629002798) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852597349) (lf 909820589593149482) (lf 7852597349) (lf 7852597349)) (node (lf 3285391) (lf 8707908114877520871436) (lf 3285391) (lf 3285391))) (node (node (lf 1400995) (lf 1135039058432458864) (lf 1400995) (lf 1400995)) (node (lf 14564237449) (lf 131955220676686) (lf 14564237449) (lf 14564237449)) (node (lf 7584194667) (lf 945863680263340100) (lf 7584194667) (lf 7584194667)) (node (lf 3350935) (lf 1062940778772611108) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597575) (lf 3162443) (lf 127550328537124) (lf 1597575)) (node (lf 8486322024707295297670) (lf 1080949679992307728) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698504331) (lf 14630715482) (lf 14698504331) (lf 14698504331)) (node (lf 16175194319) (lf 1062958370959122502) (lf 16175194319) (lf 16175194319))) (node (node (lf 7453250302387237781643) (lf 3219847) (lf 990885382684278826) (lf 7453250302387237781643)) (node (lf 131403384971407) (lf 10469212184) (lf 131403384971407) (lf 131403384971407)) (node (lf 48934106488855) (lf 909804096918732812) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880279) (lf 765686706262540296) (lf 16577880279) (lf 16577880279))) (node (node (lf 5838675991) (lf 10940022812) (lf 1062970465587003440) (lf 5838675991)) (node (lf 135801968320663) (lf 119857237147676) (lf 135801968320663) (lf 135801968320663)) (node (lf 778327) (lf 111057050353700) (lf 778327) (lf 778327)) (node (lf 1007711) (lf 6789149493632830849036) (lf 1007711) (lf 1007711))) (node (node (lf 270351) (lf 1080977173353726030) (lf 270351) (lf 270351)) (node (lf 11806208975238511067168) (lf 9298239972726016966702) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 6912794663) (lf 12818448432) (lf 6912794663) (lf 6912794663)) (node (lf 3424537) (lf 9002776801278559600660) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630683653) (lf 3195219) (lf 1098979471933243428) (lf 4630683653)) (node (lf 57728185999397) (lf 864786790262095888) (lf 57728185999397) (lf 57728185999397)) (node (lf 129755929673868) (lf 9298240000213807661152) (lf 129755929673868) (lf 129755929673868)) (node (lf 111225898279995991999184976) (lf 122610042732624) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 13892706439) (lf 123156241842243) (lf 8707908131370195288106) (lf 13892706439)) (node (lf 7583703081) (lf 1080959575597105176) (lf 7583703081) (lf 7583703081)) (node (lf 9076798001593970114710) (lf 81370236092436) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445950812216) (lf 6789149491433807593480) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 84626873552489231146975240) (lf 107213658980392) (lf 8707755016679445807160) (lf 84626873552489231146975240)) (node (lf 8120705081) (lf 8855256902879259574312) (lf 8120705081) (lf 8120705081)) (node (lf 9445746397716005191840) (lf 129757338239012) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 1958111) (lf 76971183046668) (lf 1958111) (lf 1958111))) (node (node (lf 1564827) (lf 983075) (lf 1564827) (lf 1564827)) (node (lf 1613893) (lf 1008906380142968886) (lf 1613893) (lf 1613893)) (node (lf 13282196222757368004648) (lf 860288695843356722) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3309863) (lf 7969795161945964691476) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355786375) (lf 3440993) (lf 1062977062656868388) (lf 13355786375)) (node (lf 3959808043) (lf 12482723856) (lf 3959808043) (lf 3959808043)) (node (lf 999912930287337614) (lf 909801897895477256) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7852679219) (lf 1044956066809110620) (lf 7852679219) (lf 7852679219))) (node (node (lf 82209907429036952849055752) (lf 119857706909712) (lf 972878680487821360) (lf 82209907429036952849055752)) (node (lf 1089973376620322978) (lf 1008919572671741976) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 104576584825608357357895706) (lf 1004411578487455764) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846119099) (lf 801715505831755784) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698127515) (lf 1008906383028650038) (lf 14698127515) (lf 14698127515)) (node (lf 32439015923739) (lf 131952670539816) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990887) (lf 1044957720237375526) (lf 1990887) (lf 1990887)) (node (lf 17249050849) (lf 9002893890470824935436) (lf 17249050849) (lf 17249050849))) (node (node (lf 4362346513) (lf 119859854639194) (lf 4362346513) (lf 4362346513)) (node (lf 13893165191) (lf 123158187999296) (lf 13893165191) (lf 13893165191)) (node (lf 7181262891) (lf 1004411580903374904) (lf 7181262891) (lf 7181262891)) (node (lf 3359031) (lf 8707908119275567382548) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1138699) (lf 3375473) (lf 8560118003799113007142) (lf 1138699)) (node (lf 3288637453) (lf 14362001424) (lf 3288637453) (lf 3288637453)) (node (lf 12470512453668972421186) (lf 105012755988492) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8389566579) (lf 630578717843881992) (lf 8389566579) (lf 8389566579))) (node (node (lf 14161436819) (lf 1597464) (lf 111056043720752) (lf 14161436819)) (node (lf 1387172460663029780) (lf 131949449314328) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 1567320846287716380) (lf 122606686879780) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 17249050869) (lf 8559955859918876213260) (lf 17249050869) (lf 17249050869))) (node (node (lf 10537361557) (lf 12886237248) (lf 10537361557) (lf 10537361557)) (node (lf 16980074653) (lf 8265006131814288850990) (lf 16980074653) (lf 16980074653)) (node (lf 7852564549) (lf 1044940128319766570) (lf 7852564549) (lf 7852564549)) (node (lf 3350935) (lf 81367081975828) (lf 3350935) (lf 3350935))) (node (node (lf 1368103) (lf 95660598820880) (lf 1368103) (lf 1368103)) (node (lf 118760544960648) (lf 8265105228598277226574) (lf 118760544960648) (lf 118760544960648)) (node (lf 13429788193594314408036) (lf 1044942878508122180) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3473729) (lf 828755793682972708) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 548869) (lf 3195205) (lf 1062942977795899428) (lf 548869)) (node (lf 100617059377319) (lf 119852807421968) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663051) (lf 1008919574282502222) (lf 1663051) (lf 1663051)) (node (lf 16175177957) (lf 1098986069003329604) (lf 16175177957) (lf 16175177957))) (node (node (lf 5033385995) (lf 3506545) (lf 8560262118987189125158) (lf 5033385995)) (node (lf 1351139265060618252) (lf 16912449552) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 133605092909203) (lf 860280996711710732) (lf 133605092909203) (lf 133605092909203)) (node (lf 138554908754148) (lf 9002641686692668473352) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1677893637) (lf 131952334995480) (lf 118753162035248) (lf 1677893637)) (node (lf 65424633159703) (lf 8855220867485170778140) (lf 65424633159703) (lf 65424633159703)) (node (lf 16980353243) (lf 14965669924) (lf 16980353243) (lf 16980353243)) (node (lf 16980549869) (lf 76969035464716) (lf 16980549869) (lf 16980549869))) (node (node (lf 10805813397) (lf 1080969474624847936) (lf 10805813397) (lf 10805813397)) (node (lf 16912957596) (lf 8855364992568851546158) (lf 16912957596) (lf 16912957596)) (node (lf 15638241477) (lf 1098983323848310826) (lf 15638241477) (lf 15638241477)) (node (lf 3326221) (lf 972858889278357524) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597587) (lf 3342667) (lf 891810587452260388) (lf 1597587)) (node (lf 57727112241189) (lf 864783491727163408) (lf 57727112241189) (lf 57727112241189)) (node (lf 15906463941) (lf 16107110512) (lf 15906463941) (lf 15906463941)) (node (lf 16040911023) (lf 122609103142986) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887580933094851559428) (lf 3473789) (lf 8707664936990316838954) (lf 9887580933094851559428)) (node (lf 1071961176664227982) (lf 864783491727163416) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311441748167) (lf 1004421473555382284) (lf 119311441748167) (lf 119311441748167)) (node (lf 1112522164304265398) (lf 891787497707962376) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 12282159251) (lf 107212853674012) (lf 828760193340211250) (lf 12282159251)) (node (lf 9076653868811560468630) (lf 8265105201110486532124) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827023) (lf 115455096930340) (lf 1827023) (lf 1827023)) (node (lf 2105591) (lf 6567806579146423091212) (lf 2105591) (lf 2105591))) (node (node (lf 188431) (lf 14362632278) (lf 188431) (lf 188431)) (node (lf 12953526433) (lf 864791192066850870) (lf 12953526433) (lf 12953526433)) (node (lf 16040911047) (lf 118753631862832) (lf 16040911047) (lf 16040911047)) (node (lf 3375389) (lf 909808493555744788) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10000375941) (lf 3211609) (lf 1098987168514752548) (lf 10000375941)) (node (lf 57728185999369) (lf 95665565057040) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535523139655) (lf 1004379691844468744) (lf 44535523139655) (lf 44535523139655)) (node (lf 111225898279994892218925104) (lf 1004423677276291154) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 44531361898509) (lf 107213658325008) (lf 97861903990832) (lf 44531361898509)) (node (lf 62125695639569) (lf 1008906378532012056) (lf 62125695639569) (lf 62125695639569)) (node (lf 66526963769369) (lf 765693306889125908) (lf 66526963769369) (lf 66526963769369)) (node (lf 8389615707) (lf 8707628889501600137224) (lf 8389615707) (lf 8389615707))) (node (node (lf 1269787) (lf 11677491246) (lf 8707836081472738623544) (lf 1269787)) (node (lf 66524816023593) (lf 8265006128515753967656) (lf 66524816023593) (lf 66524816023593)) (node (lf 942183) (lf 122606686961702) (lf 942183) (lf 942183)) (node (lf 8658067577) (lf 1098955282677366796) (lf 8658067577) (lf 8658067577))) (node (node (lf 1564815) (lf 16912769148) (lf 1564815) (lf 1564815)) (node (lf 1459221259480481796) (lf 119859250413626) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15638257833) (lf 1004413779524010034) (lf 15638257833) (lf 15638257833)) (node (lf 3506477) (lf 8707691946493453205524) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13356032135) (lf 3162467) (lf 801731996492890150) (lf 13356032135)) (node (lf 837765199679471754) (lf 12885426192) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 53331750412305) (lf 990866691188293640) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846332147) (lf 1062977068226936936) (lf 16846332147) (lf 16846332147))) (node (node (lf 3422773267) (lf 10939727888) (lf 107757508788272) (lf 3422773267)) (node (lf 3825623061) (lf 15033171992) (lf 3825623061) (lf 3825623061)) (node (lf 8191345281055680184474) (lf 1004421474092253204) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 14020102025499227619436) (lf 9002839845076273135624) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1286173) (lf 107214598504502) (lf 1286173) (lf 1286173)) (node (lf 11585104751532957909018) (lf 8855446054063609479208) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1925283) (lf 105014769352746) (lf 1925283) (lf 1925283)) (node (lf 1157563658807279808) (lf 990868890010124300) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 15101075617) (lf 1080987068958376032) (lf 15101075617) (lf 15101075617)) (node (lf 14564253893) (lf 8265123235300205346880) (lf 14564253893) (lf 14564253893)) (node (lf 16040943819) (lf 1044940129259290680) (lf 16040943819) (lf 16040943819)) (node (lf 3522871) (lf 828753594659684388) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 107756703318052) (lf 1138821)) (node (lf 127005875314855) (lf 138546786795536) (lf 127005875314855) (lf 127005875314855)) (node (lf 12175256455500754599946) (lf 119861129461846) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1957999) (lf 945864779774967878) (lf 1957999) (lf 1957999))) (node (node (lf 11476770955) (lf 3375481) (lf 801734195516145706) (lf 11476770955)) (node (lf 26941189316623) (lf 1080983764853276688) (lf 26941189316623) (lf 26941189316623)) (node (lf 1089988771729391762) (lf 122604942131212) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16913440996) (lf 6789068426640514777096) (lf 16913440996) (lf 16913440996))) (node (node (lf 85771907383428) (lf 138549404860440) (lf 134148203872304) (lf 85771907383428)) (node (lf 101717107957927) (lf 102265050841116) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101304989) (lf 107764957872164) (lf 15101304989) (lf 15101304989)) (node (lf 1056891) (lf 891789696731217932) (lf 1056891) (lf 1056891))) (node (node (lf 10537312397) (lf 13825761358) (lf 10537312397) (lf 10537312397)) (node (lf 516151) (lf 131953073193006) (lf 516151) (lf 516151)) (node (lf 1099008067021611204) (lf 105015708942384) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3457297) (lf 747678905225494548) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1409359877) (lf 3539279) (lf 1062947375842476068) (lf 1409359877)) (node (lf 31338833174537) (lf 981877083783626768) (lf 31338833174537) (lf 31338833174537)) (node (lf 15906463885) (lf 8855419057754612645974) (lf 15906463885) (lf 15906463885)) (node (lf 62129856946281) (lf 1044946171204460618) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1171471) (lf 3408255) (lf 8707691958588081111082) (lf 1171471)) (node (lf 3288719377) (lf 981877083783626776) (lf 3288719377) (lf 3288719377)) (node (lf 135804250415255) (lf 1062954524816015372) (lf 135804250415255) (lf 135804250415255)) (node (lf 66528306077785) (lf 972852292208590856) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14429905047) (lf 927848736896958504) (lf 9002902918560800620594) (lf 14429905047)) (node (lf 3825655833) (lf 7084333443002902364200) (lf 3825655833) (lf 3825655833)) (node (lf 106390194929471084095537232) (lf 120959097602084) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 2056439) (lf 8707628891700623392780) (lf 2056439) (lf 2056439))) (node (node (lf 1319067) (lf 15033172003) (lf 1319067) (lf 1319067)) (node (lf 581699) (lf 123157516910646) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 127550328922160) (lf 15503777959) (lf 15503777959)) (node (lf 3490077) (lf 1044916484390125588) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1105927) (lf 3391835) (lf 127550328799268) (lf 1105927)) (node (lf 128105521160329) (lf 927841584031383568) (lf 128105521160329) (lf 128105521160329)) (node (lf 100949364644900102929432590) (lf 74773166325768) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1153054011731837160) (lf 1062972121699680338) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 26939175837705) (lf 105564055535632) (lf 1062947375842476080) (lf 26939175837705)) (node (lf 3959873587) (lf 927847081589604376) (lf 3959873587) (lf 3959873587)) (node (lf 15034163414) (lf 122605479002132) (lf 15034163414) (lf 15034163414)) (node (lf 16980599019) (lf 74772159791112) (lf 16980599019) (lf 16980599019))) (node (node (lf 6107127827) (lf 107214061633582) (lf 9003056050843736145988) (lf 6107127827)) (node (lf 105565532897448) (lf 113260972589096) (lf 105565532897448) (lf 105565532897448)) (node (lf 106994141370981130044981282) (lf 1004410480183771174) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034801) (lf 828739302619283468) (lf 8658034801) (lf 8658034801))) (node (node (lf 2214830105) (lf 1008923975214694486) (lf 2214830105) (lf 2214830105)) (node (lf 56630687948871) (lf 1080966173204283450) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175145129) (lf 1004423675128807474) (lf 16175145129) (lf 16175145129)) (node (lf 3506479) (lf 9002920916466635718676) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13745036271621) (lf 3211625) (lf 945847186716229670) (lf 13745036271621)) (node (lf 8633913991695749628042) (lf 1135012667535654928) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1513262256791076880) (lf 1062954524547579912) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16577880243) (lf 1099005860212703327) (lf 16577880243) (lf 16577880243))) (node (node (lf 10403094675) (lf 92369915805720) (lf 1098986069003108400) (lf 10403094675)) (node (lf 7852154901) (lf 981902372551442456) (lf 7852154901) (lf 7852154901)) (node (lf 1810525) (lf 1062954525352886292) (lf 1810525) (lf 1810525)) (node (lf 139105067245805) (lf 8707908112678497615880) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10477894764999764770828) (lf 12483584058) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 16845856947) (lf 8043600166933097791534) (lf 16845856947) (lf 16845856947)) (node (lf 8929278100447367282850) (lf 882810541734133802) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3219847) (lf 8560262104693537964044) (lf 3219847) (lf 3219847))) (node (node (lf 319523) (lf 1135030264486920288) (lf 319523) (lf 319523)) (node (lf 14564253833) (lf 117661569302606) (lf 14564253833) (lf 14564253833)) (node (lf 15772246187) (lf 891820484734795844) (lf 15772246187) (lf 15772246187)) (node (lf 3473723) (lf 972868784883023908) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1138823) (lf 3260743) (lf 115454224236580) (lf 1138823)) (node (lf 8486322024707362447522) (lf 927827290380009488) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15772278987) (lf 138552827412566) (lf 15772278987) (lf 15772278987)) (node (lf 7449731119) (lf 1004423676470984774) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476885643) (lf 3506553) (lf 909820588183650346) (lf 11476885643)) (node (lf 91277957943850287122137102) (lf 1135030259721961488) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 48934106587207) (lf 882782499154460684) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147447) (lf 8707529810309797806088) (lf 8121147447) (lf 8121147447))) (node (node (lf 10470203524) (lf 864780749122306076) (lf 1044953867785797680) (lf 10470203524)) (node (lf 135802102669479) (lf 8855364982673246896156) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826911) (lf 108858027065380) (lf 1826911) (lf 1826911)) (node (lf 1056831) (lf 1062926485121433612) (lf 1056831) (lf 1056831))) (node (node (lf 8117288054694580748428) (lf 1008919577168183374) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1564855) (lf 8855419035764380090414) (lf 1564855) (lf 1564855)) (node (lf 7047274535) (lf 122608834625584) (lf 7047274535) (lf 7047274535)) (node (lf 3326229) (lf 6789167512429386874900) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2483134469) (lf 3260753) (lf 972878680487821348) (lf 2483134469)) (node (lf 26940786647049) (lf 1134999473395925008) (lf 26940786647049) (lf 26940786647049)) (node (lf 15906611341) (lf 8855446081551400173658) (lf 15906611341) (lf 15906611341)) (node (lf 62129722499121) (lf 1098989367538212938) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 11745222795) (lf 3539327) (lf 1062942977796210730) (lf 11745222795)) (node (lf 62125695688721) (lf 819750793317302296) (lf 62125695688721) (lf 62125695688721)) (node (lf 8191327264458147414166) (lf 1098955282677751820) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66527500640313) (lf 1098953083654012936) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 48929945329673) (lf 1008913530189774888) (lf 9003056040948131495986) (lf 48929945329673)) (node (lf 66524279136281) (lf 783718702192640040) (lf 66524279136281) (lf 66524279136281)) (node (lf 106390194929471083827036192) (lf 127558314950692) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2023663) (lf 882782497342357516) (lf 2023663) (lf 2023663))) (node (node (lf 1826977) (lf 16107462768) (lf 1826977) (lf 1826977)) (node (lf 1630403) (lf 8855401025763917086774) (lf 1630403) (lf 1630403)) (node (lf 66528037642281) (lf 129757338239024) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473695) (lf 7231925398996240449556) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9597689991) (lf 3318163) (lf 1044953867785797668) (lf 9597689991)) (node (lf 1044936279962468488) (lf 1080963973643681808) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 131405532717199) (lf 891817738707189768) (lf 131405532717199) (lf 131405532717199)) (node (lf 140753663525096) (lf 1062968266563772504) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 82208726765350394861289480) (lf 1335312) (lf 909828284765110320) (lf 82208726765350394861289480)) (node (lf 133602945163411) (lf 105561169854488) (lf 133602945163411) (lf 133602945163411)) (node (lf 67626206978123) (lf 882810540257738772) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846315707) (lf 1062924286098276360) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537361555) (lf 12215148598) (lf 9003074085033454960744) (lf 10537361555)) (node (lf 105565532897448) (lf 117659019165736) (lf 105565532897448) (lf 105565532897448)) (node (lf 1876163) (lf 1004418176765280294) (lf 1876163) (lf 1876163)) (node (lf 8657969217) (lf 9002839847275296391180) (lf 8657969217) (lf 8657969217))) (node (node (lf 2214797329) (lf 1008926174237950042) (lf 2214797329) (lf 2214797329)) (node (lf 12027736550504384708614) (lf 927847084408291392) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315742763) (lf 1098983324385181746) (lf 7315742763) (lf 7315742763)) (node (lf 3375413) (lf 8117540251321749930004) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11342520455) (lf 3244397) (lf 1098969576328527910) (lf 11342520455)) (node (lf 2885984269) (lf 1080977167783411728) (lf 2885984269) (lf 2885984269)) (node (lf 63228026216531) (lf 860268902083624972) (lf 63228026216531) (lf 63228026216531)) (node (lf 9224480056519836713138) (lf 5460866824533992112136) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161207443) (lf 113260637044760) (lf 1044943972181000240) (lf 14161207443)) (node (lf 7852040213) (lf 1080983764853276696) (lf 7852040213) (lf 7852040213)) (node (lf 68725987057693) (lf 1099000914557960212) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980599005) (lf 7231790286609372577804) (lf 16980599005) (lf 16980599005))) (node (node (lf 10478164980977407000588) (lf 1080966176089964602) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 9224227823600260169882) (lf 102266258800686) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047258181) (lf 1004413778987139114) (lf 7047258181) (lf 7047258181)) (node (lf 3293443) (lf 9003074034455920082956) (lf 3293443) (lf 3293443))) (node (node (lf 1466531) (lf 138551552344184) (lf 1466531) (lf 1466531)) (node (lf 15637979273) (lf 13825409102) (lf 15637979273) (lf 15637979273)) (node (lf 8389501035) (lf 972885278027612228) (lf 8389501035) (lf 8389501035)) (node (lf 3375425) (lf 1098969576328445988) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204363) (lf 3195211) (lf 129749620228132) (lf 1204363)) (node (lf 1384489) (lf 85769960259600) (lf 1384489) (lf 1384489)) (node (lf 129207314800843) (lf 138553095848026) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194287) (lf 1062972120894373958) (lf 16175194287) (lf 16175194287))) (node (node (lf 1155085) (lf 3375485) (lf 1044928579018031146) (lf 1155085)) (node (lf 131403384938639) (lf 1080949679992307736) (lf 131403384938639) (lf 131403384938639)) (node (lf 103366625961301253300994070) (lf 1004413776973873164) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577880247) (lf 74770012209160) (lf 16577880247) (lf 16577880247))) (node (node (lf 3691175955) (lf 13087506460) (lf 1098999263142838320) (lf 3691175955)) (node (lf 7010591510958326464662) (lf 123155772080156) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778319) (lf 122609103093796) (lf 778319) (lf 778319)) (node (lf 974959) (lf 7969741114352389636108) (lf 974959) (lf 974959))) (node (node (lf 778273) (lf 113260637388878) (lf 778273) (lf 778273)) (node (lf 11806492703664705568816) (lf 8855274924974350483510) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 16040927463) (lf 6375997488) (lf 16040927463) (lf 16040927463)) (node (lf 3473689) (lf 801722100888240148) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4630814725) (lf 3277139) (lf 1044942872669356068) (lf 4630814725)) (node (lf 57727112224777) (lf 11677319184) (lf 57727112224777) (lf 57727112224777)) (node (lf 129757137682572) (lf 1135039055815180400) (lf 129757137682572) (lf 129757137682572)) (node (lf 111225898279995991999184944) (lf 122610311200848) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 13892968591) (lf 10938941456) (lf 9003074050948594499626) (lf 13892968591)) (node (lf 4362477585) (lf 95665565057048) (lf 4362477585) (lf 4362477585)) (node (lf 1777753) (lf 122605478903828) (lf 1777753) (lf 1777753)) (node (lf 113643491687329514818043960) (lf 7969741112153366380552) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 84628054252200188107210772) (lf 1134999476013858856) (lf 972878680488017976) (lf 84628054252200188107210772)) (node (lf 3825541145) (lf 819747499211669544) (lf 3825541145) (lf 3825541145)) (node (lf 1153045214564941984) (lf 134153237332004) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1958079) (lf 972854491231944716) (lf 1958079) (lf 1958079))) (node (node (lf 1826971) (lf 1335416) (lf 1826971) (lf 1826971)) (node (lf 178127595151426) (lf 1080963974181027894) (lf 178127595151426) (lf 178127595151426)) (node (lf 13282196226605860044840) (lf 1004403883919212594) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3326247) (lf 8560090972305744085012) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208351879) (lf 3473761) (lf 1099005860212703268) (lf 11208351879)) (node (lf 3154468875) (lf 1008908577555300368) (lf 3154468875) (lf 3154468875)) (node (lf 1071978770998050958) (lf 1004413776705437704) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7986896947) (lf 1044957723861254236) (lf 7986896947) (lf 7986896947))) (node (node (lf 1204243) (lf 119859854393360) (lf 990893079265738800) (lf 1204243)) (node (lf 1089971177395601554) (lf 1080977167783411736) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 121510733439179) (lf 909808494965243924) (lf 121510733439179) (lf 121510733439179)) (node (lf 9298289549712696230074) (lf 9002812823478508863496) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12550627475) (lf 1008913531129298998) (lf 12550627475) (lf 12550627475)) (node (lf 67623924949035) (lf 11275272232) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892547) (lf 1062954526560845862) (lf 1892547) (lf 1892547)) (node (lf 17249050817) (lf 8707754992490189996044) (lf 17249050817) (lf 17249050817))) (node (node (lf 6509830161) (lf 1135026963804553306) (lf 6509830161) (lf 6509830161)) (node (lf 15503909063) (lf 131954281152576) (lf 15503909063) (lf 15503909063)) (node (lf 16040960235) (lf 122607895183416) (lf 16040960235) (lf 16040960235)) (node (lf 3408183) (lf 9003056024455457079316) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1812045835) (lf 3408241) (lf 8560172046994641551398) (lf 1812045835)) (node (lf 7315267621) (lf 14630469648) (lf 7315267621) (lf 7315267621)) (node (lf 12470512451469747699730) (lf 76972189581324) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8389599349) (lf 6789032397843495747592) (lf 8389599349) (lf 8389599349))) (node (node (lf 7748434236364146507923) (lf 117658683621400) (lf 972888576092618800) (lf 7748434236364146507923)) (node (lf 1387172460662915092) (lf 138546787581976) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 1567320846489067548) (lf 105014769303588) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 141304224653533) (lf 8707529812508821061644) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 121506572230805) (lf 13087801408) (lf 121506572230805) (lf 121506572230805)) (node (lf 16980123805) (lf 8855301942174068244526) (lf 16980123805) (lf 16980123805)) (node (lf 7852564517) (lf 1044957720505810986) (lf 7852564517) (lf 7852564517)) (node (lf 3178761) (lf 828743699055018004) (lf 3178761) (lf 3178761))) (node (node (lf 30239724216359) (lf 100059182202896) (lf 30239724216359) (lf 30239724216359)) (node (lf 127556637982856) (lf 8855401038958056620110) (lf 127556637982856) (lf 127556637982856)) (node (lf 139104396091627) (lf 1044942872669577284) (lf 139104396091627) (lf 139104396091627)) (node (lf 3506497) (lf 93463857414180) (lf 3506497) (lf 3506497)))))))
set_option maxRecDepth 524288 in
private def p33668 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x149c2304321872e0c82192c39706490c9e1cb832689170eec2454377872a0dda10dc1f30435085e0f98216843b07cc10e426d83ea09b216dc1f705b50b7e0fb82de891b0eec246421583e6085225ec525097912ee29284ba8973149425c431f872e0c7a191c39706450b8e0fb82e285bb07dc16e42e183ee0b82137c1f504dd0f961db83e489230eec24844b58a4a12d225bc525096d14f6290853ca2f318748bc44ed8a4613b2274c52309d1139e29184e689d7148c275453b8a4214ea29cc5210a7114fe290853ea4b30edc93b52478776491a91ec1f5247915b62b69258a36314948d851d783ee475a8dac3972369466e0f9919aa50b187c32a5283827e4a0642e879d912a1e72152c215043616a4152527f854202ec03d484590c621123f0c8950fc149f602f81caa4f7187c32752798e860a7c0e5527780ce16bc1f25275817602dc01443c5875a0f12939c5190eb214ca938c2bb057a29aa247c3bb091d49be0ea886502e61ec640187b0a4bb078492e45378a3214da936c61b0c3215ba935c85d1127225444952698b4a1742933c05b24cb010c03d52638e4e1cbc386448f8cea123a930c5250d420f7c25d448f81fa123a92fcb5f15d601c4542490d927a243403888e8a4bb14643ac853323ca45d292dc3b90bde15ba92cc55f003a086a92bc05b00f549560798490a4a7005400e807aa4a34914924524f8086043c926c01900f5492e2928521099d492602d821aa48f148c292848aa48b16b42d48742a4870eec079848ea3b71d6c8ed52418776123a3c1c8570f0548fe87d9103088e443a7b1cf611ec6111c7b5519183e6169410b47c9a3221f2232fc0b1052d166e2cd865f060a153c101877d10d548f62f7809b04d948ee3a3867f0dd10a9e1cc82a6a47315dc2de5237854648d631386230add15063b0854095432a840528a0c9df73bec09d81371de93bee7a881351df50eae3b283aaa46715dc1e25231a4623b2c0688f34a463034c06a8e7ea45f3e84765813721b948b63a486e8a4570e54333866b06ed0f0e01c83c2901b215c406522986fe0d62913c589244b1c1c34352238e121a22910c80f0f2f1fd43cb521f8aa6155436f517b8b5e45ea90ec5830b4a1b3290dc7650a7d48663098391056e02c414a43a38e960e2c0f083a2a42f184c2fc8642a42b1d341d052138a321d542358534a4230eb41e1c57b0785483e2c19040a41b0edc293852507c9482e3b29206a4133e8c09b90e8a40f14840f38540892703f4249430b871e0c2a3c0c781100d478e1c591e2a40b00cc1e15203876e018405f83e4a4030c3c8bd51ff8052460c16b8322a3fb14948c2802902ae072a8fdc8ad0f9147e67be82251f1d47de42d91f591461ea28f9c4c7234547c63aa85190c22113c32291efa32220a2366c6cf0d9a15ba8f6d01520da089476751eb8bce18aa10cc1f3043145ee0f9917aa3d30e4c1d551e78b0a174222fc527017e117a8f2c7ff10c3218c43051e383c20e928f0c047232e00a28efc6cb02a60d9a8eec3950db6476e30c8742a3b3079c1d551d78cea03f416f51d58cca1a2a8e9c59d00aa0f5a3c0c89d0f01474630f8652a37303c48e74fc5a06e46e48a485590aaa0bdc1768fc5225203c4170836b215609dc7a891cf808e47360c7810ca3971d6c38651c9908222b43cc51c78ed620128e2c18f0159470e056817b030a072a8e0c05900ae00348de91bf86e2072a43bc88d10ed46f60c580aca37706040e551b9a06e16248a3827f21b946de81b82ed229146d6352812f0645207640e889b10090f1e2be803d078d46ce32586490e8546c6352812f097146be0ea81ad0a661ecc4568858a35b047434a81430d8246ae3d08863112d46a630e8652a34f06cc0d882a70e6e0c928d2c61f054d468e1c7811b0d2e0c3436087dd115a223a8d0ca0b143a04140888f7e822f1b442744111822e00440884e85a34209fc13e8e84a34339e41408eb4a33f023c056519d8a4215028cdc5a504960c54031821a8caf465c08646518ca21ca432b519982761acc506519781de03b40e5518d89661a9a3ddd18d0f75117e314845ea32b0e64152516783ee459a3dfc52708bd1df63be87bea3271ef440cc85710314646456887c9023226c40e476b8ed62042002c0050002165c100518f9022463644d886c907f204c40f47758eea20fa003c007000221be2ca83d48edf1dbc43748258b7a151c34148138ede204a150c39905411de63bc8824a317226c3dd51898b2e16f28c3c0f302291e3e442878ea30b04a40968028a30704ac0938028a3031b440ae84e8a2ff02c415a80daa2fb194c2c18654a2f7019c10d51798a46105422f51778fd222b444f517587160e8a8b9c0f105bd1a3e05280d68d131a3c2aa8688974f2e9c19e832b06722cfa5d3d173174e0cb45a5517386620d0459d4ac1a2e645d41a18331158145d68b98ba7065e2b5a8b9c33d06560cec56550a19e5e3c9414190a09e5f09fc13e82711e5d45c6783901f04f63fe28b7d05920320a04789516da0c240841408f18a2d70a0c13f8f46a2d32a1454084c114f9452e31d86372295459e078866b05bd45961878352a2c707cc2ae82d504394586396872b22bf017c03181caa2bb011c08a43c1875a0f028add15b22ba00b40188ef0a2bb456c74480371ced456e0178035007639e28acc1e10741) (ReplayFast.packedGroup 6 0x4ce690c933901b14cfe34e8742a67b185c226466f8cde1d0a99dc61705294ce613d8642a66f1ffc3dac8610a6d1de63bc87b4a66b02c43099250856b02c415a80d8a66713dc3a58534a6631d8429f532f8bca09a2795c27d1e554cb63b092d0a6571d8c32a5329a2ea1bac44587f8a64f081c19281c123494c9641688688a231d7428852a98a1e079445046998da205360ae92d681474aa432140a182360e3416181df0eaa146430880b324a2190c05180a1110e21f43c8882d035a1ee406d844f029a1a6c34c806d0016206c1eb53238a6e4a040a152918eaa4a449095321880e113298ac0a526294c7e16092fd8eae4bf298ec06b263707f412a531985420a9c311826ca62f182497c52d58a1a1d7496a5315858602c412e80d9243247ec3c4531387424a9c0a15311a3060c92987c0b5089d4c3627b92c0a6171b7427653098c3e4c1e2e78654a583075423582c3014a484c960885f03461e3c06c530588d60b2495d52b78c224ada981cf111e5609c479e5301856a02c497fd175258a036216cc6d702be0b641bb52fda592222432152fb8f561e7409f52f98b9e194297bc423087922a637587b18f6222a28ffc5cf23fd4bd61418f2aa5e7054c3658368a5e33cb414190baa5df0b4c18f52ed80b60862975c27920c54ba69488534a5cf169410c52e5823a050a288c1e50a2214fa971c50d0a7d4b860ae84eaa5bf17cc22152dd829613d496dc6c709b94b6604d843aa5af105427552c183aa4b0296ac1e70a7d4b4e20c809ca54b105422f48b78d9222dc309825d10fa47ec3f492a505294b460f29288a59f1054966c1650dba13aa965c3d908c21c4e39b84ba8c8f096c8ca46418c8e1c4c32052c983a64b1e3ab9174a58b1e443ff52c38eb245d2960d213257f47dc0ba52bd8c1246a295dc75922ea4ae68f28534a56f02cc22652b58f1e036a959c8830c894ac60a48174a55f1b44275488990022222956c76910094aae8fa879aa5534a8c29b52a78f421ffa952c1a306d14a8e4308886a543187c8ca529f8c52465294ec617052d4a6e3d68174a533036c91bd2370c891eb63c787aca52f1dd44055295911621aa949c53325231bac947c88b10b54a36119901ca5170e4c1d552898a1e14fa943c7b910b1037603880a501b949e60f191e880b3015c02c81ca8eef1ddc3da52778b061742938c1ad10d1494606c8643246f1e4c44452338c3a118290ec01700f5486e2c19268a42f1874326521587b212ea902c0b301b547fe30e8654a3e7403c2be9020a3e31d2c27b8532a3b7220c32151d98c3e0a8a8e2c0fd0cea0b8208ac00d003204528e1c39924f1470602391c2a37b0e5c8ff51af8a3246ba8d6c0172381469e02391c4904b15d441242a583e60a922cdc1ef0b35468e1cc9236a2ff07cc9285159898a46b245bc749242d22d619b91a291670cdc8f948b188ca47c2347c1d10d1d22be15c9270915b00cc91948a38d9e476a32fc3910cbd2286290921a913b07cc90e489b8716485244ac3ad240922363b18652836b06d48d348858ec24762437c3af10dd218e02091bc874b0e2c1d2429587220a5242bc1dd22fd14d628c853487a30ebc1e843d7875e0f5a186c38f0619080e0f78202840307bc100420583de081214bc391052d0a4e1c8829288230ec42084309871e0c221b2c38d06c921461c5915887430e2c1d0439f87160e7a1cec38b0739200e01e83c0877f0eb41df447f876611fa1e9c3af07a50f561d783d488fb0ecc23e44dd8a361372226c51f0899200640188008fe7200c3f947e790061f9a3e8c8030fa11e8e40187a28f27200c3c941ad90c606b23d7c8630f5d20b6431882c8feb218c428479190c61e423d0c8630f41002e3fa800a8f0f1fd43c347858fea1e123bbc8570eed20e642b883891072214441482b910a20aa3e6c8850f991f1644287c48fb722543ed4843912a210a445c8a31141213e451884e8fd7228c3f547d991461f623e0c8a30f811ee645687b88ef722b43bd484d915a2132420c8ad108120a645688288fd322b43f447dd915a1f7243dc87b1115215643d8854909721ec4254155911a055241ac88d106920864468820908f22744234833913a20ca2a7c89b0a9d1da644d87689077226c41d472391661c8a455c8b70e4521ae457872290d322d4391486791621c8a3dcc8ab0e45153e433854e8f6f21ac2a747b590d2153a0d6c7b903591ece3db81ac8f4b1ed40d6477b8f6606b20aac7a502a9002e3bd800a8eef1ddc00547738ee6002a3b8c77100151db63b6800a8ed31da400547a983aa146429a885b11461ea40a4817311421b243748859115a1fa4177836686c70e341b14367871a0d9a1b4c38d06d1128628e84a0894b1474252449f8a3a127a251c51d0945114628f8450889f147c227440f8762103a209c3b1082510361d8840c89030ecc24045338a3214ca297c5190a5d14c628c8530a4e7078493941178a46045a2a0c5210a810eae0f383aaa49307cc924525b83ea496a92ac3bb24a9483e2c3920ea40316bc900521383be484a8f1c75923c5124e33a8492878f0eb41e351df871a477a8e9c3af23a546961cc91a4a303142c8c042a387320a8a154c3990551118e293846284cf07d4133426b83ea09aa134c1f504d1139629184e488470ee4211517383ee45ca22ec52708b9116e293845a88c3)) (q (ReplayFast.packedGroup 6 0x357c1418c82a7e31c1c1c153ef872e0e649f6c05b04294e063099380a7a713149e953eb871a1b243dc53e98fba1fda9f3c75703ba0b2497f53e583ea07cc15153e3890e12f2337c6730cdd3f0e7e193e1a28a0bdc81a53df8e4e12ea99ec0b526794a3e27886c70e9607549479332812b0254045843c9797077c0598bcb0a6d4f76028803300ea1e041e053db8d2a04743a881db027e1e643d08841112e128c36083cd0b660ffa9ecc1650dba13a2971c75d25c51a3e15f868f258b4b141d248a183ce22829ebc74b09e214d28b0c72922c20a9a9a5c1df08ce4d2a9eac69b024a0c329e9c11d0d2a12829e8c7e10fd94f3e3f5886aa79b0d2c9e34eefa2423bbc11b905ca79713dc5b053c9847640729e3d3c7279240e411b90e0a793091411f900ca78f3b2c77182391d45478604781f523c14f1627a8c24a57f07540a584f3257e14ca07dc33701f54f0e19b811b0d2e0c329e0d3c105060a0480e53c19e8609fc78a53bfa77e3cd413f8f0aa77f0a0c140900c9eab3d5413e903a9eeb4174890827d1ee94ef62628c10a2df45bc9de828304fe3cfa9ded11904fa3dc29ddc23d222d4ee609784bca5d31b1c97453b783b6050a9dac6950d7903ee08d932281ef03ec07b81caa6471d440ed84c726454ece3b191d0a7630e540ad81caa6ab02f430e9354a75f057420d84eaa75b1c9436b86db22fa15ba9d5cbf708ce2a1224fc1bb079a115424f847509cd4d168b19344952b2a5461d8a9908ce302a54aca9508d611a46034a95952a119453c53a98c5202fc23053a784ee340a969c15901724b4a9d2c3eb07d20952955c12525554bce12e92f2a74702a420c843aa7430fac1f48258a73f061c8cb539d8262072a9cdc36922ea4e663f587f8a72f023c9ca5369a6d20f129cac5e504d54b0e0f092c28d33141c34c5393865629629c8c66b105d4e3e335868aa71b077490c875723f61fdc1d253498d962a2a99cc7b926711ece3aa81df2691084605d8211054d1e9e3d980d88267077c28c80db0f121e3c3bd885f026614da064c041015903160a4838d03a203240b780c5019e1e943ce813c81931eac3d3879d0ef6032409e537da6fa058416d538b8b121a1a9c4c05104054dd63149374a70f0a840e08326a6fb475c9be82dca70b17b4136538382e6068409e46eb8d8e1baa9c0c2b70c854bee97d81788f530bb476c40a18f5202845f0537d8ce613a29b9c2a104c6460a944c2d324e92f2e2268bb39056217a050c0a115090eae16791de81430de40504285824a4df2050c0a10eca4a22050c0a1184e0a1461182c308d61c6c1d584f117962ecc60e82cf0daa0b74863428595d6075c1c9834d184617e4161874908d61c6c2788bcb2702497c60e86c90a46057414280af017e036c5fb87910c22221c321537181e20b6a4e0c12f09750eae161846b07562f2c5d982cf218d26f60fc902087571c6c27784f1183a057427480fd091e120c17040a1a3d20e4c1d58c2727064dcc9b88aeb184617e4392871b09de13c44e089bd17962ecc60e86c9029a02845fb538385864dfc9c0cbcb116e2e429bfc46b18454dc658482c326e14dce2359372a6e32bac9b88b5ea51f4a3c374537d8a3a0e3434d82cf16870c2c43fc7e711550a162fc874903960c5415082a704b6183c321887d10fe1fa43e0888b050a1b9c0fc82ed06ca2d0a974c74b25d14dee153820904220d529bcd275054d4dde1dd83b909cd4dd605f82a6a6e711a44548c069517097490c8a8b06d14dc619f934383f24032955c69b061522a622f923d253d1ea65918a850f52309c4548be0a52310740b184ea965310545945213a55605ba8edc1250d3649c2454c8a909de22846114b298e4a1ca458cc4eb03761efa584c34d23d21c9c394936c9153308c3b2853f0a0222a43638c1c915322a40a58c1c91531d240e885f9014a22a2548c7b102e92a2e3f587ca943f052436488a9915205d23d4c74b0f522a2c5968a1f08d6077c5488b0901620adc3c9871b09de13c459486dd02ca4b3c2758b19080e4cf2548c46b0e960b0c2fc871b09de13c459486dd02ca4a949a1471b8bf20b0c235874b24264a4442f871b23b52a2e542930d184d298e02380ac8f532c8c3a581d509ee4dc454c8a63071a052436487a908ca29e45488a470c264dcc0ea8519141a04140b987a723ea1ee442d86910a6612fc2618a8b025e48529b9ca59059e0d9c3f887af02e604145064a9188be4a7c203841504b62a441b4937309b94dc69b88c26a6e71fd43f8537189ee1d2c23587a917954dbe0dd84eaa6d7081c15182a10e6e4daa3bcc44f089a16543bc8412a6db081c153936b83820c929a1cb1909d602cc308840726854a7e05f929ea6d316f49b3c76f100d4d9603581fd0b66095a9b1c1e526614d86021805900514d7e021935d80b201ea9adc79d0ff60e929acc5850d154b5e36892d687bb0f7422e529b82964a6a95dc1e125754d5e2a985630d154d561ee8460a6a70f641fd5351899a122a9a7d23d0871213e427885aa69b45d40ba87af0ffd4d2e05980d8a6931844928c0b324a14d1e2d9806b07fd055e0ab815900514d1618c82de8f671e3c3d953438c8647bc226533990fa190a940c53725020512417c58d0d151f461e6844e8f27184c058882f10521e4c3e8887d26714d0630980b110b2217c8fd878f1106) (ReplayFast.packedGroup 6 0x32d6a0f8868995f04dc03a4cab8b0200fc1e24c878b124ffa641c7530d7a0e9463ec801113131be69c923898af1d4c1d2426f800e09bca058d0c98a7063c0884bc78aa6335a137cc7d04de32ec3cac395072635222f8c77d101d0d3e1fc825284df0b9c6844007800e09bc63e42e38ed21e52137c2e3072a0e5c1cc839305b60b7400f85630cd609bc67f83831a4a1cd41ca87410e5a0e641c98381032a4604697870d085e346c2698bc704ba2e2a003c34f000e314c2f88cb498a70d3c00382f718ed001e00382f70be236e41388d5f1b0d001e1ca839705ba332c2b1800704e233122f8c395072e33021a7c395072e4dc2003c395073250ca000cc832872314c63785f1000209c46d98c570002001c2bc8cd5069e320a639c59500a616ec039846907a917c62f8942d18a60004641827918df50dc6b545f18be600042f88c8290e3014c4384c618b2a316e31985ba98a7314c62bc3bd0002320c62b8cab1a1d314e0008c8318a650e462b8c8704e2322a62bcc832872000413e82771acd315631d85ba98a7000464183970732314c02d8c73043a156ca188c5505ca35b262ac001000e15e466a8c83069e36ca629cc551a2a320ca1c8001000e15e4a0d83c5100a20446578c5718a609e4637842f18b6318404485dd088e1042657cc8328720004003857919aa506c11f942f1ae20d3c13c8cae9a2b320c0008d6f1b21343e64194390002321c13c8d80995710d421485f11b013156000803105ca0bb4655940b18a932ae64183970732016c639821d1bd615442ae868a90e3111c1ea400799aa320c0038c731bce00041728dd0800f3354641941b10e2001c7338c4d886a0ffa003c00119aa320c13c800690e33354655800119aa320c13b8007a87235f2000c00118fa001c1408d02800321c4626800119aa320ca0d8d331a2a510c6878dbd287233fa438c007189a000c66a8c8328360e5c1cc93ef00b6087c10e8d331a2a16447368d0f0852348468d85d5088e3674208882110e139b664193ef1a06001c66a8d330c6a15cc1cb839900b608742c8821f0b7634e6439880d077d001e6268cd51906506c6998d151a7216547369449085e510c2bb8d1b1a424fbc223821f1a06001c31d876b287f21b42dd4e6d989a34e4641941b1a2a3354699873f038e1cb463e80391cda343a626cc4d287e511ca24cd0f086a34e2a23cd030e7e1cb466a85f30c9e50fc6268c832836071c1cc83931a6634546878635085211846908d1b088e2e1c1568bd4a88b0abc15f8b7e9b3b15cc2dd86350c663672a20c5950b7550fea1f8c7d1a72510413d8cfea88350e4641543f989a3354641941b0e7e071c3968d331a2a343c63e8e6d884e11846908d1b088e340c6fec6550c76034c53b4dbd885210d46908d1b1a721754223808910de363641f8410989b0ef466a8c83189a37f469983c5100e1dbc6c64c4d877a3354641941b1bfa34cc68a8d03189a014c1228895101e1e1403980d51a4133566418397073246441258e6d19aa3434a1f8cba99ab39b46418397073246441258cd49b03320ca1c8d811b2236cc6b3843504ee322a6c0cc83287209f41388d6f190e10d46c04cd5a86e510466a82eb1b79510617894409cdb0e5c64183990b4a39b2a21c03f006631326b7c271287235baa20c2e5286e3342a1fc2e7286e3422a1ec033078a1e040394d6d84e250e46b6543b848e00cc40788070f0a1dbc03a833724713746a1b8dd0a8730e541cb8399282f09a4a0b82669bfb37f42bc85771a1d37f66fe85811a6550a63f087a4a44b04749da8e05a35604fa6e0c2b727021f2432f4d8da83634542ca93ef043e340c2dd863b1a4134fe029807499af158c343434fa86e0d3c6878dc128720bac7028cd70b121c1c912434fa86e0e5c1c9834f1a1234fc1a98d0c9a7f0e541c982e927e234fa1a7c39507263634a1d82e527e20d3a912c39707321a342ae8e6d843a38860068019022531ce12493ee869f489401f941b1c4239b46f58595069e0924639805328520f12912c3970732087c10b93ef0aa215749128e6d047e31caa1dd4371bae0e541c993f09b1b50dc1768d8d04e233ec6b554399a1e0bb46e05437872a0e5c1cc943585ba0b6c2ae8019043950ce047826e8be31cd41ca873f072e0e64a18855b0be2087400b8266a8630e541cc827f04f209a46b3542f8062165402983970726203c40387850ede01cc2dd82e505860d4c6c74caf872a0e4c13b82eb195e3524677542d872a0e64a15c5ef013609baa14c3970726203c40387850ede01d42de834306a637aaa13c5dd08211ed63da87e4a84b1dbc41e5423898e30b2a10c4c318710d3e1cb8393069d507e28f80b5035950764ff83351401506e1cb8399283316bc033821ca82f156ca0ac0170439504e2ca83d0a82302242ee8412a81f1f943d0813ea81b19a434242e3872a0e5c07e867505c5358e53682af1701357e1ca839927f933ee1ca8399265d320e6418cfa9a93063c1c04cc18cd60b72641cd5f1a920bb46b182eb19820e541c983810706063c3838c82a8170e5c1c98352a8131c1c34454078cd24d62a02c80d0789500e0c8915ca8031c1434453ff8cd21c1434653fd811e099a9fdc59500a60f5a9fcc59524714fde2539242a7eb198c075847ea7e703cc0894d5f872a0e5c16e93710cd6330417b8d629907))) (q (q (ReplayFast.packedGroup 6 0x1494291852724b20fac6ad8c6903de01441198d7d005a03440398a7f0efe11e43b44d7f9c7e14842928c11092e385c1f58d7f18d136f626985210a46149c5f88c191b7a374e2338a7e9b7b14842918c190a4a303c71e84c32545317e29085251c5238ac7168e270a56304424b8e0b07d635fc62f4d37813e502421f4cef98d2135470b466389a6198a676c0f105c131b624b844718d932b665685210a4a33bc60a4cad8a42149464ac4c7277931b629085250a4e30045fe44d581a2111c53840098a42149400484cf1ca9002669b8e5f001231b46e98ced192a04440c78cad0a4213542618e411aff034454044d58a4214946bf400989aa38040048d911c96148429283f507d636f472a4dd3801213547008d911c96325429085252496395409b8c6d07d636f670d84971aff39042958c109a6f135470080091b22392c64a85210a4a148c29387090a2a064c2128ced1c8238c49258e55026e31b41f58e1b135f125c2238bee89ab375c26a924b135d30d602a859d07a926be1e28805077a00246c88e4b07661cf40e485210a4a148c2938e55186a30646088bf3135e11dc24b8e1b24b237ac2c8854f081238c49b88d7f055209845c64c359caa325429284c3098e3052600c4c7180100260048e01186a10cc72f8e710e7a1ccc39585210a4e390421a8e6b0e1a19343728c45984a2fe42328c28986b00247008c950a4231141fa8e55186a1314677c4c3184530d673880091c0231141fa8e550e5633bc71887330a42149421284271cbe3904735870d0a561b9461a4cef87d6386c64a85250a4e39042238bf7098a2fba622ccad0012380473887330e5631b46228e311c82109421380d11cbe39ac38686e5150d1dce3ba8772988b31146368cad0012380472080d1088e386c69b8cef1cbe1cf4395852115021194218864d150535762928523091a491c00c855d241933be27784d319de392a69bc3e727fd33be72f8cad036e06fc6ce8ced032e05b450c4c4598da32b42938e4101a229c2349c82119dd002600484d5807e34da23fc3430d050026738932900110a460ed87510a66039693586c0801336f46768e711ba6196c9e7857d078a202c42a88051076462c3b583bd192a0d0c33f94211cbe134c26a8e3126e235fc004941b09fd002664a81db0ea2131ca058525192a131c3a881db188a145c293847f0012039409f87990f421dec44b86c10d261a5c1eb8e1b24b2357414882049b7b33b47388dd30cb64f3c2be83c5101621ec3418dbd1cbe50860c98110a837059c0884dbd89a61b947188e6b26e210bc6bf8dbd1959374e73885250a46374a9e7ce710a4a148c9e78dd39ba6392a9ffcc950a4214942918e5527fe508461853ff8a42149429184c52845374e1dd84931ba636749ff53cf9ce215f41e288051076196c23e924b279d45661a59158a817456403593daa80b017490653ff85de33b29fcc465183529ce068844714e54fc604f81b7037e148c080816d032e134c58e53cf8a42148c60c8e552773130460e4deb8a4a149c72a8c771bd54e262908523164a307c2798c24a6e3148c2939367813617bc211534d81e219ac1704dbd84ee34da1e1c03501c60ecc6de83c2a6771c2428a532985ee34da959c01701594a8e2918ae4a4a32b9c56c846515d131ce1648c72a4430dac1c151898a4a148c6c0518186d60e02750c04b0225325664a85210a4a2b9c2678aeb09823952746c0f1022539b611293dc9ccf19ac3464deb892e386a6f3c0b52675325664a8af11c81375e2c08d3695e31484292852715b62bc42328af29bab149429184f1181d37462928c169b7b48840854847908e201a6bec5250a4e2fbc2338a7c9adb1cf4395864e98e71d5c30881dd08d231cc1d24d6ba546191265cc6cb279e0eaa64dc757073d325639e872b0ca931ce95987fc8d6b0ef465685772496329c65c8d7d1ad61adc64a8d6d078a1ad46394c8586020d52639c1c50a4a1ce42938355188e0c9c92c83fa988f16249c746b59902201c3b78cad0d6e32542c485f30d6a09246478c8504e2165c64485bb0bca1c1c6de46b5901e1e1465686b50a4a149c623825524b2326c6398d3e9ad735f465685771ad535f66be8cac9973492c6538cad19721abc2bb8d7d1ad735ac439880d1ada0f126dec62d0c1936e6a0288729b3b14942918d869b2319a49234d8781e612326c0c3bb092535f66408239191d35c638581930a2931ce403876f101e1e14402876b0b2a31cc67a80530b7601cc30882c303ae49426b7cc9b24b232126b6c03f190135ae2bb85250a4e4fe464d9259231232126a4cb251a7313c458e4d338e9a1b1c9944d2f83e6094a692d3670b75348602a82009687169466a46158402080c30a86971685346e3f583669a2b345417682ef1d11345674682f71d41343e2f28d089a1b0dac18782da9a130dac1364cff876603a403fc07f0ed133be0418cee99eb165402983d499df175420848718b2a21c266ac30f043533462cb93888f6f1df43db4cbb861e0b7a648c6a5277131de1f2805d080909be26f9254800f09bc0038cbb19220bac63b4ccb8ef61fda662c6690d1533060e9934c9977357c65d8cc51abe0bac6b54cbb9976330466882f71bad330665d82ed05d633d265dc395072632ec13c83830e0e33ba65dc27905d60e541c993f11ba9198e07586630901) (ReplayFast.packedGroup 6 0x9fc70f45498b6616442cb85950a923144a028dbd0b2e16542a48c510b2235442a68d4585d60bc46a58db71a9915266f5854898b30ddc1c145498b2a165c2a48d4b1b8a16442cb859518b2354490680190b66037c53991cf193131666ee84bf00d6149429385b3115b496420145499bba16542cb85491a9a04ec35b8aea8a97006416f45499bba16542cb8dfd026e152470086af15d5152633585970b2a46246ab8dfd01c6377409b802f0a92152c2c885250a4e37c492c920d18b222b402780190efe32643b482e101020dac6a24df18e7a07246a8830f05be0b7400c836b232a0872456c5970b2a46246ab80e31bba04dc01785490a961644292852724b2483462c804f00321dfc3c2876905c2203c1b588ad1a8a37c404484291ca937f62ca85970b6637ee06f8a73237232626a5c5250a4e352a6f5c23f0a9937762ca85972496384a6e2c2eb0a9936f606f8a7318a632626dbc24900b6335243bc80910ee17f26a5cdc524b2352a6abc5250a4e355c92c8e109ae3096410d4c59a41a013c03a4c518a4a149c62c925918a1353629285271bba49646a64d6f8d6a198c7008d6f1ae238026b7c5250a4e49646b78d189ae333f41768d4a9adf0bb46e24c998a4a149c6b746b594e603c48dc8a7301be1ad47508c989a13179466dc36b04d1311e0478d088a9b1494293854c8cc729cc06f80091b3a336c6948c81085e10d421b8d1f1a2634c42bb83bf100a20ec3318c471a153576047826a99b7002466d8d5d086a10dc6fd803f1bd615e41e288070ede36b462a8e3e9abb037c6ae8ca899b7336c53980df18a631ea66dca731b3a037c2138435193e32949258dbc999f1e1440d4c7b8d6a3262539c0df001231ec5398cbf0af235c4679843519b600fc1e288070ede333c6714d85861e0b72667cccf18ab15e411c8c549afb148c2938091084535c665f827f199d31de63b83fa991332249b88c9e9abb1ad42188c989a6f0cec680c13f254e0e82625ce3509a6393a06fc0df26e2312c68082731a0d33be27a8ce989ee306266ec27b1a01334e00f800f0225330e14182771b09312e13e80df26e209dc6b4416b8c120e2206fcc4b04fa037c0b58c4b18be0a0c6db4c6581e20432625cc4b1a7a037c0b58c5f8a42148c6b84c5b888e30d2625c2811a0d3106021924d02251e8e2cb8051046608023b6ce1f24b23582356c1930a42148c99d46158bca09b22a6c5970b2a135667e92591a3111ee0f08759074a4794939416b99c205ac671844719c6002439e872b0a4e37f4667416b99c2037c0048cdd02d6135466d847b086233ca23dc5270a4a496466183eb18960144119802d1aba33940f78083076229cc2b985d508f621b462d8ce288f71da423d854e89ab037c6708cdd010600242a684d519e5153601c8577078a201c3b7880f0f0e149c2929259198629cc29085230a9a16ec30a851502ce029c671846b08d22fca30ac57700720f14403876f14e6149c2929259198615342de870519ee1abc9258ce68a9b08b466744d5850632fa0b5ccdd0a9a336c004816b18960fbc02e84d5241a33dc2a8855d0e121a320b5c0390aee149c2928cdd24b2330c0f78083076229cc6208517046601440b583c519ee20144038d91231620443b4876f19ca080c209811f01d616f42dd943b0bb61d3c30a454d87d6312c004873d0e56148c2188ce319e619340688633151d13560418039001215dc67383c5100a204420788070ede29cc29085230d5e16e461c846519c505ae2ba8051046600b404183c5100a203c403918b10221e143b782030402104c20780730b7a16ec34b80b50c26176c06886ad264a113a06fc09f001214940db81bf0a2e149c69b84d519d23384620819719ee0ec4041857501be336c01c83c5100a203c403918b10221e143c3876f0eda12fc5398c5f082615342ec85db18ca337492c83ef1986312c028816b04661da491c80750406047c35486b10d5a1e8c09f4c6599ee33a462f808319ee336c2ba8039078a2014408840f088e338a62fc5250a46134c67283bb092626be4d78cd294e7149429385970b2a330c92c8cdc935f0bb465f476d99ee33a400485210ed9037e67b80090a42037c3b6cce70d5e390461184f31645037e06f8ce509a6338c291852707ce0fd466e8a731895037e1da808307621494291849319a6491c24681f10aba037c00c83f5241a312c66e8ce3005a111c029876d102633d226ac527135e35f46ce8c5f1c3633bc1f383f51cbe38ec70884d518c9397e4d78d7d18be134c70d8e4099df36742918e5f19de1484611852b1c75397e2918cef1c89386e4d78d371afa317c6ce924b0a4214942918e5f1cb6386c7284e5f80121abc6de8e4498bf14842928c5f099e38aa62fcd9d097e317a72ac5250a4e165c2ca8d5324b2382a0b5c03902d6033405347a38f4622aa6f8c5250a4e165c2ca8d4f24b237c2725c3cd07fd1dce1d8866301d61dca720c523183938c626c84d724e138966d4827d1a59384e29285271ab249647094e1b89a630642608c0e9c0314942938d6524b23892677c4d3183926be0048d9d1c8e38b42938e011bf638fc4d78e5307ea0f9c6774e01813e0ef421d4deb8a4a149c2cb85951ab6496470b4dd78bca18326bfcd2904fa36926bec09f087526be71f8083076214942938d7f1afa26bc70b4d7d9c7e)) (q (ReplayFast.packedGroup 6 0x4ba25e5c467179537063098dc09bfb018c9a24dfba7823dd23d9c4690f6537c60ee93009bab4fbc8bf4dc9855e37226a5c59f1a9531a60ea8c6894e713cc5394c618ae631826e8cdd51ba137b61c8941e9bd713cc9e24de985924e326f2c0bb22c10ad60ee82b49bc7077c98248b38ea222ca6efc76323d10836095820c99a308cc6684ddd8d3a4f8a6edc509275d37660ea93329b9f141c96b414d8a120532442c393110921463ac88509b97034c06a8e789b930aac4624dc58706370e1c48dbf82b60dda6dec577112936de9e3823504863aca6cbc57d0789362e047805700b646b46bfd31904cd35ce2b58569230a00a41f084ba9adf106405c845c93831a944e04d6d8b3e16843a14d658d2e0c2a6b0c50526c5356e047808b23292ece29a8bb3089d35660ae84e89aaf079429d4d5585e20bd475b4d538e6e1cc433b926c9a9f1b546a74d51837206c40cb4d4f82ba120c28484e89a9b179c2114d4b8bbe160c2b74d498a1212426a3c0610395083610683249a8b01ac9e382478482091c9e44d0b9a16346668c80d101aa3cfa68cce8101a63b42685d10719fb3ba40678f64997732ec17582f7226532ee7ea82ed1f7532b665682ed05d63f32656cfb905ee44ba64ccc99226e0bdc7df4c9985da0bac7ef4c938cde0b82636c1f3076e16bc3664c6989e614ca326c4c10c990bf616782fc98a318842b74c338a021054594853f035e06cc27587310f7d300e16092c897ff02cc2348611089d2fee0f387650a792bc6047826c95631ca4398870c94e7052c0ea81748cc70cd41998afa8c9b1d449da44d59c724dc46c542a585ee0bbc6854215881206dc0df85b324962ac46c884d5042a329c72280df02020a940cb85b301be394c0b6873d0e56148429393f1163e2c4c71584271c7a19342328b20854b1cf439585270b6610942188e2b1cb219343318e3c842b2ac46c884090e7a1cac29385b3054a08547238425086238a4727864d1c76198e223863317e90856152840909aa2ac42d98497042a040406f8663195235b42128c9f194231b457842158b66102455884970a421494293821508622fbc6088d6d1826119472186351b4108562d98a7315620a941de8bfb042a34c25fdc52518d204dc57142a5881213542d982a5092e13bc2908525036e06fc5fd8b1b032e040406f8c110a5632825fdc4970a42149460184f318210a9627784d51b2214840db81bf0b66329406f816d0202065c1528e3a89ab2ac46c8840908662fec214873d0e56149429385b3086a193426a8e3f1c8e38b47318633088e125c5ff44d58e7a1cac2d9864d0a42149c6198c4b18a238a426a8e3a98a3149424b84d3182618cc7134c3398061cf439585b30c9a14842918e4f1c7618cc2958c36980714942918497181d2fee55884330852364492584090a46149c2d98e2b1ca6391426984351ada396471e8633088e300a593c04302252ac69258409079a16cc1fd4aaf9b9a0bac6964aad8cd632ea554cd49163d22b61b583228edb35fc65247418b12489c38385630c191ab63a892be8a9b2fd46108467150513562958633088e3012152c52b163d08563a081c905ee0bc417582151aca37b46ec805b04920c3c66a855d0549085617582f1042a0fd46a78ddb1b8609241878354842b0bac178854d09aa353c6ed8dc3049219ac10a44d588120bac178858d09aa36fc8c4866b0d0e489c6f08709092e37946f4873d0e56148429285b31bbe1934295863318651356204873d0e56148429285270b663644356843308621354326849718262fbc60884650eda3552356c58d1b221024175873d0e5614842d986ad0cd61a3445684971c8e38ec383852b0c9a393c3198c20915b14842928c110eda356c2958d548edb149412481f916ad085639e81c900b60852356c1010a4214940db81bf1b9e372c24b86ad1b8e10a40cb8c9302da2c9c2958dc88d5b1494291852709a62fec2238dc88a9b0bac178873d0392378c6ac8dcd0492016c3358215861e085416e836b2329152665382831cb1135665282831c9d124e6a182eb1bb111de1768dce88131024292852709a910262d984770812380413f849305ee35ba249c5250a4e1db2204c40908ef14942938d9724b2351a204c5b308121534628823f2496198c2928527115a16cc39e872b0c9e09546b0863516b91026925854d18a208fc1788d4d0926355c1d9857903da152429085250a46149c2d98e13026e0bac6a5866b195a49646a3825504fa2abc5548ab1155a326426084770b7a21b42a785d308121ab2656cd511b2e0c3c16e836b04e235ca249c4931b223802249c5250a460eec24982ed1a951ab66be8d528a9b33f47068cfd1b2e18ec39585b30e7a19546a88cad0a9a156c2918d190472351406f8a73193236743568d7d1aae385c70584d316ca083c12491671a9a0b946a54d4599fa354468c805b0a9a15743a081c905d60bc46a58d4d061e0924152c2dd06d60a9267ec5270a4a496467e85270a4a49641f58d4f0b6635145398577007a0f14403876f1aaa152462a8d469a8b149c2929259195a16cc080866319fa358413f8d46995b38046a283ef1c261abc6568aea9a8b346470082f71aa215342ae85b314e60bb41798d4b1a9a0c3c8b9454da80a34642a68d4b280a35442d98d451bf51536a028d1905d616cc68c8d971ade) (q (ReplayFast.packedGroup 6 0x161c2c2872923d222bc314928b0aa64a0c8b3804726262a549078dcb1dc60d0c505520f85860af431b920ea62740d4964d05305ea3e12941c8af0c524a2c2a98e45280a508ca0f8ee30482452e5198a291693119451847bb8e5247a4457828b0366154c91c83c90f76163c5a482a115e20dec3444b498aa63914a118b49146545060a68db70ee541069a282c105860ac451e4bed95aa0d0c5f64f1786862ae2787d14b228618d48a04ee38ae240ec8188ea304ea3ff47228fe70456401a74dc0630435200e4018ee3045a3af2401c245045641f2102c24104523a6a0a6d3c5029a4104941824f1e0a39147dc83a70b0e1cfc39e88af05160fc478780e10b3a01549af8355060208143de880d10053c167828f16a5470e9c39f873d24ae01ec0708058a5074f140a6824f1b1622ba7fdc2751ef63fec1779008a0834f140a6824f06b1409e0ec93129f07411c7c182ef204d200e82082811e1a200c7785041a082200c7c54e71973a0abc54d4b95811a4a8a0a6c14d07924c920a6d3c51ce2510c1a6807900ee48e412492c90792154c2a8862b074e155c39f873d0b1e05341fd845307b21164544801f011a4e72544c0c9032a10e20a6c679074e0ca41f7922311420534142c4570871053639f87310c1e117404880c923fa0dfc1bc814d172a0abc5498a9914ae2a6c5308a89151e1d443638284972b2e6c5ca8b99173a2de428e86950c9a1d4494152c98aa64dec96482a0a6f72bc4822c379233d39c69e29443247209242b89345051641146fd8e710b1a0fd48b6916f0d5e4a2654c82bf17d941161e493c5288648e49a280790492459c07086290aae154c394858f06a64ebc9448709286e14fc9f48a829feb47141934f0f9e1e0a048224fb99fea0a047814e6b9bf618d473548afa6f60b0c15882bd14411dce7dc88af05821dcaa21d3c524724dec14585711b1637eca2183c91ce1510e92b80452649362e02092571b154b2605b80c906fe0f2496453ff86f20322738d3ff05023c347388f02a7ff41047388ff4a0bb41441408f10966b2cd416082b1057a2cba5bfc16506ed2d26a0f824527fe417259acb7f16920ab459a543b80ce0862a19ce9b045a3aca940c06325013fbe757822b1fdd508e06a94230536507aa17d05904ea400a907c571241e3ad47fa900780a250f278bd00704e63c5a9ffc27520094f162a993c527fe50bc2c285cd2866510c5418dcb857603546e58b691d6e0deca1d54439d563fb4829943704560dec5b4943b8cfe2daa6e5cdcb01aa2bc4a0f5437a0a24f8c1408af11e2150ce9e2942f0b9a154c7229433280950be9e28553285e0954a02943728462a0aa1bc29b2867507ca18c0d5150545ce05b9172a85f4f14a16cb5d05762a0a3ddc5530ae23aac82794051fda09142cb87a30f7616eaa11cdcb01aa3574a0fceb5283709d474e4f05850209d4782540b9a2a3adaa02d05127c60a0414d8d5d1e214ffe9e28fb9268a173412a93f1840e0d4a906c75303b248329f4c2bf17ab2f542338be8a7c7414413a8ffea79f07649e4c3a118fa1b029e2c2c3057a48e42e68a2aa77b2f7c8998c20976f047408d8bb6a75f03841a9928907054eb661391bd95d2131c610477185762d72083c67f185103860dd91bd054102860508c3e810f19fc3a380b30a3e075c35e8897111e1e8441681ad27d61ee409f8143089a038404386c7020a041c036815582aa1dc29c6c16502ba0e1a9bdd37b14660aac522537b855e0aec59a4abd94160abc55e537386da0b82944d28903824dca944c73f0e7a1cdc0e59289064d4da652b933b83b64cea9a0c2af17362dc455e934117314d16a228a6b055a29129a0c1df2677131c34b811b0ea24cea5bfc2b905562dfa7dccfb9115e28ca99dc53710ba4cde3ce87e11126359409f82ef0d793f4e3bf80729fa33f4c7e85335898e1ab27eec2cf1ac93f4e31d86371fb93f467e986351fa136de2e682589a8b35146db53338e8e19fc35e532981a63c4a6c5c73f0e7a010403d8d8b24fd4c962c7922308854c6634b811b24e14c1682b822d1fdd4c068cd81caa5ff372c78880cf1d554bee3a881db098e14da959c00d25654ba682982e920514b5e1779028a05f0bbc8174fe585de3f92964c6890b1d4a8e0c080aca5074fac44748198f7a20648e95281862a086a939c4c525c944ce0f09132a47339ac31b92389cd739ac82e52398c6a413a912c053287948369e193e907413a960178ea4a37b0dc404b9318a35b0dc4136517f8e7e1cf416f82dd06da03d40e55173811e0a828b3c1b30316467c1505161a50614da89bd27323ca2142899c759266e2142897c01f01593f7e0e792fa81cb039429b4fbf8d2e1b027ddc69710fd3ee615f82bb16911e063c088949eeb49ac29b463d90be220c31e4ee9867a0cec57e4e71845a394a735c63b20a1397e14d862a83e3020c0f84e5581ea0b7a729c5970b7621b4439918b101a00141e24e4fa47a10f2692cd250789391e2cb85ba9c8b154c2a88e448a970c3c2a58cd49c8b0a6c10c801704d5390614d82689c7f08b47f647738586289a0f8c1f10ee538ee2bb93688d1f07743474e2d898a4892715c1db250138a639893ac9c3f02ec9bd4e1b856e4cd23c9c2c30f25385e16193409c27077497f40dd83a20372708c569237935ce34e8d729c1700e41e24e0189e2) (ReplayFast.packedGroup 6 0x8b41228ff71d6e39146c59009a01209cc78c544d85762872951c2bb15251f4639491e906522c24314860f205a1d3c15e93132896131c51484650a6e217442c879d10524a8c96b81011c5604fc03581a70fa20ffa951c72923d20ca4584873f0e7a183c187831101c2072c057844f079a0ffc03592a30282004408282e106f21eea514c2c31451512e1618a30a627076c0eb8a30a05b0af49894f83848a08dc7c14b0b963e4cec5854c9999323e0e7c1902d20bd4b5e65d905325ae3e12a05c05327f6333c03944418882502a7afc11d1ebd3f76a2582af16e23f745bc544b94ae29847eec11b1fb91e6e33f87470f361e84445889726d31b9c38c86bca6832da4854c2bb15313ff654d825d059e19fc8544b9797324d049b44a8f951e0abc5cb4f299ffa3c2c1388f289ffb09f41398ffc97332a4c1578b98960f28741578b06a893017422e502d85de0bdc816544785620b0c5234a3985620b0c51c544585860ac4521544390323482a1bc11b0e9e03ec9db863b0f42225c7df53d5871e1a6c43f93d4a8470414591541f823a409aa0aca0b057e2b52a02d167280a0afc5415405a2ce2f7a9f4c5010a714f168e48142853f076c14f53af825212429cec11b1ac94d7e0ea92b0a57313ac27281612481484e3058a9aa41f1d6495c8850a3772be454f92bf15ed45fe3a887b49ebf04147af51398d2a128a85ec88b11211ed60ed87b49f3b046c09f4f8399323e22656ccad1f053d7e0e79213027d3d6e7ce82711f191ed69e184c70f693c8e07081ca800b156400246e38d2e0cdc360429f8eaa18f429b424387b218aa0a6c0f90395051637187b8800b05140a687290486173479790bd000a094c456829b036247a4820400584fe09f410f829f0b9a37ec79790bd00f2154c2b885510e7e1cf41248f230b2e16ec436887323162034002828b055e18ac820826904d62af41d383790172195c50e81051dfd001613e827f1a4200147af83eb078a3d6a85ec5530aa2095412c829b208209ac1a69414a16b488c45050b3898e1d44853c14323561af2832c86d23163482787c12f06490a7e13f827d0b9a44e2121c145043e05342a985511e1e1734832829f04fe09c4121862b1aba2af485e84450ae24d7c85b88070ede20cc2e0944108da42d426383ef2175090e2e6821f0ae2090c1248207053642bc85e935f100e1dbc90785c084870f241215065828a053478785cd0aa60a7c020827f04e241949bd90b6a0cb18ec9bd90bc853f17342aa855104b209541a690a7043a0a6c14f827f04e20e9c629917f20ca3e6a853c73f0e7a003400b805f00c602b40f191baa0cb0bac8534f0fa73a05147879041029a09c413f85cd043e0f249d78243851615c41219065217a394c85953af8b9a087c2b88249053642bc85e935f100e1dbc2e0833d17d94e7682081450b9a4e0e12a820706a60962787d041029a05149c182c305822804138827f0b9a0f243148a650e523c3c8b980c925a229a423290b704870a741214f0f8492081c787832f14994e0e820827104fe173412a829b217a18ec85b535f879232ac8594d218b3a34829a2c1b1097548e60d8919ca2ef06545584fb981f24dca76fc0f709213a660a58a910dd51d26082813c8883345474c82eb1dbd05e69c684ea82ef05dc0cc8178828b05343a48441044209fc797827d1c8a3c8a0a0c14503360502220c4411f7209fc13e8b03156604140888efe9f733ee42c2827f04fa44e66fd863b1ed142fe0e884f71bb247dc42e885b019e1e748fa93829e9306840b944419f7216343b985550aa60de413f8f2f04fa09b491e801f05c23d241758eff032611027dcc27f1e5e09f47dc836b1eee0bb47a44fb98aaa154c13f8f2f04fa09b47bb801f05da0b847a44749829a07e43a48b5c944b227c3734749a17e19e43b98c530aa609fc13882c30e921eec16185851f7227ea3a4c37f06f228dc5788a250e923e6c36482eb0dce45dc1b250bf98a6154c13f827124720bdc17590bf188e44e291ccfe11f360bb4578836b1f8147de27b8dd923ee05e27dcc1051fa11eee15e82c3142108a692c920305410536394814d0f7608a47dc91e903624d147829239115b154c2a8873700b60a6c72088ad04394d1639491e9079217342c788630122488c21c532593fe0b0c77152398b9a094a7dcc14d045217347dc516785820b0c5335141a5120b041618a6c9f734104129829b1f72081c91c8ee29f7340ec735c2751ff92a268b482c32759090e39f873d01c201048b380590c52155c2a987310542023c8cf8a890052065421180f709d108a63dd814d264a1dcc9458f05228239147dc8243045216141fc916d22de1acc9894243915e45043148dfb1cd6090c5a98a3316ce119c82e53258f76053439492ff0ee5408e81182ef1efd4bfe02091e9243a218a6dbc24304523fca5cdc753204d1eee0a685530aa21ca439b87bb1b6e47a40d892ff04a23c1414d8e4104d60dac00b8323043929665cd82af153127fe52c8343066227fa52cca59065e283297fcdb7251622bc3148e852282090499292ff14654c9612082c3146228a4232905ca62728d41618b68a5070d2c5055141a77e40ea6dbc7732082094414d8f048f7705348a08db70f75284e509810513f93b8e771920f86860cc45644ee3977e0cbc57e4dcb85860af451547bb8f76))))) (q (q (q (ReplayFast.packedGroup 6 0x1824558542f86460c840958218a7c31d2c08284f71e9149ae398873705aa4f841934b978cf22ac207dc1db172e49ac263875101f54f8e233933aa7c306e41bb53db88ea4f4a9d7c4c726354da62ef860ca6cb07cc0fb8320a63b17a46ae4f49839e14cc42e885b0f3a47d47a4813ea63713dc33f87198e3214ca982c59f0ba131463128c508e231c4442e52bfa886113a909c12f2426324294ac33b1a0149be25f920a9a030764680471191261c4433c93b4a42719d41934d01820a3402903c2d5064d47de1dd83b7096947260fb83bb0cea15ba584c34d1612081c0da40fb8f6a03ec9b28fbe9f073e0c22047118d360494398873710861f84388502b85de40aa361c6c32609421e8c284ba8d8708e4361471189424aac23a82cd0ced1b0e11090868d7f1b0c38886be9e0b13349054cb99e0a4f8a5beccb9055e2df28d0c0c103951c3e167869705f61c3c3eb81a121791c3e17d87d70fb21fa444883670e1e1aea85ec7dd1ac92cde59b82bb0556291a59bcb37055e28d2856c67f16c11c6642e885b1126222c35e8719247542a625d93af09694216049826aa09f13b40dc84bc9e0b09fc7824ee39dc650ba7fed1c9276d3cbe33f8b909e0b42dc138905097831d1c5e086c29e031b1c94a86ea9c9701ac7254efd9126222c33f93689df304145804ee384e209fc85d4ec1847208847604e3f9c7e3b8a51ec5c914793b8e8278221210938fe11c8e3e9d8f091411582371fe539161388ec69c0b3cbc7824cb994d230f61568a42981b27f41568a008a17142c9704bc1a17a1bb25dbce050d792eae28d8cb8973f04148fb4b9d86861d4426390a897331e443f84b97898e2dae3a8853696cb007c00c80c09673079c597c4cd0a8128f6303865094432cbc51082b9055628f2510cb2f14420ab45134b2f85760afc1578b2e961b04bc1934005800a172432886070009279659c82af146d0b2e9518b66800b00141658ae893c3049425042cb85860014502429f857a0b0c4fd4005a80a00142c18729053e4b444f082cb13ca2962581d44d1605293e5b582bb1535278631489e1053e1ca4a029207099a4b44945832903ce0e6c527834d176e292c4f28a9918162cb4050851f14b70dec0628bce949f27849a089e113cb1ca40029405053e4b442c4860b020e2284088843713ca292e0828b2093cb3e3413e8f0093c30a7c39492d1280a0a7c002858305970b0c4508111086e0b2c3b8c10514310b2e165863b1f1209f477e42cb9df209f47c2429fa80a00143b8829f0b0622bc1658ee314b22e642c485550aa627844f28a4514ae046c5258b0706f20dfc16e8a6104d23ff2525c4c703b617cc082813f0f36484a4f2c1db055e03545b8811b0d2e182c859867f173927867718b9714b10b2e51c9447288a0cbc263933b286e18ec035931b11650a7e14f86290ee2501400285f305962a4c6028bbb03ae147c08d832f187621fc59589e1020a035409e860b187a46f43cd487f8d2e0e3c307837906fe2f3461e82cf0d921d1c43f8d6493c31dc414f82cb1776001461d8697065e046c1c78a930c5230144f289e10c1e182c61e91bd010d1f4e15d846716a50b2e00294050ee218a414f828b07363b8c525821f05961f4c3eac37f03c602823e9ca9515322cb408290bf0c1630fa165c1db0736162c2c185890ae21d442638a4f0596295c3e987d502361a5c8c5880d0c162a6c33f86bd21660efc447914f0fba1e8c9e14a4f898e17cc527837906fe296c06a84671756303408d879b276d296e263875103b64cec29b8b9f178242b442d4a4f898e076c2f98a4f01aa119c5d58b1702360414305813d0f363032527c4c70ea24cec8548b0c949750143b88629053e076c394835523d206bc0f18b64944b01ac12a429f8c520a7a3e8c60f06f20dfc52f8a970d924fac33f8a24853f3f14a0287291c8a47a419480050b061f443b8875505860a7c31d8a9508ca131c5279437263a22d214fc729000a17cca0287710fa2391416191e90652087c54281db0eaa183c263933b053e14dc1bc837f10b6292c52d90ad911619fc36486e6a153076c29b885b23ea04148b08e2b0342033c0b74e459c8a3f161618a8099730e3c65c4e45a80a078c0e680050fa2087c3b885f305864c947228a9508ca182c2638a4f142e29ec08d81050f3604fa722c60f053e2a126c5d26f0a690a7e3aa933b098e28545278537053e041442c885b22c238ac41491f5034e068408e844f02de00b4a0547d18ee2501439487d1115b0d548f44771a80a00142c185530aa21ca43b8862b115e0d3412c825323d206c40d988ad1b162e6452c8343098e3f141f7845d085e3ca26c5d447288a131c3a7806b0b0616241a18d8b0c7642b413890389b174f847154771800a160ca0286290ee207340d781e31b161f445b2c177280a078c19f82bb03f20e9c8d041778e62183c5198b6716d22d4c58180a50ea2131c2338105257e14dc5e58b6510b6101c27591f509de05da6c5c34d1453081c12947d1a80a00142c585f30ae240b415e944b145211943aa81e30f7604140e6860f0686131c29b829f1c56217442c885b00d61e7441491f527b604fc0d381a1089e4fec3b58805112a07341d3816f04fa40c23b8d405000a162c2c185890aaa2c243e88d8b0ee228ca6c5d0a9000a160c2c482bb03f2182c54d867f20be) (ReplayFast.packedGroup 6 0x19fc3a383871422073c08281731c5a28bc516850109064f6217fc28901f6028417f8b8f265a2c1494587d306a91f5608281cf0e8e19fca2547d3820a073c945832903ce173c2a084bf1142194427785f30a021f4c08d813f1fbe1e6c0528a488fa72dd40b98b6e85ff0a2494580a1069a251a147c119064d0a26147861d10ce1f4c15780a1051229d428f80b506fe0abc50d81cf055628c41c88343020a0dec3da8a5f04ba052417f834d14aa046c16781ad0fe20d8a17fcf9718a63ca2144c4c7051e219c1bf87d3055e0d0c17f837b05121f5450a428986860abc1448a5085ff186c30c837f055e0aac00287290e6e28ac1a691e9035e06c419191c914320d0c26387510e6204147a484ef09e613a453f428f8fa60abc07d8a828513076c3a884c71312217429984ef0f86046c34b85190722041417f813f0cf21e6455887dd0be64f0c9ce828d051e0bb43d281690511219e3e9886711d105ce36384f5029605ca17fc105039e1af45db8897112206843d787d902de09f417f48e9855e2a0246ac0fb11a9219e47488670fa51c6633f87510e31219e15787290c1e291452d832914ee0d3454382af0722131c3a881db0a32294434b898910ce1b2452e4a77855e0aac5154a5ba3d2078c1c34a45855e0de450c4a41855e0e44394860f143a2a6c457834303c60de48f48a61069a1b247ee8fbb14ad23a63e98343055e23a24f0c1b1064523a6263875103b64c6c54347d381422e343e9837f01422c141a189e1014203ec3e988e9098e1d440828f4909de131c3a881db16da512c3048b9693c3028407d8b8e933b3dec13a8f8a91d323a41a1861b0c3a186400287290e6e251c1a691e9035e06c419191c9098e1d440828f4909de13cc08b8a41170a119c5ce494796620aec51f48e9898e1ca44578a45069a02945ce91e90d5a119c0d78a8f1b9e2e1a472c4c727c11f4e1a187d290ff0aec59947d381f6028430787d3171e187451f8b8d1286251c5c98b6d1706131c1c786970236119c04347d381421ca43e98a3f160a0aec0f18b31069a47a23e9c0a1039e2e345c98751275d03ee05080fa8f6b17a413440fb85860ac451f40a181f602843da47d1908a1ffa165cbe9057e2a4a07dd1670143187c07d80a115d103ee05080c585862812050c39b01f6187c06282cb1876079c3e8837f01411f4630f80fb018a0b2c61d928b03ce18a4605851f165a0ca41cd8a99205a2c245df80a10236041452d42cb85862a14062c0fb0fa203143e9861f0c52301428f887f17762c24165487f8e52078c8f48329023621fa062c7d101f6239458488e925aa03124b1c27f04fa3bfa062c3430c3e18a45958c0515262eec082851f023603141bd8bcc91d31f4430f88d5800a4da4525810711a923963e880fb0c3e0b2c0f392e3160604140029369149e19fc46ac1110d1223467c6827f1fc11f5646a8a188fa3514c58482c301f618a439487d525a20dfc3a78a7514aa2a5c28f86970bf21f423eac0fb1f8a49bc30f945316124c943ea82c31432079c97188d091ab073c08d8105027e29743cc82cf217923460e7874f05860414a2588c18cfe2a1a3eac2c314a11f4e39492d08e230fd421c4475a77e3d520bbc27f04e23e6a07dc5290c3e18a439487d30faa03ec9449341152a47a458481e3165a2a640528afd177e046c0ef92890a324c940828b9f018a267207dc7d50fa6230430f86290e621ca4307875102ee03ec5058ac915be0afc34b8ad523d206bc0f18a9f014a1c44a268bcb0d5a21742038af7108613b423a848313c22bca388c529237906d619b84c703b61d444c487fb10a103ee0bb87d50fa6230430f8a830c3e18a499281b51762258c07d41b58c3e18a438888d082ef1f543e9861f02ee282c15d82bf15662c2456a41778a52076c3da861f0c52001439491e9161206bc0f181b5260a0a6c1a181771e524bfc9e647d585862a141618a050faa187c99288d50fab459c58494528fa714a428c861f0c520ca43e988e511d24a2454a8a99177e2bf408d87d5165a041406290bf133b2f3c1bd8c3e8fab0e6c3ea48e991ca187c4748a829313046c34b933691d323943e9861f15d2187c31488e912c7119c5fa48e98652187c99d8bb091cb0b0c54282c30fa60ca450288d5858618a446a846514e12356161933b14a11f4ea298b0922ce1ed630f8a830c3e0afc5ef4711898e1d4430f86290516183c15d944d0f6a1c4459e47b5898e1d443e982bb289a02cc59e88590f6a20a495f48d196a60aec53b48c19182514a465c4cf07f9230630f8629000a1ca44689455246a239446a88c10586258c19b89089183232c19b88c091ab187c31488d491cb27cc16188e891ab23544b188e512124f8c4ce48d58586232c46a8989118151560fa81f3054206cca2b945923d20ca4a2a5459a8b2238c15f8986a8b30b0416188cea8af27c416188e6a8ab51544cd88e312c24f8c48354558586234c46488bf1313119499d48d18c3e1cdc5849387246a23444c482bf11c9234616082c311a14e1e0fa81f303ee4e1a14fc29f1565514e30f942c8f771eec581502da05a4d02527ca4f057a0b0c51b542d9b9650b2a28c4350809513e0f98250a89b077c23385369d7f08dc75f523b8aba158c31547b18a0213a20b9c1730f6248eaa25c11b0d2e2edaa1bc513286d51160a4877aa86f)) (q (ReplayFast.packedGroup 6 0x224c44186b90e3e19128b8c1df08d614da894c34923c508f68db9128846345c49dd823d04623f8aa31c5e3084542b62d587428d9f154c2b186ce967b42b45af46cf8d9e2cf2a30d3e5005249d402d82a6a0fb088411a907c855307cc154545f83ba3f12a2ec2eb1f91516e0ee917499af162466b860ca8af0ee41da85650aae183421c54558cd2122a1cfcc7d073d514e2878d56a89715442ad860ca87711a49f35171a1c245c48064e9983a2029474c539b8bc218323f9c19b03321fca77fc7fb0fee1f843f48eff06154b1e39887250c9d3fd62e185c90d99172e09789c123624f8c7fa42958e621c9432941a3855a09743ab86130b960a540ce81a32735172e3e591fb0fd61fdc1b48199258d17166f3933d105a1f3a10ac5c50b961b32004c215001150ce14d9392a84f3d0c13b909ea83b15dc7054dfd81ea37f245bc2b1116d414670290509cbf17a472f4b038e9e2c0a9cec3372739484e3529212a61f185c9874e418bd239026cbc0331b2d142e368850a9e1f1a9478753e38b5e50ea6eec1291bb9376e36c8dda9c63146c71853bba0e6088c80e52f5a77640628b8c22720d142de3a88532a1433f0435986b72245305660a8c22a0a345c498d90a104ee3d127b4d2f5216e3da413b9050912322448d850599c7e41629e7c3d91381301e2628c06a79b406488b822720e12c465ee8b1109e62f6a9e4d23d08754ed680c911b05ee3eaa9d7d2a707394e4e02d92bea6e7428c13b8f46a0b34054885822720d93dc682c8f70a16f4bd485b4ed58b52085a760cec11da922264448fde8c7b1d5431e8534a68b2aac5af84c716b54d0664884ce9cbf16a472f53379d9643841199068a5eb4cdc13c92f4a66f3c4413d8ffea63745c413c90a0a3d73bbc85dced7047e407a82cd1eb200609ec7894f71a1763dc413b90589f8b4b1c444c8891f894c5e04494269d8f04bc267477780aa1dda760cec71d8250ca75cc57d20bd08ee11d8eb8a57f16a410c51f3a3e615fc2c090eea51b426c13c91189dab4a3476a92bf1d3d4a3698b928d1fc54c5e11f822520e54bfe76a823d1d3d4bc609b8faca57f08fc1138eb8903b207420852899dae3a7c13c8ec2a4fb3b448388225203149be886827921312b0e19a8ac2a3d709e497851bf853628ba8b3cf87026a40da8abc45323d541ae4df89b10982269a602c05300a241aa33ac67518093a4601d8e90a0bb417413f8f6904fa417285fd01505063cf285ed11b20320bcc86e50b3a21a426413c9014a127407484f8279224142368498279201d421e80882792129413e19b8ba08fa72f843e98ad09c8b1d4c72283a4a05f1cfc39e8bbd81ee1232563c1e103b2240a331c663177a0d245634edf8e7e1cf476f4fe19e7e406413b909a9fbf1d5c1d24fdd9e861ac47a34fc58eae190a7e0d0dd222e1ac488d40a38eaa028a7ddc1e10eb214dc8f292c2982b30542618aea9f371d5c31f8889258d325612184ce918f32544638ae69eeb09dc82a4f5581e619da5dec6631779090e2d382428fb71f6c17e4f498ea213047ba864c90eb173c12b47f390ea35923f3c38d0d2e0cc416788ab0fce1fcc791cd651dff06841b34ee18a1a110a722cc7d0d7d362663e93329a373d3c0678ee0810f0d0c2628695023a021a680d1c51921080e02a82029533131454c48e58686239243acd1b0fbd1f8e1ec84bc8a0b141497047978f2e21d23e6c7cd0fc533f612c831504a930fe31d863722ad30ee33f874703ba0cf444d8c7d27693036a21908c94231cfc39e8a1124fa0872072c7510d2a13040724c0b831607a2602c0fd09212fa6281870c941b283453683431401283619d833d14192f3e9a2919c97971a5c19a8af2977f2efca0e8349066e29325dfd39314d92ece3a58bb2976f1d4c3a78a6a973f07948ce4b9da3d206c41924b979a3233f25c3c7310e6e413a0a6c73f0e7a1cdc19381cb029a4dca5c2c35304a5053639f873d01ea05325bac32304920c9a5b7c1db21652d8e2b085670c550e863a983a0967b1a2c3864b338b4e0f92597d02f1f152cb633582de96071d443a98be895ef0bb47e04af38ea64f22571c753279d28460318a1095bf459412a4a8f8aa22a3a55cca1104a92a7e1068e10953747dc8434a99823a3402549c0f122b92a3e2a9862a94ef15eca1e4a118e7e1cc439e87291421296e046808b0395294e02480ac948f1cfc39e829b053a3c8a516cb63058628b24a3c947055e28aa522c73f0e7a1ed484291be9483391475a4a2f8bd209aa50ac09703952846922821c91d3173c12c48d5a65a0e1a463c4c115c522960dd84e8912304bc8e4832690cf06ec1bb47d3898e2f720b9c1cf020a05ca07dc1f503ee260c5bf896a814303ec05082af1409028605080fb15750bfe60682af057e2ae207dc0fb01421bb417f87d3055e2a123e9c0a101f61bb417f8b908ddb1bb415782ad14cd1bb651f82bf16f503ee05080fb14424c5c82042898512291c15f8b8085130abc1568a6c81f70a2405080fb14b24c5c59b4289a5aa0a2217fc2ff055e0a243e9886725160d3419481e70a822cbc97c84bf114217cc2778a870e8e19fc37688a511264ccc9da869714a5219e07d82ff055e2a6c33f8747014223540b3837914821ed4530868904ba36223e9c2ff055e0aac144928b0652028400288af1b922794463926d265a) (q (ReplayFast.packedGroup 6 0x13c6ff85831c06344413f8d92809f000c63a851f0a3a14640278df70d5e1324424883500f9013e28f851b0a3a14640278df50cb611f441e883300fb11b431d8d92809f37e413785550a3e147402794131bde129c03e848a809f013c701842f192e146c28c881710aa13ec0b6809119b109be6888df30323364c28f851b0a3218ec236883110722044439840d0a8a3152048c55527ee37bc2ca8d1128261dac4368c551b25013e28f85190c6611b441b885509f1000e63a804f0122000a03ec41517dd000e2b8851f0a3614641df8805100e1dac4088833282611b40c8863b080e103c001807d011209bc6ca85711c6e11bc6d18da70aaa154c9fb84a709164b3413682f7198d09be28f85190ae20efc403883308da18ec68241918322345c7b0863b1b2906462b8846f04de1dd40c8880907a6349a404c03f1ec238dc31d8da28eeb34ac7b0863b1b4d09be68e8f610c7636620c8c4a70aaa15442459241003210541f24091809e31d42aa8571032209bc01c846f1c6e0f14402876b1022504c0488d271a2e347469584df094e122a137cc750ae209bc1e9ce070eea202c1df426f832231fc21b8c75009e13bc2aa85710a3e147428c83d3282611bc13783c7100e20cc23686331c9a395c70e84a709161404608446f8a3a146435783bf108e1322137c5550ae2147c28c83bf100e20cc13743d38ae2147c28d8519102a1dac41a8821100a11b41e286330006103c711426f88da18cc7268cf11cae4fdc70e4191809e16cc2c781911ec218ec21b8c8c832315c401f83c5290620140698811012210ac6cc40918a3e146ca45404f98ea155402783d30b06319c4028809102202446388c4f0baa00fc65b8c5d18c6137c92a82f7189102464038833100a204428f851918d6175423780d1012231fc2168d1c8123201440885d50ae200cc71b855504f20bdc0488ca304de31e2048c091085a337a048c1910122023c6ba426f84de32720c8c19114c5319e2b8889518e2313c01f92109013202c42a880918e213e46334809901621542b88c6b09f2202406a8daa98d734d4a4180d51b690f4e2b88c6b101203546d7404f98ea32c42f9858f196215542b8851f0a3a3334027805d077e2014405876b102220ec42a83d30baa381c27c8e0f1c1238541378cbc999b32f402185cd00f532f6658851f0a32333465e83c7100e20cc23686371a0933366588f610c6e0bdc6664cb18ae234d401f8e3719562014408876b19d6160c7268d3b19620bdc6784cb18ab2155c28f851b008603cc014807d081e38cc048809b196209dc6c14d3b8a3e1474027805d07a63872675cd35195620143b5851f0a3a0bdc6758d3b009e01741e98e189a7715c401f8e371c92010c655880b10aa2014408851b0a3234ec72e84fb02ce461a69dc5590aae155428f851b008603cc92a802909be01f42078e2e9a6b34ec69a4e37878a4a5c7034e239cc232c42168e329c0f146c28e865b08f934ee2c18d3a9013147c28c846f10120efa27cc51b0a3213e26ddc0910051350631b8d92996f146c28e865b196e484227cc6e509f132de94b847c98eb5204703851f0a3631d441888111b7632dc6a0948b1c6d35062138e73050635026ddc4351ce617542148e368bab147c28d85d5081931d663a8dbb1cdd31d67118c750a3e1464a428815106a51fc23754859c4631d4a408e070a3e1474a424e23a902381ca46948f10621daca408e0728260fac71154138a3e1474a09548fa902381c6dd948d87ee39baa45c083081d52260b684faa90b0fa4a424dbb8a3e1464236863b1b75521e3b08538a90b388c02983d2a907147c28c8cab101211baa40cdbb1a82147c28c8cab1ec2201c41982c308dd3d8628f85191ec151fe06a8dbaa857175420953cd89ee378a907c1e1241d457e3da942b0f7d45660eb807122b1402639484609e63402413e82711e6140968af821c9f6f409417b82ed1f6d29e63b1861f14f21952361c6c327994e1635084baa4bf0dcc9c250259f020bbc8124bc18c3e46945e082a294f329e490550478cde0b727b1c5550d4d29e630f87630ca618042e7861f0ec62284329917d07f21c2c7b18a7927ca14841c985c3284251ec2b7866f208e19fc92f8440a08f2a1c576904716c151ee4e5867f13854c0698091a4a08f01c422046718ce219b43a14f6b8d3a1d0c33884bc9ec7187c2908763072651e49ac8f5d8ec64a1253cc61f0ec629e432a4f19a31e51025e0c0b704d929e6a3d928b0652187c29487630c5a16cc96a88a12416194c2778437097e17cc218842b08be0fb45e08f631eba412c78c844701a629e27b1cf6b04fa414a7aec27d1ec63d747b0ccab101211b25e0d04704fa3d8253cca7b178229e2a3ec5a5043551ee3b191d10c3e079c29487630c5a15044508655086e488c1fc83f31e8e443c76c90ef23e6034444a8473101320d440454798cce19943a1547783a202940ba54758da60ddaa39c1dd057e45d294ec0b5253907fe30b81ff0cbd51c63fd87ff1086218489c944d2882463c43752a7868a4a9aa37c5cf265551b630884690c8551960ee9464a8d71a5426286c0a8d30f6490ad21528cf07042305465a58a036a7efc2c91fbd4eee3b08654a54f01c416293b7254e478a89cc11d098a44e28b8c75522e1037615d80dca36f0f649d446b98e9e11ac8b8885d10be) (ReplayFast.packedGroup 6 0x350a3ebc37b15991ec655586e781424c1a31fc63f15d51aae3d992a515b118fe1bf8aed0c7e2b1408f8379159918fe3d8837f15da19fc344874703c647a494583790ec62b9c5668ae90a320e3436485f90dce229c44588830fae2aac5848abb0c260ac4435863f0d5643923ebc341057a43923d8c37f15da19fc344834d155607e481082bb14091e5e133809314291dde26384ef0ec637642798aed15ca1824368929106f61b3c1368653014242ca111c223044a3b2a11dc23b20d11c863aa917108d635aa38ec75522e211ac70b471583a24c5237dc675192105060a081d926b51af621d946308851aee7db912d05d63f2a333c5771d71199660b84c515d9196e2ad85530ba1189e22383648bab15842ac85d0855307d415444c9a36245ea240c1d903ba282223ec4c70ff6224c421879d069207841e9875122720474a35864d254e4edc2ba805328e111de6be8438861307bc3bb42fd9a620bf418494091cc50bf617e8d7b04e236b21b2c81d19550bf673283650bca36b413e8ca905fa2bc21b2ce63061309fc6d642fd86d611da17dc74d067a226c3fd8efd0ff106ae071865b0901047e19882cf0d921d1c33f847d0fae227c17d86e7023e1fb413c8364823f19fc3648747059e0cc423e889f0dce17cc37484ef0d2e223c35d85730b661f5c17e9333097e0bec01d8eff0992226c18087e106124e746b282270b2e06ac08f87e70c1e18bc31385d50cca2f7427c8af88ccb07f42d98bfb170917562ea8bfb154d189e27b810b0f2e16ea2eacb67168e13e63b1864e89930cc416787f288fb1f743f48f2287c71f6c3f643d3a2e247947ef41638732189c3a1404fa4da1952001c00302c6013c28f851d099a2fba001c163000611f4264850107c6163429d81af281a0f4a264c04f107111f6027851f0a362fc40b1800308fa155c2ac85890b0a13e40d781b10baa14e41e987270e4a13ac26484850976110c20283e103491756280816289f3058c280853a8993013c27c447d809e147c28e847d17de000c33286690cce058c25c81b90f6111f60b1880907c71d74281853887a713a4392853882c7146428f804f17e505860b18160834b01046dd419f95221ba2027c04f034a000c59486fb0d11024626484ce809f06940488765009e17540cf84cd15dd067e0d280910eca013c2ea8c6315dd02460d285d5009e146c28c851d185a0ca4394872707b20f8c57a867507a5013e2ea8091034a000c33c87210a36067c0d587150a3a14640278c2d07b2318c25f8af50d7a429c5468c55113203543428801074a1d7c5f3404f8baa14740d287610a3611f4617876517ca1c7400188370b1216140274837834a1d7404888098d0a000a38ec0030cf21c840cf87150c6618dc62745d58baa146c28e8c308bab30e423ec1a5099a318a048c47d0122069400186690e521c9c264c3d907c511f60018669034a1ca4392841f882a116c5c387be87c7202423041a5800617540d2866907c60f6440b43e398d6146c28c8415183106962ea8c6b0a3220dc20f83e31362069462884150991069628c8c6b000631d441b85890b0a485c6108415000616242c684ef0cf21c740d2819f0a321424283843d163e309404f8c5c87c7175400183e30b1a16149a943e38baa20dc20f8c6b0a2e14644d883e2883f0eec1dc83b708f90f8e62883e3177211bc2b7841f0f7e071c6248742906f31ac41b4c758a3614646358c190baa31c620a83d90ee917562ea8c6b98d613348ce81b103664b2a635cc3301212bbe28d851d17ca0d24577404f809e39a2633c6670cd2356262eca91245930e628d85191871315633c858d0b0a0fec1ff84bf00d62bd41a190a6989f0e9463e86ba98931cbc2588b86907b15642b58684906b0f64424440d877220d203ec3b90b1201f2001c40d107a31249f48c5d189220f420680030a3e1c9c39291f718aa319c29d81af036213ac27492610906263c6274c67907a14046244c638e521c9ca3443e38aba15841f18bb898bb147c28e8bef18ab3124619883c9893312428e851918aa318c624840d0a3a146462e4c63989220f420680030a3a14641dd8c631892147428c8c5498c7304424189b1177131764248c1098ab0f64608416182c200a2627c41b0add312628f851917e52ee6628845b08c2107c0e093850add2e1e0dd845509d9212625b84b503821cdc230483d8a3a146c607840d106e147c28d883d07b22fc2423c75d0a1a14e241ec51f0a3620f40d881b309761cdc2308bf0907b467439387290976519c41cc51f0a362fc241bc5190a36306241ac4170add205e22d845d0e6e20260e084bc8eeb116c22e873126dd1b660b2930a89f7141c272440d89f6103400186d90a3e146c28c8bf3136230644d983d909922e1c2418c508db313ec2eac51d0a32304227dc4cd0122133461984f98a3e14745f744c988b61efc25383e3037611bc276447d970e116a237c6d50db215ba206c40d082a1474237851f17dd11be20684150a3e14642668bf2881b024428d8519099a30621e9c337236a2ee2137c013004a043a0c8c5a10d3a15ba048c51b0a3a303a03ec5e30add013e31d8db480070f24027800300fa02442158df2812334442c181911bfd01f602780030a3e1464701807d012220c46a0846c812320442ea842d1be501f60018e03192e0a0c688404f8006)))) (q (q (ReplayFast.packedGroup 6 0x3472695cd2b058626ea695c3b90776440c88f911309a626b268ecd1d24f5349e1bf81e30aae1594306861f2656377c1bc8d1d84962f0268bc337267534467a38f3305da3c1a682c317238533e630880a299e30aec05281f91e0d33ae01183b5002a0ee4056843a89f70ee41dd86d109f5337e31483b7077202fc2314cd98c3a116a666c15d26ed331e9969456997b131c4e14cb7876e0eec08d811d193b256464889a8991b19fc7984b47968e28c263fc68b25ad2f9631a905e89c71d0c2718b84970f162463c4b858ce212425b9c1d509e6362a5a9c09908452ace5c38db717c91aee7db86ba8bbf162430645938bbe17843a1422d898e046c19b93b6814f08b46e58b73014e0fac1f783f11566028432a932b0ec22884646828b18fe2d4c5a384c70b252d4e15f8aa68b27164c64e8579170a034c7ac8e531e3d2ace5598b6914661dcc457920b26ea2d9c5a984c708ce327413e8f64970b164c7b2914d0aee00e46dc8b84968f0afc5a34c8d946a02849958c8c9963296c8d0422d80ba08b2654c3df11231a944484c7d98fa46c25b9c3f127c650b430f86550ec218b402e807b00820fbc5b94ca39fb63e1c1768fbc993b4ca48264c79a46a15bc2f2919496e74f8c5b98f5d28592dce05093e318f21dcc32a875b06b21a2464b8c7f0b2632743588b7304fa3dca64ecf5101a644fa64bca6d191b0aec15f8b4a98ff31fc5334c79a75a3d743e98c7918ff0ae45154c7da3921dda63cc2bf0fa529b653682b9146931d69a282bb22d131ae3ad838898bb117c2644c55a4be0ea43a14c4f96a6119c5b34c498e12110a61cd03504fe450a5b9d0570d62416a5b5d14704fe40da2dccd5b01910cae2dc832f06562b52564c32f16e51e1e35283548b732b2419d8ba48b272dac8aa40a7843e029c1f885478ca250b2296c529275911263708688882706548cf40a7843e0174053822d808201ea053c0a7045a0fc46278f1504e64014209800f00861122239c00526d1104e02e8412889318541b594091931104e10f807a814f0fc41f58c49189e0fbc3618ff30aee0efc40388330ede202c43d880f0f0e20144088e3f0c7633e400185f3057611c423985290a5a14ac7f8870b086e10ac7818c390072020c22480a702ce104c7fb8c87070e1b6428a44138d5e16e42a285470b26104c7808682989f0fc41f58c491c7e0fbc3618239044232ac4038833057a0aec13e84731e4214ac21b908a961b17945864c4998923fa4116903e989308e4110907e987330e411c8221210130e6824822d1fd530c601e83c4851b41ec14690aa985f0edc1ef81290972121c2b74c2d80722f9e2bb85971a492f965c38fe7045a40e25dcc75b0ca92e1e11c907c80fb19a403e4b85a2aa391c8414b6b81a63dba568c30d15a12ca639387370ca92c3630a826901260a9a57acf5104fa40da577d1c523692b96262811d278a44e21a5c4c1069604747fe9138959b18745994ac583aa13cc29a4a9d8bca2bc2548c1df16d5287e304875b24f528563528b0c91f743441758fb28d771aec82144df89be19d2458c6db06ed229e16783ab27a24aaa264c4c924b1227e10d919100be465244cc58d0d1921ae33484df0921213e10382a69073046ca14939c906f02b47b4480984ce02e48af47d78dc20e0a3e3c7ff105a11a430880b3264202cc23487ff0ffa1e4444180d928da027c2f9843e8f87149499f47b38eb618248e847b1859211a47e24777825e1a948da8327040e0d62259c4b307c91c3e8cb81128d9f1d340a584f519811ae6059943a8d571a7c192c3590649137629a884f09b918fe0fc8e9e861b2bac502863f153a1ddc57487b115ce4b043bb8ae90d9e0c3455585b7140a18fc54e87b115ce4c34576875f0586029427784f315ca1aac36885f30e1a19e41bd86b9159a12fc463834103f21c3c56289c1079a0f6456c80b311611b3e502877715d218fc54e87b115ce4c34576841f15761c543eb430d861a17cc502877715d218fc54e87b115ce4c34576875f05862c2456292c109de13cc3678ae50da24a441bd8acd04da4df4167908f04f2402a186ca050eee2ba431f8a9d0f622b9c3a782c3083e02940e887b31c362b6455d80bf0c522c24153929f158a07f412d869706620a1c3e187c70fc21e4418681a701b11ec60f3877715d21d3c502863f153a228497184ef0a022bb457285f91d311dde3b1841f140a18fc54e80a503a220dc56c80b30eee036415d87b08eef107c31f8a9d140a07443c5878f23ea217c404877715cd2026502863f153a22842778501101120de20f8a050c7e2a7405281d1106e228453c8c3309de2aec572929b103920de3b1841f140a18fc54e80a503a22b9c3a8877710be1e3c40e8abb254a46a457285f30c1237ac74c8aec903b0abc05880d88eef1d4429b87770a692026572814b28ed107e502863f153a02940e8839311f623f440e8aed0e8e20245748763106e2b9c27b846715b2149c30e91a9147a19542f986010b86287c74c856f159a2b9436b8671083d20de45088370a022b9241bc8a109de18fc54e8747140a02940e8814b0d8e19fc0cf4809940a18fc54e85f908d611a45738ad91866202474c8ae4903b281441b8ae908d6207241bc75f106e4af456c4837940a119c40ed2d515cd202627788a08fe70bbc81047eda89649da3edccbf054a) (ReplayFast.packedGroup 6 0xed44e188fd069200541d089ad09e644da1dac3b50039005600a801d11fa257c19a897513860e841be8925076e1d4c94a43b7802a007419a8975076b0dec4bf434780661c6a00ac015003b0cd44e183b90776216c4b889cb0db21d1c4d6851b0d8e107c00e89910aae0ed44d9401d93960eec1dc833512e21b644d6851b076a107c4e583bb07720cd44b886d9135a1b1c28d89c30e8e216c1db83a1136613c41a3885910ca20043dc861712921ec400e441f87160e4448943b7866a270c1dc83bb0006216c4b889cb0db21d1c4d686c7076e26cc231841f1321118e66f85570722252220fc46711b10ede4e58003076b159448f83bb07720cd44b886d9135a052c27a86c713861d1c42d83a1076a0edc47e8cb7039e107c4c88463129200741a48af3268e2e6a231c39108c5107e0e78cb7076e0ee466f845d129202bc1c88940868f1d44297433589f60cd42b2863f123d0cd631f891f13660cd4666894b138626b42788347023e256219ac4ef1386252c3a386c9071a0e84284834710b626cc4ac8519066a155c00e897f1322252430b886910c214cc29781db083d0d1e4e1894b0e8e1b241c683a1076e0eec648853d10b626cc4d689a902a6155c4c884a30fe21ffc434861712920074428834706d20ca4498825b26d5128e43088450fea14cc29792db0336111c25145578742337c2ab894911b226ec8b88613250d252e27d89ca92830e841db83b9077646bc4d98c33102e116c29e860f24e118fe27d816706b60e1a27dc4fb0c7d24f61a481d91fbd237e25786a690b7270c1db83bb128118fe31f8015876a0ee42868015087518fe4e1893d0c7e27643a88557132a237c1d0944d10b221948fd880128e600744a5825d055e379a31fc93d136618244e183a1076a0ee431f891f120a13cc42d91f5087a027c9af463f8c120ed41dc863e927b24f44dd4335866a44da49ec9ad1366347449e88d892831a5434b8c9c927b1b2c28d838d13860e848b8885912821a5449e4941874245c442c851b13860edc1dd89a91922256434b893d8f7218443098955132124de15f934a804711ac1618642802b008c00a8511015924260ed9160920b1d4463447819e521e0247cd091201a09e4871471d83be1c723d8c33d10a11e06848900d04ee3cd229ec51d0a362732231c61719690e864a784bf076e0eec23184b703620e848fb87270a7a25a4482463d8c221ec2231c46313510e861d0850f13490e861d08023002a02b21d0c3a108c7259c4e143a193520e844a089a487430edc25f91f70e6e0ee41dd84b70382118c0dc872f09da24dc1c7869109de274449e863d11f234741d089eb13ba26844fb89f30f021464363846510d2218456243a1839e0edc1dc8463071e131c19b89d91332279c4f7851b0296184436393190f7202d43fb83a1129923e61db83b507fa27541fd463d876a0edc1dc890511f207541fe83fb087a16cc2f9863d121227562e792528c7b1194308863c93a314344d2c8fd12d332f44d94967898a23f24aaccdf1291253e65e88fc928312fc8fb872725a2247a49ec4bf23ee1c9c1db83bb247212da1d0c3a1003924de1db83bb19222562499d03d216209dc7ab492f846e088475d46e98d8e1d34374492b857e029466049279dc64a3480c491b92363cb413e909a923709c413b8f3e922700744a4490d85da446a476cfef04423afa3c0c6130c22268466f894e8e371e0403a42038b3a080a31fc513087115b6140809f0ad317cc98d4231956608c22b2c50f198d155e1db83b919b100764bf8ceb125600742ab891f0a26143c46c89bb09de272c38d89b28abf02b482845578602236466f8a790aae246c492846711da345c49345578ec6187c2b281e306f2377c5e0856d04961952013c74f004d0076495897f003a33aa013c0b308d2184416385b7253100761cc8569003a155c01185650abe009c31f88ed121a06541bc826d20a2183430f8bc12542142499581c90dbe092c8d98911862e086a486c1e30aae15946ef860d004615940ca83791a0918fe013837f11d9009e013837f123d009e46c8cdf0ad2155c31f8687121a19fc0138b09122625540118565076e0ee40ca837904da3cc491f4027a4a6009c0388930804f19fc2b480271d6e07e4488819306f224ba486c34303ae337c1db83b9077626944b480b319222c244ea925312820474262807103f20aec0a18ae51d521e7c22392b48c7f18fc58489668c7f2364929890d127a0aec31f492b92fe33ac4e8892a925f0b84220492b82ce008c00a80ad11b2337c6938a791a6224ac67889369257059c0118015015a13bc4958cf1125d24ae05281d108ce24ac15d8f3c92570ee41dd89411bb2216c8fa92b114e624ac36c89329a63349c695c7632611349e0b38023002a02b42ab85650c1a0ed41dc843c93a325fc67581670046005405689d08f5b1eb453949d180461594693495f876e0eec08d811d12be32444e84d2786f61c2c682c26d20a133ae46c897f1a0a33aa68ecd1d13d61d544f94d1d8e9e1d444f34d059a3a33340f18569003a008c2b2855f06fe349c30f876306f247a413686df17824a048ca821b037607246824d278aae0dfc6938ccd0ad21a346954d2786fe51ea68ec37f1a4e51ec2b4855706fe078c3428ccd1a3a377c6954d1d8ad2155c1bf8685199a1594695876306f2)) (q (ReplayFast.packedGroup 6 0x351a4fbc4f51d3127ce1608fc493e302944f7c2bf1c2527ae4cf819693cf055c0cb43e3813617bc13543ab87c60eaa4f1c0bd005113760a581d509b927762348b4893b712d44e0869d05bd206603480288db34f6421686d88b83012c9f945bf9032080a2a1c5c10a8616fa4ecc02f195d169e2d390ac93ab464c690489b867a362444d4015802a31e24e8c015170d273600a9378834b00540d2446f802a11ba0c8c0150321058600a8160809f005402749cb802a51820abc01502ad085600a82149387005498849bb802a3fd24d9c01518a126b600a8d52935700546a549a9802a47824d2c0152469268600a8e28933f00549b04999802a49b24cac0152345227600a889c8f5f00548fe46cd802a1b322b7c01523050c2e00a918480530054014416f802a15ba0a4c149020a073c34b811b059e0c2c3f287df0f5e1f643f5816f05f209dc1b14993a88e29624c8c99104e23caa4c8cfff04e63c424bfd16d04fa09fc7bb4969804a004c4b4897f1313044c7be497f92ea07dc4bf8227219a0bb4891497f92ea07cc0fb906712f30bb483b4969820225d40fb89691932089c3f9c7f3201525d62b585590d1525c617590cc92d307dc0f989671fee0bac83c496783ee07cc17b8fe492cb0eb470580392559254e4ae88c908ce254a4afc357174e1e02433c867087924c627486bc84471cc432a42218442088a1e9c1e107a507fe15981fe925f1d4c498491f948e24ba47ec56b123d155e2b588fc82bf057c2ab44b38b5612ca427c61f109d199e2c0866689030784240495983ba3f7a4aacdc9015d253e047925e929b000c6cf494b802a0a2c057927492930d0c5854945866226224a0c329214124c61a48a98925f17a4522492586922b8a48fc69f153d1f5619887d4922714749ea490986922e6a47ec69f1c2123de2d48a1091b31824770487786664832114d29f0451219e2218509084508be11d8fe3201a08bc74f486585d6432a414c1f50fe3182482845fd8af617f23f7c15326911f9e263871c851f1464057839103ee07cc3ac92c30ffe1fdc0d6828f0f711f26309875524321f24011471b930a233c233897a855b02bc15682af119d13de3f384f70e351f9e49084f112451c6e27a89d68d371b1436386c901f5197e3fb91fb0ffe0e4405881dd0cbe0c1c0d6464d90424c5a2afcac7130a076c47a428f8d220a3a226c5d51d810d7e28088a086bb16dc322430583ee07cc50a906a86071ca40d991e885931d54308923726950b1e01081f50026157a154c2c7119102be4a28305015e1fbc38d846710ca238a057c305128a02bc0f981f527ca476415087370c1e1ca447181b3270e232415491e906520b1e45f933b11cd0aa60fa88cf03c20b0484c901504f23f12057c945060a02bc15493e50e6e4e1c0fa81f3054206cc39491d9060625844a8875523d20ca4478896525f621644148bff05920d74163856b03ee00942ac81f30026510c7f6868b022632ea1aed2fb10ba224c263864d023a0bbc48442c983ee0b22181c945060a02bc0fb93e50e6207d40f982a103760ddc8ec835d130e0c0c4b5435d83ee4f9439881f503e60a840dd837703661ca48ec91e9065207dc1ae89f1060625e21aec1f72676241c4798303859e0b2616190c685534f9439b938703ea07cc15081b30e520aa44bd895323d20ca447b933b133d02be18281df0a32251415481f303ea1d641af844d05921fc4961835d27ca0a8439b860f015e4e1c1818952889b1c6c43280b303be07cc0fa93e505421cdc3078731037607049c38961089a0ccc483444d8eb20e2c428920f22661ffc27784bf105a113c22683cd080e12ec27589d313b61a6c0928e3086bf2514182835f03ee07cc0fa93e523b20a84398886712ed1c6e15481f303ea47644cd435f8eb2077c15482c925764b0c1ae896d02ca264c27984f112320df44d1435d89de0b243e343058e362514154899710ca278c308851f03ee07cc0fa93e5054223843f787370e6202bc0dd938706ee25744b9838f120627a40eb874f0fce0b3c852836110710c0e1c781f703e607d4164875703ba431c84c906d06ba0d7c181830524e121960f981f523b10b1e4a281f303ea4764163485ba8ea0e023fac74d28e50b1e4a282a910b60b1c3f788e308ce266a163c1f7128a4f9439881f503e60a840dd83770e6e4e1c10f801324fe47b43fa82c7119a2324167892f20511fd60fb88e312ee25843fa890690b7251410f871b03e607d400989e311c20b1c3f7927f23d920de05994648feb0b3c0388edc8fdf1c6c4a282a90fea1fbc47047f58e362514154846b08d2265a3f8cde325761fbe23288d28f8b07dc0fa8dbe8f6326c448e84f3135518f60ee863c855302fc31482a88e3725149f2872925a225140f981f523b20a840d9802100264b8c05686e98ab2159c30686e88e3317cc82846e983ea414231fcfb1203e0bac86745bb89ea1ba21dcc5d5046105960b283b88acb131c38c455785a60dda29ec1530d960da414387c50fdd14be2d2824d249113ee2dd83bf0947151443b44638b0215dc80e441fa21e3ea417b9014877707540e981d114d10ee60fb81f50dba0dda1dbc13502723b421dac46b1c350e863048836866b029412e8f248477088c11d401d8e9614ca00ac015123e0cd41be801c866b0cd44b84015866a25c41dd83b90db2) (q (ReplayFast.packedGroup 6 0x3ea0bac08711ae263c233801b02ca04244db81a3120607dc009817500f601c412ece9f0f523b220ffd06712f23f8a0d1c1a3114225f20d1d32d004a004c086856b03ee006c2ac80210ace158428685010d1a108c0ff81a3131e111c65683e5099a482c4be41ff938e19fc4df41a383ee3f3c89882eb2095059608489b702ca021c46b932d131e119c4d84175926a119c49641658736235c04381f7004207d40098389070202b4a3a81af02ca246423392e3124505960fa81f707360e241c09475035e051c010856702ca108c9718609087e13bc4d88759125505a62e78d2e8213021c46b8469131d021e05780870c26042446b82b7016205d40b4945f27ce4b0c3fb91fb04f648620bac1df0eaa1e4a0b4c08702ea235c0d192b717fe05a4268810911ae077c04387550a3202bc2b5802503ea1c7470b853509ae136426981ff04ba0a0c13d84912001097625f83cd015e0adc309839103ee07cc6e086432672221c348849b1bda046418383270976256a0ffc1df015e02c415b87550a32184c1c8934b05921e9c3c485b3093a47ec3dc8969052e0c1c2df416991ae021c0ba81a3256e04240ef80af0eaa05a43e7921903fe50444118e1710aa13f429a41ff815e0adc05886130f9e0a5c5ff805524324adc0448755110e4e041d88167015e184c3aa88870c8a15cc2d985d70f9e0a5c28c839103ee00840f5801304f609e405687791e1225a4330859b10d1068e05789a312f60dfc1bd89190e2a25b20b4c1df015e02c415b879101b205a44d1897b06fe029448c416983be02c415b879101b2036c3aa88610a6a45c428c8391256e2ffc04181a3093a06b40b484fd10a62044a1594110f91068e05882b70c26068c43e91fb24320a5ca08883f23a5068e15b861327021914a15883f27f505d646b810903be021c3aa80af0bf20ed404f86e10c5a1ba2084c83d015e05d404382b702120a2c3168b630ad600940d1839306fe0dec3af89231232245429087ef04ba24842e286d10a06101c3a18bfb09ca12a492041a3815e05d40588087056e184c0fa826f034607fc4bd426f815e02c415b861303ea26140ffd45f0ada4f9a0d1c0af02ea02c404382b70212184c28889170eae517c9f3945b0be6027c3ff882d256e101c286843e82eb0424043862d015e230c46988e102ea23ac1bf837d28b21a6c466825d0346171436286cb080e141446e41758c5a07fca2c817483ff02bc1bc88b682eb02bc30988cf0bf23f140ec88be829f131434a8343266504260b3826e82073ecc7cf82ed1ef903ee08688fa816b51d40d792e2810f02bc05a814f010e26dc15a802103ea004c084817501f6245c48a82af2576059427b83a1125103ee0ef80af02060abc052881d0f1e217c3fe8dd9258626344b586d301f505d60578973124602940b281d1103a275c3c5814b23ea1ec40ba4109816a053c04382b5015e04244b98923014a05941bd81d1103a275c4f6878b029613dc8fa9476821300840438013015a02bc05a814f03ea077c0848915055e05941bd8921125215a4700410983be02bc08180a5103a1e3c42f8dd912de05941bd89de8207077c05780a50f5a207205ac14f010e0ad405783911186234c45c88e1119a075428f80b50c2e059446e814b09e607fc1bd88eb1bb21d2c70086c717664a3c42c84dd16e617ec2fb87b90cfa259c20581090206166418441ff855a4aec467414f810e26dc1ad83870042004c0568828810f021c154837912de02bc0fa825d2131021e15489b7056a235c05780870d36053c4f6899706fa25cc12e85c51bce101c3e5850b0fd64bcc4eb414f815e07d43ac8df1013e053c3f889a2829f02bc3ac8df125861ffc3c88857005a1fdc8fd882d25763eec30b933d261e379c94e8083029e135c0ff877c829f014c1d892c310021d640ef8519015e02c41c881eb1156126c8e9881b102a002c4109411029e0a3c32f89568d3702bc4bd898d06fa25ac12e85c51bce101c3e5850b0fd64bcc4c14087815e1bac04385190e961e0c4bd869b12a2185c4cd4783815e4b0c95d87ff0fee13c43c8882d23f6215c4c7877d80d602bc0f9933d261e379c94e9411104e1df48f68202810f02bc0f98985132e1d346f8945b0ffe1fdc3c8882d23f6215c987929d00d600b48f681f303ee257450a89cf015e185c45e839103d6080c3de89e90f06021c69f46eb815e0e443eb8985132e1d3428f86171be2516c3ff87f70ff220b48fd888b267a379c40989730f8a059436289d704f61ee437584d90cbd204e9f5869713d11f5e057874b0fae3eec96192bb1be21ffc3fb84f10f2220b48fd8857005a263c0ffd33d261e379c94e81ff2822209c40f8785102634fc26191d28faf077c057897b0fae25ac0b2898327ae380442c885f23f61e3c6f3827b26951f5e1ad87d685530aa4156499b815e0e440fb81f3142a26044c584c10d2a4a1c54842a9936e0ad405781e30ec625548f48329069a0abc15488e092ef0abc05742b5856a09be0fb897704de431c80a82eb1f5125de0108013015a07d44c8483d907a07dc012801302264b5a15ad32d11c6266c954898712ee027c15a4977a65a07942ac856703ea4144971860c856b02bc05882af1c260ad43a6878913ea47ec1be8de704ba25da45bc8b711991b5636a84891ab1291e2c1860c948b231c60a4a1180ca) (ReplayFast.packedGroup 6 0x59c29085250a2e148c29382b715022fcc60c8c1105e207e4269840b09b22d6c1dc8bdd033a0474091812105c6042a1dcc5250a4230442918c1906f22f244538baf069a23f49238de0856f1b84154852309e20e846e88a7f01f70bdc17881df1e9203ea154c4ef037e06dc06f8197013e148429182a919ca0adc65f83b919c2134c60c8449060d0ee69b8842f199209e467943078a46149c5f88a7f183e02cc233837f17b61d644f742b781be0aa467285210a46149c15b8ce109a630645f88a7f08ce338a15bc0df19ee13bc0df81b7032e1ccc3958521085e33cc3868ce30dca0e8461242a981be1494291918928aa0a9207dc5210a46308c60e84f11855037e07d8d9d031e040415480df07720adc18343b98a46149c5f88dd319410aa60c780fb07720aa42269371074226446d0444d81f637440c78d9d09de1db421d83a107e60fa471e84971c190ee6277905126e210fa154c37f01f636740c785230a4e17cc30483b917e22f6c1ad82a918350ee6a028da51a0e323c26982771b364dc46b443059c4a329a07dc3b50a4203ec612852518461a24267867f1cb50ade06f8305056d0ed6292852114890ade27780df056e109c64f419d871602cc3fa81dd199503ee29285211822148c60c852717e636740c7810109de1ccc395851706fa0dfc5e48bdd071a1b2c1da870d0c12308430882c10eae03ec6d284d3092e12643dc87230fee20ac8ba819d08a103ee2928521182203ec57343b58e0e0c1a07dc1d901f50e8629383a109e22fe42338a868743148c2938a7f08ce2fc21adc5230a4e4fe45f84307860e0d6c9b88cc319ba34f21adcc4b05060b22184cdc7031e0bac670430799663204652827909a63222182c4d319490b2668f84d31a510b1e29285231b3a4624a2a87da856f06dc0df819718f6040406f42ad9ca20bdc69442a5854a26bc67b42a98c2207860f089f2854b0a94249428f9b5235e41388d2c851b076443b8bcb023607f42d98a25121109ee59782f715ed09be300860702dd0986007921c84bb119c2348c2083ff01049ae41eb9576131c5c8417587261d8c3384169912205969f189c0825304a40b28ae109822b6a0b2c4c3180104a65fe8c0715b902d64ed8129096d021e35783bf0043202c403887b0ede209200dc08712ea07dc012801b004207d4009807b016a0adc12e8165118a23bc49d80d104f60d0c1549021201a02b433f835906fe24fa0b2c1ff03ee00940098225051d02d64aa808782ca021c05a816902ea0d4a0b4c169016905960b28087016a18740fb81f3142a07ac2e791ff0ca209543a287270eb61d842f9806b16ea157c8358119038211841e682611316409c485426184c2260457288f484c3409c17d890e83d702d404381758ec647fa0b2c0b5065205a20a4c2f71f6903ee08e8d36816b006c0f98013016a03ec0b288c481f7098405a88e311ce1d3c0f9817501f6233c0a4825500d60d4c19481f703e6285446d81eb117d052605a88e302ea098419488e701f6233c64d87fb11261d3c0fb81f30b660d4c50a88db28d622fa07dc329069a232445f80fb11d60dec1bf88cd0292230a07dc97503ee0094009811f0cfe03ec4664175816a05d2130c0b511ce25d405781f303ea0984a278d2f07f222fc1a1826f051a5164263928b11c109860f983b91189059603d844c816b26fc4bb897503ee07cc0b28261016a0a5e50a8352816b25dc4ba81f7004a07d400980b50592097205ac0b512ea25dc0b28261065201ac14b898713a61d4c0f542978e9e25f44d381eb898a507a05ac97512ee0594130832903d602bc0588087072207dc0f981f5120e23d447f86130e9e07741ce851d0d2a1fdc3fe87b911060a5c12a806b28ca0e8461989010d8e1b2c48780b511e50a5e0578613043e25d40ff85b3049e191412e80d100a20a5a130c26f067a0d0c47a41eb82ca25dc4ba835904c20d0c137416582ca25dc05789750ab2159c0f5896111e20d0c13783a707521f9c4ae92d125c6183416341eb815e07ac4838261069a4a2c182871d1205098600d81f3002601ec22688ee83d705944bb897503fe02bc0fb8025003607ac0f981f500260d0c137834d00f6175412e8ec104f624e445d90211ff2407433d868104c216d43db8cd082cb02bc157816506620cbc4854165860225d41378355055a0ea405780b10ab2159c0f981f5060e095403582b706120dfc3069051013e063c0ca92d102ca0d6c06b878d0f3a0e8408d81430a5626c21d0c90708d6240a1adc1df03ae240a184c9750042004c18480ad05510c26052891c860f0c041aa8975049e09744ba81f7004a07d400982c9856e0344154827b2042402c17791cd1ef90ade0fb82b5a18e443c1769014855b0c044ba945915820d4c13742a983ee344214bc97503fe021c22281f7004a0a5c810900b1e0e0bbc8e78f7c852f00c403a877f0f0a1dac4078c3519560a5c17690c507d2430a14bd0fb07d243ba0ffc1f703e607fa147d02120160bbc4c4427b84f6044c47d427b85da0bdc8478f9f021a063c13b8f3284bb07dc12e426f83ee068e872900d05da43020bac0af0562238a0b2c1f71f5a219480d4109882a10fa043c8d712ee25d404388d7131e119c0b28109136e068c38d81f7004a004c0ba85cf13d219446978609069a27b44a9811f0cfe25cc07dd02106f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x169e981809f1322405413b90988b37112416f45998bd6108a2c9d0191f5615b617590c88ad347149668d808acf328c17b82eb2269107620e84e68ac31dbc2a1455f8a7614e40d893de8ab34bec8f291288a930dac8e2454580c6017c0e5453d80860c2229bc61d0f7e117c8424535817e48ca293c4c70ea21b8c8d5822c8a4b0e4c18b83150a471354290c097039514660e9833b0e91145e2c1889d273514162828517027604dc7bf45179d4604e47444505a2ce3aba0bac379243e4e6a004c00902e9140e0048a1083ff00240ff44ff8012169a27ec00913d513de004904689c7002465844dd8012164a26cc00909c5135e0048b8489ab002462a44c380121c3a260c0090f2d058e0048162894b00245de449d80123daa24dc0091925126600493008927002452d4477801219c2228c00928f111360049024889700246b64449801219ba208c009273d102e00493b0881300244d440f7801203da1dcc009133d01660048058876b00248e143b1801247021d0c00911450e36004924486d300246ea4367801246ca1adc00923b90c260048656860f00248cb430580121d0a0e5c0090395091e19482471a8a4bfa17ec55d0cda0c9c5ba92ec85c7151420842c980b6093497342c788d62d4215bd18f18b50ab662d84470d262052154c5550ba1072630086528013492c1da8008838b333c0ce40098392002417e8dcd1a5a071467380f118be500c2a441c5838a396c17b8d2c854b16240a9428f80b6097a03ac03100a2089403a425f84962d0a12ec0f11d4107b600f826c83c30dac1c341c9859a002417e81c924460a920e4c00928420bf20e2c00924460bf2005c25f001506fe2d183e4836f010c086419d892e474a0a9c5e50e0e1832085c1f92689037e15d82ab1491008e2e783548013492c01180df001207f439e81c9054e0ed46d48d2d051e09fc18293971cb103ee2e3816e81bf037c07d810a81bf492c06f80230b1a0ed4673938f155d048e0828b1e824309745f940df81be0442085c02309de1614345856308ee110a07dc10b0e0e008e395873309de042c38680230a4e101c2f986090a42148c0908c1917e2306c07d8a7e8243037c395873309de042c38686090046101c293842f024214842798bf30246097454041238a42048c65041218be614842938b1f16262c8407d8a188217037c0909388804717cc06f872b0a4206dc291852702424e24304810b00462c7c5898b1d1642135c232861103c22c441bd8b0f02a60af48f48b01069a2b444a48b2282a70e342938b130c22148458f84650eaa149458d851726721a54591402381be04849c486090be6148c0a984f303aa0d6c60d87550a4614946078023110e21849dc85368047148c2938bf10c221d540118a7e82a7037c09093890c1217cc29085230a4e2fcc60c8c2109ae13643088153088e067498f8bdc833b1484540852101be04849c4837b179218246108523183217cc39e81c905860294545853d0c8e2e320a9c5f301be04849c485210c1230842938bf302a62a0412e82c317fe066e8f7864082a7037c09093890a42182461085231832135c26c84d3081207f40e281bf188618e420481fd0a4e14845f986110a4a304428b819d02a621a40cd8845094906fe293852117e6037c09093890c12308430885f30a464bf4588837b037e0e345e441c58e7a072429082b1054e2e320dfc19d0a4e14845f986110be6145c99c874f18450676292852118221a5461141538b66149c2908bf30c22149460881c50a2e1ce4291844b0c72476c5d783271b020ab435a410b81be048408593888243037c2908523024234e458f41218a42148c677410b81be38e40908c9f0a42042c58f8123814a2a02090cd1f05ee0bb46708a931b8d042e304810b09e60d6c713410b8c12037c2938b211626119471340fb8c2211943aa92b723de008a06fc0fb0216037c71c82a905ee347a06fc10b01f60aa427781bf036e037c0cb842f024613bc0df81b701be065c085872b0e6610bc3868d3d1a46350c37283a10241048e17b84d504f239d2085c4ef037e06dc06f819701f6042c21787072716347c3358308821713bc0df81b701be065c6c880fb055202ac04f852702160484183819d0246054c6258d7d178e390c1bf8a6708ce2f420a9c09f060e149c13c827f02a62f1c5f18d7d26f635da0a9c37d06fe2f0c5338bd10d96054c1b48b992695067627781bf036e037c0cb80fb1a3e4d5c6be412181f60aa427781bf036e037c0cb809f02ce1484291852715022fcc60c8c2509fe0df41bf885517922f7443c86cb02a61ae40908d1f1a7a35f421485d30bfa344a085c4ef037e06dc06f819701f61b845e38d7d1a3e38d413c8d77188e0c2207dc0fb058e042c07d84070a46149c1648bf114fe119c691410b81f60aa429085231832134c08582c70559042e07d84071b220b2207dc4ef037e06dc06f8197013e1484291810b01f60c1c60c40fb82160aa427781bf036e037c0cb809f0a42149429384d709b20484091819d06fe2a1c60b83a101f50676292852717b22f4453382f705e2077c2338f4917c1048e17882eb10a21ffc3fb87910fd2477c0918937150e0df452e412397f20df45e241219502309417882eb06fa0dfc5e48bdd06ce0afc0ee93990739042e154803b03da0ec427781bf036e037c0cb80ab0152) (ReplayFast.packedGroup 6 0x5d6351869f02dd00be0178175041211d4a028b0926490826017825900f2094c1049405161205d405085b906fe4c942cc86890fcd16660508d5b051602bc2dc819506fe0de40f1928b07320a649bd923d0f5e2f1c3888a450f7a4522017c21f02ea501458483a9014200bc124839905460a9c05b84d50b32207410f8175280a2c241d480a1005e09241cc82a3054e02dc26a842d0b33028415381c1054603841cc828b0082314c2dc894b26f60de41bf81950ab6158c2f792d109ee2f1c353871101fe125425887bd0b324eb43ee827f17c91f7660691528b334224a219150805f50140ba802f103a05d42cc802fa80a02846ad802f04aa082c58481750fba0dfc0ca86890f7a2fec20188211dc632e461f93ac90430de40c083a707320a6426a8af10396158c8c647dd8142356c01780ad00921012017d40502ea00bc3ee881d86fe1a243de897e8fbb05d40178599885a50122c7c46f02c213aa216c7b702220a02017c2550416501405083a707522c240ba821f18a6356c216818106f20dfc0ca87dd02ee0e6405084f70d12163c1f3853f1972133c24a8441193232b401780d52815163e94f839901420a2c057858f060a0ffc25592588b1f1a242c7846f0b3210e23eec3a707320a6426a8af10396158c46f442da80a02846ad8c5304aa387c0ba842d0f6e05da291caf9058628220bbc177133910b605680490022082c1d383a916120e644a7829909aa204c3ee842d07fe117c29192589027114440e47dd8b1e498c40983868bd717ac18247359fb209fc7c347158eee133a165d3c30fba223c58182c11f7e1cd48bf42c185960b0438a481fa27a09fc819481d8d121a2c1bd855315e1204e14580af073209941b8816f03961f0c098428192c63bc41408f8a9003309c5908ae918424cd460d47339e9e09f481a431d961a0a8a0bac31d051602bc050817504a6082c1039405264a1e042f282990e661fd63fa87f28dcb0fbc400827d1e963d4c7a78f4d007e1b92400d0311e1640e481a903300721b9631d86e48feb1ef41bf87b702223dfc13e8ef48fe73d5c13e903c84e7246c789827320051fc652682c3174905d6050817500f2087c14580af0732092407082a70546273458681c1016e0daca028b0906f213541bd944b1bae15542c486a7092a044407f84b10f6e1ef47e694431f211fbe38583888e2b0b0c534431d82ea01e40508d5b015a0c7412982070e2a50141bf87e98d124c943f3c7bd0fb740f413890b08e2b17949bd9404863b05d403c80a11ab602b40c789cb085e2e5421b8249054e0a8c58681c106f20df41b592cd06a6375c07f8a150aaa122a0bac71502ea0954103820b04b20e6405087cb0dea1c0438587db232a50141bd837f09ee044418e47db8b160a2c05783990bca05bc213845f0f86496420183530faf228426747cb8b16375c3e54723857e0b04391431d838206ec18e83cb01fe252a38ac71508091f2e66b87bd1e611c5612c938302ea0954103820b0e291f2653a8a5514be2a343088baa8f8b1aec220922519591ef63e28a850586309a273c28b015e0e64136830b09cd1c5605083a9051602bc1cc83ff0f7a02fc14c92030b4e13342558a9509ba0c1438a86f50b123cc43e2c8c10586041a3dec3ff07324654291925908be22a404d837b09aa3d8c6eb452387fe0e9c3c584ab0a451ec6208818702fa1caa3d6c371012e1852273c37103950c7614580af07321c04301860b08ee05ba146c2bf05820a3452b4175886a0954105825927060ea421b8c53063a10bc050919503764a7c14580af07320ffc20292590956129c26e830509ce1c5437a921f02ea16241b787b70f5a09c47448f891f0a18eca1847ad8f621eb23dbc67b0586292c18647b19eb60bb47ca47ad9ef63ffc74e80d50cf50c760508d5b074e08241cc85e505322a749bd84d506e200440e5831d08091ea637a870106091e9e05583868f2f0cdc569479387c610f23c6cfc71dca04dc8a3478b87fe12b4202478981fe12a435347838ee20d0c8a0477f854e27340e0809325de09b2046c08d01591df62d689108ee31dc416094148ef304ec09a8fd88ee328041618ad48edb0cac1618bbe8eaf3b1409a8f988eab07f4000844906361d2626e816e8e8700644e5431d895e0c74098471b8b5e1c6a39ec495099d1ce612592688763023c1d88a628e6b18ec06a8a6a8db3023c2f7923d0db2108a399c3990b122744387860c88130fb432585cf08ee13221d8c08f0762061403184088e5704c40e5472390ee295a38dc06724b2101425386890cee0b548b28d708ac3158440347158c1a31b40b7875f0f851c3e37c845080431abc0108d968dd7131c54046e9807e08e4372c5950d891b2e51085cf20811b1e6ae855b011e099c4578255069a087400690448d8b15dc69246b5861e506234dc33b0686358a349c38d04391a360788028833f052c363819e8bf717ec3f9467d80ae512233dc771140919c6366870c85eb0bc417a90208cdf11bc2cc4661a04245ac892465fa0ba195e85f910c8c8f058427446458dea112a321c69f04dd190623784e48c731c9c39b86528c2f0bc417a905286672f5c1998bac8bfb1cd427545fb85ee23ea2fbd08721f117569ca87808ba711d42e2d3bf21c50ece18584b6875f0ebc1d990f2839318640e445bf935a194a2daccb92165)) (q (ReplayFast.packedGroup 6 0xe9c3e5871b1e620f8c3d693950bca007c04988e10f7e072c1828131096612bc1fd42b1800a41049cb84371142314c00288d70f5e264c1a1867f0562335c3ed42b1800a1ebc4c9867f11ae0d0c1c988af08e61b1c03583a9069a22ec08d8697023e2dbc38d8f5b119a0de41588bcc91bf182c30181748e3711449c5469b8d360bfa363c6c70ca21b1c002871b11be288238dc6c711be1c6a470c37304d1237e050932a904f11dc920471b84b20ca400d86c7000a182430083890706088c99688db0e36109c218817911be100c25f882714ce0abc5bd48df8d8e088c1c1838904b2095400286b528320f9c6e18cfd210a102c144868905fe061c26385668e37088c300860904b209541ff85af0d6a50641378dc3062e1c6c1f1853691bb10643df4827857e209a46dcb7d057e30f22b2c1db0ac9088e3928222919f047c464c2b114c20abc5bc42b185860ac451d436384e20d8a45dca39119d1ebe73882c30562292237bca4b15d11b1e37b8005115e1ebc37b88c9000a22bc363837911b61bdc464837f0d8e1f2c45d48c9800a22bc37b87af1191235e55e82c3056227f2469caef2361232637b88c90d8e0014457837b11ae236a466c8cd11a5236e0028255282e381246bc8c90dea180c30586f70ebe001445788db074e079c46b825691b71bdc464875f0dea001445786030c164b8c12a88d7800a028437b801b072650641c6816f0f86230a469cabd020a2c1a464c005115e1bdc3d788c8919f295c1578b70919b0b0c1588a12919322ec36386f70f9610b2462d41904a91b1e00286f70d8e1ebc45748c3899e100a3d7c34d04b11b1e37b8393000a22bc45d825504b20e9c45c8049172a23dc363941918a6006c2198435085222842da81770916116c06a84e3080619ec0e084cf01521eba400c80105622e345828b910d5a2e2a460c01f018122ee002879b115d22e60068b950a891e6e12a941907fd1bde00290408d470e3422644a582be00a2245ca4104fe506a1b4c6f70d4500bea1c81b3005d02be95c848a805f42142ad844c800b00bc25280050f36187c8ec88b906d24cac05743698eb622fc37a8368917319443cd40af805e1e6c00292a10382476414580af1176084c45c48bb917600bc002895e917700143cd92a1036606ec252802f073207fa252c4a51eba1e6e017942c894b1e6c328879b094a22ec45fc61f051602bc1cc85ff0eb6181437a88bd82ea0c1245dc02f0f36001495081c1094a4764109828b015e22e61ac8383115a1cbc1b78322916f2d1c15c82bb14d122b6137888f87060b546e1487980be086a252c02f000a22b405082a3232a06cc02f888f04364caca258e0510f200bc00280a10546465402f821b0aa2157445681b3111e40b4527868705ba19fc2524879805e001405082a3232a02dc8bd88ad06f221e405648ad800a00bc3b991d922f60d5c5d38781005e1dcc626865091570af495148a78cfe25fa14fc29f05760af45054743802e1d0a451c07b008a0fea448d0232079207640e842c90cb0aec15e92828a8f0a7c4328891149d001601780050a8d22761cc83050d4a1f9a292c3a70a4918ee31d80d51465224647287ba911f1d7c456487980920ffa434c86905720aec5374005800a1bd438085e5005e182c43c837b0c2a005c05b80a110fb0a2c0578399060a0a9c0ba85ad043521e600286090f3700bc3b941b5899e159a002c0051eba06d2002cdd7000a512c0da802f0f3621e40f183790c2a2c340078017016e01ec10d85251a8921e615d82bd03f2375c2c48a4f0f7640b443bca0b020a19fc0888f8c8f37375c2c48005149e512c1cc829f0f36078c1bc8615153a2c3400b80b704361494816867f06861fca3cdcdd70b12001452783870f760dac1b98777853e04140e7902d0e8e19fc4728343094a38b44328765060a1a9451644a5a64a0d543f9903d2256314ca2e41b5836a0ae415d8a66836b0e0c1b987ad06d600bc1c487730c3e4eec5a388690be60a2c05783990caa1c9c1ac81b50eee0c8c19081b10382084c1378689099e19dc25291790a124964275842707f506d65d381b5144e2a9c5a58b3b098e1e6c68b80d5045906d615f89fb14da06d45114869969a0afc51b486594620b0c5b3420b84fa415205ad1d7016900be017861f265600bc1058650907f09fc7fd420b805e082c3048382890f20fc13742d981a6035473c82711cf5082e0178651005e187c243938323b2082c95080b7051602bc03c89cb05b209ba42cc5e110af1b5c0b74487805e287c2434743801a1d0a350c7c30d4205ba243c02f1eba121a429c74713ed159e65185672056416a415c56304d9121e017865110a6094c14c8207041620ac017861f00f20e0c13189cb06e60dac1c493bb051602bc1cc826f250a1c9c56086890cee03dc243883f0316291457a4853905600bc1c1836b049246940e0928510a31c9c5ba83528f2f2e8c3cb8bea907f121c267483d81560132415c02f0c3e4cac9c1482991524962413d137104b29fc2788a869047076c500427584ea3e5a410c2d906ee1b6e36d816e8fcf0e6427f92028fbb29c42328a808ef31de474b81391dd91c4677d8e7702723a02381c0f7248108263b891410eda1c8c10487f08d471c0c18245999df639fa1b8c37103020e12165c1950b7108269e187e50f420b0426382cb0459) (q (ReplayFast.packedGroup 6 0x2882062c50125ed02de23980b7103a031205bc0b7014206641cc8473000a356c8d380c50eca4a2c0f3824b0546204c450819525c61edc3de88d0818b02dc050819900360014062824b054e0a8c0e085cd06a6149c1c08511070503162398771228200140cc80c507f212fc2d9825103fa081c391876d0fe209fc45a8c3901aa2eda062c0b708e6482ca0240b788e60664002820904964dd4098824f1d0a028415381c1016e0fa41f9916f20ba2a2406a84b71506170414081370512148a05bc00508e60664104824b26ea04c405082a3054e070405b905d152a0a347278379022102de00284730332082412593750262171c05082a7016e070415180e1049e0e6400d804d139a031482e8a95051a2c241d484d5058209b427b85630f110b06239813106f210b2146c00508e606649ba85cd00360b043b8843d160648f4293828c818b00141048131049e0a042398e8522de04dc062429186d60b742b18af08263066405080050412092c15380b7234e027c151925f01c24dd41278329073211cc10f85b30b8e16e458483a909aa1a4434384bf07da0fcc40982c315e248f427b856306121a9c25484ed07560dfc38684c109de0a440988d150d024b5c06a87c48757006c0cc80050412092c05082a7038216e41d4839916120b0c27b80e1016e469c34382a309aa171c57885630d4e12a407f87a713990b0e0cc83990b72001410480a104960a8c15380b709aa1a1c2e6801b04ca0644267413182620b0c3a787c8826304c41d54687833216e4584800507320824050824b05460a9c05b91a70b9a1a1c5788563075213dc63f8199000a082412585b90d364dd42398a95237a0c3416186ea8d37066405080050412092c15380b7234e16e45848399054617343438af10ac60ea427b80050b9a1a2c2b3468783320e6410480a1000a092c15182a7016e1354239801b04ca0de40c88a890f6e1cd22dcc4732809149e132836b059705d4193428d898e00142d9828d0fe21b8c293889710c24bec06a8a6508ca29aa104c2cb033211d41048b0908e64c92184ca9525ad0b2e10480a103320014184824d07ee16e416582a306f24d3a184c19904122c24239821f000a4c9413f830907da0fcc61c881f10ae0354029803300e61e144079211195640ea260c6ad05861b5a184c473033202846ad91a70a660312144c4651405082623982c122820664002877104121e0c263825107f22daa104c1fd040e0822133c8cf208106660028267049e11cc4478473000a099c12790410082066414489930686235a133c47320820e4c34388db074e0ea4702869b06fe0dec26082670382003c18488cd05011a6e4c980a120820e4c00287af0d36229a46dc68708e6223e4c988d7068611d2343c47313264104447834d18a622ec3438177119a233e1bf8379119e1eba343cc53132641046ae93fd0aa6158c1bc837b0d0e23343d7867f11a1223e23988d7111e314c27c488f91ae264c82081991aba4ff402385530ac60de41bd88cd0f5e1a1c33f83431f911ab650389f90d5a282213fcea304fe3b9242bd13b04fe40c2428c1e31bbd0ac64ff82af05620d0c56442b185622afa258c46f09da12c4182453d8a7a0942322c7ed0e021dcc1c986448fd7270452246458c8a1fb23f2c60d0e0219123e5c44b24ed1e366b98c2f1bb91cb61c9808f0e591de62c182fe8e5b4c7426a46458c8a49da372c859095e0c4c1bb46dd8142223236dcc6b0ca51b063a786c0875730dc5dd83ab17991b5e57c91bb0ea22bf2363c3770dae1b6a34dc58508a21a1a29ec5a5089903160628ae88a67141413f87790f1913e62458289026a05da259c5a3270912be1ca830506b6215a0e1c73b038612ea252c6d706ed11ce2e7800486c7469c003420b84163db217fc4dd0c190ac61988ab6827b17b4470413195f20414595411f8dba2dfa002c131000a028408f88af09f2288208fc0a10262047c09e82758eb6193a09ec11f0d8e01e409880052082235c4c9837f06f623341a1813d069a174c629819904ea3f1a08fc1310ca21b1c03c8131000a410446b8993023e0d0c2e9819905130a24857827120750a2613f8e6a8333467c047837904cd047e363800520820e4c4c987af00f204c41a683a71176047c33f88c906f223340cc905112fe0a045e390850a790666629919f02ed04c600281310332182445741998d8e01dc09886f50e02006c00280a103320a241c9830504a60e3446f821c833304c4194828906fe0dec1a68609027b1b1c035800511ae264c46688bb02362324167939d0fca1f7c3d087d90fd604f417c819906c50a2605081310e02001432a904083ff01045ca81fe826304c405093bb000a4cac14488db05fe131c239869b000a04c49958a210d8e094c03b8079043e1954396822305622bd436383f50dc90ac600d838902ae0e0c9cb842f03160ac46e194191bfa116c2714473800a04c4050932b05124eec46d82ff098e0d4c098932b07060e2436380051442092417f807700f24eec46d86550e4e088c00d86070c020ac42398273111e0fbc2d8816e88e7180419481db0e8a01ac9ca8cdb003e214408c81430f3a217429984ef164e3542158d39701521292098c0050562235c3d7899302620d0c33f87810fe616246eb4131800a1ebc4c9867f05621b1c457807720820e4c23983a9069a) (ReplayFast.packedGroup 6 0x664104847307f2482c1398c75016e47640988b3701be131c157887e839b178c3df40bb804606641c9820901560014324864b0b06006c23981cd0b4e0b642e181db07da0a2453c92a123b207fc05d877d0481076e00285c303320e9c0118393041202ac324864b0b06006c2a0827318ea037c94f92a123b207fc05d877d09ba12ec204816e81bf04c459b84c701bd073623980230332082400280ab0c9647a40d992a102622cdc09ec3431e51037e52182ab1461008e05580050c92066400d8583072604f406f87ad074e1264049861503fe0a642938022827b037c05585e503320e4c00286490c96160c00d8ddf036206cc8d285a502de112409e81b582ea0c8a09ec19901be377c002801b015606cc8d285a50362160c2f2816f08e629e4325864907260a0424e8c7508a211240f1947d022a06d206fc0ab0bca1eb40cc8393000a160c00d9395265e421409e8017003e0dec1b381750322037c1d3872a81bf06641c980ab000a1924325871b04120ac43f985cf01be2cda0ccc0ab000a1924325858300361bb42e785c306b2066495091d90376070405d947d117e1d54191872f18b1066600285cf04f61bb4055864903321d0c9324199815617943d680050b8609ec37682090c92192c2c1801b03b612fc1f9820b033222fc0ba84af247a0e140c9843a833307f400285cf0332325c13d81010dda0e641048ba728fa1ccc918854505720734108c11b281e4f0a105c005097e173c0cc80ab0c961bb4324801b0b06170c64b82090b660c74257869102ea24945d387332462299a0edc0050b9e066400d80ab0dda0a0432583990c92160c2e185e502de11dc3d68c9704f608242d983fd0862012ca4388b7098e076c5cb820b053e07f445982b9042222fc2ab841d10490ae651182b914990a7e2f2801b063a1dfc47684af174e289c3488af28503160c2e185e502de173c1cc86490c960a040338299081221f41b988a885030e6418e91a510b21f0c3f3427b8dda0e6410480ab000a160c00d828107ee173c2e183f307d2066413d829f06ae179445f817513820d9c218846f290e291445b8b97104a082a140c6ed0732082405580050c92192c2c1801b0b9e170c0cc8281254247640dd81c1017651f43aa88bf053e0fe4026894b104203fc1c28477090e35849a8429f8dda4a840d980050b9e325c10482730a82131c45b4281800a173c64b81990b861bb41cc80ab0c92192c2c1801b0bca05bc2288359041202ac1a187f30cfe1824434427b8a0a09f43888598841302ac00285830c96192413d84730412356c21b93630a7e02b40d98601001a4a844a7887c84130824002827b07320fb42e180ab0c92192c2c1801b05024a840e0829f04831374120816e853f006c13d80ab000a160c325864904120e6423985c30502476495080bb0c8651f2140c5e5129e05bc3e184ce84f7001410486ed0156173c1f685c3086e2284324864b04f647a41408009099e32441aa427b8726006c0d8826f04831274267420981560014324801b04f60e4c21784730512356c22f8435048208241fe42418b860e4c324864b0b060a7c0d98ddf048247648bd8409062e1d2214fc5c30c92160c00a840923490a36020921d04110a26239894705760aac51f4281800a170c055827f803609ba13dc0ab000a19242398a211ab610d41cc8437290e192c2c1801b1816082413d85c307fa0d5c1208609253e4a848ec8229085e06ec44e840909621b942f086de84f711cc05580050c9228846ad83990412066421b94871816469c21a88b70c96160c00d850504e2170c1fe8c97098e09043ab90aa84830e643d685e5129e140c0b7887d0f86480a0ffc1c123360a9a06fc67f01be27920bbc097235902de05389c10a5d02ae05b942d0dba02dc1ac80ab000a05dc1fc8e8508ea090482e80d503fd05de05b80ab22de05dc1ac85d282ef05dc05b87730c3e06640558ba7027604e41088e8524ca0a020ffc0b7145505de05b88af0dba2882098c17705760aac4fe40ab800a02dc050813107f202ac1c981ff1ab6469c13f83a705120a8c24585a511720fb466a828d0ba2479c1f9857125ae32b435d80d5107e014ca1e827b046e4182146c0ab276607fa144c0ab04fe0ea405081ff0726001405b894f08964ecc816865b23ce2bc41b5837906f61eec527877703f20aec15e887684ff02840ff8d5b234e02ac00280b702620fe413f919509f206cc6ef829e84ff001405b8131097e02ac0ff928b27660a7c816865b15e20de41bd87bb0a8e293c15e92a310ca4f820ffc0b7014222bc44680aa82ef2a8c15789fa815702dc1ac80a1016e28846ad91a7073206643b9800502620fe400d84f90ca61d843ad8c0b06e237940bb829928fa072c2b780ab071105de05b8773014200140988a2107da14d42e485c307e60fe46ad91a7033213e400d86db032a356c0558439139a17bc21186d524b504c605080b7026209fc1c983a703fe0a246ad91a7051a0a7c15f848b124e04dc0bb42bf800a196c816829f07520e4c050894f15e2112c1b5837906f6479c3dd8a4f24161ddc47288aa851b028413f81310752194a144c13104fe0ea405080b70ca622ba13fc0b706b204c605080b702620e646ad91a7041214cc0cc93b3053d082643181fe8333066415f82bb154d066650082b913f504c605b88af111a)))) (q (q (ReplayFast.packedGroup 6 0x1d14130826304ca4e5414c861526564eec0fe86010c0e18b421d87bf09de07fc1fd84bf0d9a086c1ab8ba70b22001480690d91e6a434c86b90d51956020c2238805100e0d943b588330bb2176c1e8846d122611ec5d046cd842609fc16a8714876350e41d8466192fe19822fbc0050bed005600d80148d770014849402f853200ba339c01b13290a1e0028286898319cc26046ad83aa47c2350c469256d1a1603c8077003600a21d1c00507450e360fe838c89ab0e4c26a438f871e20e22e5cca91381166635285ca83ff0fbc0ff426584c60994215805b01560b6499592670c12001451e85988c873e8480682f721c9175624184ce8b33166495082190aba1a14297835905ea1e022ccc1bb0366065c1c4426f803616bc92c85ef090609ba132c2d904ca116c2b3c45f27c5099602d807b079610ec13283ef002202ac16c932b04c618242b3821927da15741c484231a9232422b3c6090446006c4af8213115914be2978f7c8a6b440c91f9317214514be7c982771de5099602d807b079602ac16c932b04c6180451e83fb27c607fe2d7925918fa45ea0e4d117203243a4157907082532e9c15f40ab84ca02ac1f885c307f2098c324864b04c2006c13781c906b2482c09481ff04d60b2409e80050b4e042c32141ff8726112422883f107f2160c00d81ff0e860dc403d80430a5d04a6094801b0b86098c13786490c96160c1fc80ab03920d641c9844908a2002490582610856518c3378d5909f2493c297ca450acd04a600d85c304c619242c183f1015648cc29a81c1059208ec1aa40ab84ca0fdc1f885c307f2098c32485830c96098400d85990726482c8f481af036206cc919826f0392002424e8451089202ac29791a504d61a8409e8129000a17542d3923f05e6190a350c42b0cde24c22ccc3f707f2098c3258599173e23641c4459987ee0fc42e183f904c619242c1864b04c2006c13781c90d42166413586cb04f62e9c0ed459987321d0c23b8451089201ec02185670b322912350c64b0b06192400d85c304de1ab4130842b28c619bc35d826b0d411aee1cc874310fa11dc45246ad87e2170c00d92330a6a4214350c27b12bd1a6e4cc85b08d0f43d484d910721fe02248384643a0223f8c321901289630bdc2588fae8bf70d6c2fd41dba01a3cd486990d521b2424486b808103b5098e131865107ee0984132875b0ca646a421e84430a0e3532340c0c1039519b680790ed05063cda331c0051efa3ec41b1c2831de5098e1318265808201ec00b809f06c60a32131d0510ca20fdc3c9865107ee0fc49d9853507060e24132826310cd191680890131fc64054321c0891ff119067d1900f05d6430a313d00d1f42185e17590c08c0b291486e45fda1de403c17b8fa281bf037c7e142ab855610f218fc32326ca15ba0dac1b503e60c7a2fdcb5f168a0d2455545ef87de13222f6d365138517861a18be08bbb0cf419d8aea8b7311dc25c45998d3a12d22c7c6630f2d15c607c81ca8a8f200c99b4541a246408483b82af21dd14ce23b86408a470c2c25c4505804a30ba27cc6a10609139608085fa85f7076417d44e184424034751822b1fcd08ee1cb864b0c0209bc0ba8449064d08d630f8ed4844308ec1108237046a3af2260c36f05b912ee2a282188963089c7c744998b9205ba248c8ed24f9122e1ac8230891311449ac42fd8cea0bf4248448790b60e2208fd3d9091e047a1c6c001071911d650a93e3192105960b28a1488e70f7c1f0858e837b06f42fe442da7962c02211d32d099d10760dc809d0add102617b912287571d2c9494247848e4f1a1b8c49d270a05ba1b3c03d1de10d6e19f833906822b5a184d0b91eea3db217cc02902c2122408b42d98c3e4e4a167d32b07110b0e7a382c1a04209dc85142bf9e6a43848698231185a41a215ed00f21de0bb486142bb872a072a15cd09121b241a486b808921a90ac600292eb1fc50abe01f8597044e1b12155c42309c2110a011c02322290a7e52289268513001493740898bba02242238d8d18b50a06028822514ed099e002826682d31a940b4835b0b9509ee1cb816f02ea1124a1742738bda0c12138c005191636cc1418d0284cf08248764241800a4a220a9ccfb02a5082e2ff86050d9a22f2104c0052119076e2ee86268333001447c4153800a359c9d38c8a827b00147f041318aee15cc87640b7807a3df2055c323036a1c9c39b917c80474bc47694005800a02ac01180b70c89037e964861705e63f5205dc493234d02de01180050156160c05080bb016e037c12582a3063a0dec6eb40df817602dc58480230142037c8ca81b323d21d7c3f440df8046001405585831bae054c1bd8a9d264a1fd205bc0bb0726001405085c7004602ac2c188d7132602dc06f832907520d3445d8267119a04c409e837b119213dc167939d0fbe1f6417c827104fa3c9a09ec023015600142c180b71326335c64687ae8263008c46683a7075202ac00285830726028400d809f086e10bc629853f02621bd4301830502de06443368a8909ca2002098c023015600142c180b71326335c3d7867f1eb5037e05580050b06008c05b899311ae02ec09e80ab000a160c01180b71326235c629834301be23341bf8cd70f5e19fc3ed40df9f2e09c47bf40b7816e375a05dc023280902de997837b2081008e00280bb0046) (ReplayFast.packedGroup 6 0x4ea41ac80df05fa14d445042fd84c60d9408583ef06aa037c20a84cf025e1a9417e436582160fd41ac856d1142488c1ac88a128420d540278365169e28ac2a0c46916b90d960818169061e0d942a08c270a1a041a2b6c04f058e042c1f783f506aa037c0278263164e133c54a812f0d4a12f4388886b0cd2489c221410b86b2037c905810b0ada1b0e905804f00ba4d1479f807b2032010c1418fab223204f417b82a5223515b69a2871307f5042e1ac920b06aa1bfc0858359241601741ec807b008629142b6410b86b2482c1aa80df0d860fec0858713884e45ba361d20b00ba013c03d80430e2615b636190191f5648042b64713952a4eb42db81f920391bfe1fd80450216495c36145db96b62d742358a2a8a6b10ac36b42fda7520bf425e41db8bb600f401c8ef281bf037c1fc800503b5139680a82f118823ea20edc1db01be0fd421d922328420bd617a8f7d05e63eca236d28b009e0b1c1a08a9486071174181845a83b7076c86c80df07ea439c79e8039221615dc15fc3c5100a462c1f790f106aa405418082bf20da416410142bfa4ce0c3c7d482eb218d09be17b901083b7037c1fa843d01be0fbc1fa804f04de43848068f3521ae43540ed90d30af2382c22388050ed630d48349267054a190a137c46d04de0afc450870b04c2037c1f7940109ca116c9d49393272a191459e937289cb2cf491f8b4e857f098406f83f507de013c163867d08b64ea421d807b272631040159223272a47cc32285fd078a20143b588110a6a0bdc272426f84c2037c0278c4104de0fd421d83ef0a1a500437f8169057e309c5fa8107247d09be06f83f5087631041aa83ef009e133ca00871308b64ea49c9826f14291c4e54a871182d216dc2a6426f9a1209ba236c00501be0fe406f83f508d905a60b4901c8e0b508421d46cd8ac61b320b1c16325020ed237fc45b27524e549c9826e88db0d642fd900d21a643648708cab100e20cc402876b21ae037c1f790d503b6111c62d90692866116c37f852908da0afc5a746ff86b217ec86c90d321c2403465588050ed643542ca90d7088e1cf41e846eda02a443c17990d88dab482c1c444b1a0322434864412985da431206fc005009e04a41fb804500f6016c33e84b11882482c1ac8231108e1a243558a3516d22d5423480de896304a4022807b0cfa016c1fb804f0daa09961fb810b04c909be1378645044e12c483b4129887a1bb41fd8129009e1bce42387ec8ddb04a4905805d07e201ec021835b280210ea1adc3590d56190c1ad8b5e89933ea417b910e825304a41fd804f09910ce619c833f15a11bae17b864489cb3e947d38c5b1f1d132621d87ed24ee1bcc37f81530895102616384c9046104a602e807b008610ec02784e50252107a0b4c4091f5d04a6027843b09ca017403d804307e204a40b483d90bdf29149da4169809e2a540b482c682530fc402793e30252117c2ecc6ab152913963828cd682d31b0c0fc901d0d5e4082094c05d00f6010c1f8843b009e4f8c900845f152a0b1c2f78c8702d21764094410389ca040a1b8c71306e100de01f80368dcb0e5c45e46e3a15229122eac03f0ba9137e26791b509be32421b3c03906cd00de01b803b1ded1a5e34b811b16dd1b7e79f91190506406236ec7370e6219dc4d946dba38e30d236bc3e320a10aa62ae82a88dab1b0c16391068d9b155430646ab92823f0487086af21c919d658b8a1d08ce2caa163d14b189e452c4ee82c68c2f26cc23045ed934a0a9a2edcf37006a3e8a2ecc5b72759175601c8f06891746c433a816486cb416415fc5b7150a11a45fb426fa1ee41cc885909f01124402131c011249907fe9f185af045105a688d90c905de3eaa094d1231f5e0bbc866410b87d61faa055cfaf12e24072027c2610c5a098c0558b2903fe042c213804f272a187c8d2932b03820c940b4404f83fe4764131810b084e10ac05582230c12098431682bf07f6013c09488a12656186c30e9463271a109c21583651261013e05582630216109c15f83fb085607fc303801b09161d8c450826f009d122e05581ff04c6042c2158b290c12122c1928d5107110afe05581ff000a098c085842708561804303862d07de17540e485cb290e2912085c1ff01562ca413182610c5a042c9ca861f234a1d0c99581c100f60c94022816986ae2e9c00282be821707fc131800502d20fac1fa84310d0e1914a43810a82d307fc1318609015618b40b480050baa19141aa8689057e0bcc2a045d5815618b40ff91d9025200141f7920b039209961aa8231268904a65108357025105a60ff91d90156098c3048607003609943b1932b009e49ac0b483fb24260e16211838682d3187430d805d07de05a4599426583fe02ac13186090c0e006c13293bb265a266493583848917098402183590bd909960ff91d91442098c30380ab003618b424589990d5604bc2678264891702ac59481ff23b22884131862d04ca0fbc2d8827f04df484c26742658392122c9a241ff8156098c130926705b209949dd93950c2a0a640ff923307b646dc8bd80a707de09fc52282d50b2507fe13181ff0856016c03d804501560b641308265272a185499593bb24ce518c13793d907f60d941098357174e00142c8d00d1f420dac30b4365a8c6175413f41ff80b601ec02280ab04464fbc59482d9060a)) (q (ReplayFast.packedGroup 6 0x72004c27b001201f412b85fa80fb09ec3b1825700122ca45ce807c84f7173c03a800900fa3c3c26740098c5a00242a3800521a63b2c83490e1201a00c45f340eb8a8e18b426580050b71020600286268013139430386010826006c2d986490c96173c2e1833907da17648ec827b0572190c00484e10bad002615c800504fe19243258393089200248698ecb20d23cd48488c050ab6430486d81ef010215f40758964857310bc00282b88bb31394324864b0b9e170c19c86070c02006c5868cfb134213e426745d7944e12045138a351796288a2c8c9d51869139627285d284e7357c1398af089cb13942eb875b000a066404791a70b220e0a2ebc65323a24c740cc45b9a1a641a461690e089cb19442e780750ec647a40d991a5000a434c7659069006607bc871857b075a006c2e483ed0ca6436486a89992422167432c88050ed6153c62d85d721ae0f8c84844cb89963d4a210c421013910760e0841c899739fc7a580331e3a165c7a986c51e95128e26584a315a5132e1a1833b17d512ce369838089470cf457d40a7878a128c362407d814e01f2209c4bf10ea01d20c8c4b302de06442dc422f9dce0bdc747407ba45e1764117407580f601d420983392516101432b82a58bf61e0203dc075000a0ce4945807b054a1d845cf87ef290d104e19c945109ca1bca03ac07506724a2c062407586724a2c03a85fb033101d6002808f067201d402484131aae02b203ac08f06724a2c1fe91a70bf6434c8068cab101e202c3c2884b1d96437419c85291f4248bc175807509964304834849506d615c232bc6570cb71d7438585388caf162c6eb8431290d12ee1c684ba89cb10dca4343b789ca449a117d0dd076e3eaa110c461017a4b9a102c22f09c208841024643a462346c86c4605889605ba2f7c58724d117ae2d2889e89ff0c1427f86a68bb304ec09c8e8a8b9750bc8c845ad9dae3a7c1418e7c8b0317e457f405780ae100a013c07103ae009a2b8c82927c5159e2b392588adb0014355455b8c9209fc3258d8f08a243921a0c00521b10ce62ad83390682156e555855b06862d7a2add345081901f603e8ab506622a9203ec34300f914d600290e289cb45141769034896f1514973446da36245ec25a84b70b5a3a6a206c00521b90d06002934285d30ba4805433f836e0b82053c33f0682029a204c9b308b5101e53e8a05098a2a12164c2c915a50ee61dc8a9708d230221dcc46508d629ea1b2cbd917c21314568432f88ca33e2196c62916650bd61ed840c859328042338ace831b117c92c4183831a060c0e542bf800a040a158c2b120e90aee1ac85e6854b196c2c187e4851b18cc7d84263831606040e5405798ba4f8a01cc057072600e202bc0570bf6098c1aa8d8f00730a3401c426f8df6133a132c2e12476126a131c039072e0a32130c30b09720fbc25e41b781ea15c20cdd1b107de3242044d0fb20ee428c044910280f70e5c5d38d8e80af00e4020807b00b6015c3b991a51441042e3ae868881f33e9413790fa81bf2cb433580f901ea0aec16e40a7865a2b2a03ec33f065e2cfa027c36b20a100e6002807d1e7a00e4027910c807300e421380de8073001403e803909ca436201cc07d0072195a027c283202900e603e90e71e7a00e480a8581009e0fe415f404f80fa439c80a858101be178c2f98f3d0072029c203804f24160f14402876b0216160c1f890f10b66441c1aa92690b9641b48b493ad186a066c350410b80fa405402783fb00ba01ec0218fa905ee06dc2d340a7800a042c03e90151e7a029c03e90151e7a09dc84c804f05e606de152910e821701f41ac90d8814f0a0c886407d800a01f4022810b01be01ec1fa805b084e171436f85fb2516099203ec07d07f2001408582c9014e01f41f783b92752037c36b801b04c2098c21581b728120bd20dbc393036e078c1b243b9a75211148698f3521c2435401c8577078a20143b58c3520d2499c97693ed272615442ad8461036607048f481b50ebe399c32140a78592029c085846c814f042c164928b014d0b2603e810b07de0b24222804f0a6a4ea42fd90d31e6a438486a80390aee0f14402876b186a41a493392ed018a157491386428593013c3b9810b0bf6434c79a803921c215dc1e2880b10aa098406f80a70a5231040628fa128c610ac268948921bd029e806804f03f20b1a03ec005014e01f416483f12752037c36b804f05520fc413182610036482c1c99277135611840dd81b303820ee425992270bdd0b261fd80a700fa0f64905810b0d860b2452292f485930fec1ec920b0c0901f6085804f00fa31042f3823185524d6203ec0a72416013c16382630216037c1fd823100fa499c20440c58bf6174a053c0a702160314222804f0a6a0fc49d482c90bf6434c80690d520d20d6e36d8caa818b042c053804f0a6a0fec02e83d900f6010c2b685fb0c09029e0278773014e042c0278c410bf60aa49ac8642814f098c130810b01be013c1fd805d014e01ec02185d90812110c42380c5178e0d6a204c409088621ac2f3c2f50c85176603e856d908e17ec344864280fb006c1638409046216bc03e85d88a6b029c9d48b3489fb179c2f542fd964228642358b1e8217001408583f107f20d544e08359009e0fe462082fc86cb05f427e42fda4160aa452293592769042e08583ef06ca) (q (ReplayFast.packedGroup 6 0xffca2584ed097e17cc0b081751d82060c26683d916b628ac1638b4f0bae2d720c1c5f3099e4b4429f85010d9228aa0bac3ff00ce33540ba84cd02b905861ac83a907260d544578161088212ac1878305063a0dcc1514175a7c607fc901852482c322bc70f871b19aa11020aec3ff099e0f6409082b480cb237c182404d803601342c480650c3e19244cc866b00720ffc9f183550e6e2854193812b15990196026801b00ca1a22026c609009901963ad86550b86082c1aa4061959a1952026c039003601342c185c30c9619241aa806500c204bc11d406586b20d5402686490c96170c2c185f30036057430081750dca12bc2378387265a0584522806482c3006c02686490b06192c2e183550c0205d4257838482bb0d54324864b0b86160c18b84af070e15c499688ca80cb12440ae40618b0607f49408061000205bc0c883ed093901860fe80010bca137418b85ea809b17cc1ff8405097e0d641aa83930ec601340f1837916524cac26e861d0c3e4f8c7608061159a1f743c58a1500ca353c0aecb5b16c22d6427883aa80cb0b84460814c80c3019403085030306098c0ae8b5308750136088835906aa101425f83ff009a228426783df094e17cc00d860704fe058450a82d51d8210b41d54161a40226b4995404d86b20e4c1aa840507fe006c21b804d0c02181c215817502c2133c2b381e7070e1b0c28187dc8d931b245804161899a0f7c1f084a702c10eae1868b4116b60eac5b046c996be2d844298b5887574c4c36483aa90272b0c56746758cea204c1ff4833967a443a220c441020520a630f92be904b0f9c22e4821a1ce1e9c885481f9a161edc88a481d8496100a3ddc1dd258a035a399ca850e66281206acacd2655033e06780d50f75204e114879a90074cac30f872a8fbb4eec2668acc8fa7044c9f987e684c3334c9f9826082c3058428a41bf837e0ff23c6c3ff27c600223a4cad915d211a4502468d97ee2a142348c268cdb055c07f452f800a14ba2bec0050cd9082e1cb820a866715f41994565868615922f6c01b0bd90f7605e83dc84e302a4969415382a609c2017c1bb005d0a762f4829c8a4f07dc346423b803608ea27dc57709f5139e2aa878c84d7139c135420b8eb6082a0fac1f50a4d067e27a819e866b001419a461186b201d22a6ca45279e04843e993ad0e9218443f941218a9a04843ee48018b0603ea3faccd30c291fce56c8bf30ab22fda3f8cbd117be33e45ee46758b8e0ffc2d782548afb0d2482744cb88760f9c22d41b9837207042be41898cea132c23586750312132a3f7cc23150a309c2eb8bf6824311ac0904015a8961b3400a434f869e09423f5c43b0fd3178c52340d581aa034c74147e781da12f23f2c3ef07da096220ec41d0645021e2ba80868fbf092c12484048f871f0c83b429d853a421234fc55d0d3e50ba254c72709511f6e1fd840500ba4992102c24724d208121c7c0b1071d1f660db82da8eab090c25a462588b6117439487548a6705b417e43db87b6189422d415982b202720dec55d037a14ca3a1c3970626137231dc2f71d3d11062208743193218ec96b47d1861e0b5433946ff88be4f8c37f47c993661efa3e2d16502051f0e7c782f71fc51ef67618f2501a242623ddced301a23d023dbc825150107c6767901521e2442486390fd1e7a4414018805303e11ebe12780388ccf061c0be80588a8f151c33390430aea40fa3d3c57718dd1e5e0218b2727e603c433b479386a60a5c68084ce86df0c4c1b78304873304144a49422872b0e5416d416182c20e623c4c0290bb223723c1ccab016e0f12232c46514d51dfe2ec81a508b91d269d687490fa51dde0d9919c8ee70ea43b34771a4123b323b6d02120ee089476c47578dca0d4a3aac1b30a7d1d2e3a584ce88cb1194534474ba4260d4a3a4c481111112de8cd83b5096d1d161a9826f052d1d0e7c18102869701c41a5473d9bba0b6a39ac94b05411cce528917f15011cae1a688c4819f44247b380cf1dd51c8e1a68ab88e37480c153418d831a0ffa38ac033007a3a22389c30f28691c4618b83528dff117422d80bd257d1a062a283150d011bee2539258852f0a5c26746f3840e09522f8c5f119a11b7e76093448da72fc453f8bdb0c7a306a362c25506b11b0e0dc836d064d1af6151867305421cdc398894b01e23d52350c94b2329195e66981130ade03c4193446588ca11ac532464388d22f4a315cc450cfe2a522d1c5a30609176605c89e28baf077c67c418988ca285a0bfc18902fe072a2dcc0d10cf5168e1c6862a89db13b4202457f87b2133a2bec09d06151486290867f17c2309c542863d17ed156e2b783268a8f199c2bf8579229d14865f18c2917f218f454344eda4ee168c1fe44e58fa244e2216c42d16b5136639384d889c346c452244d98e5e1cdc27c44538876114c35e44cb8cea286c2348b1489531cbc39b873b09f1126e78b8b80873311bc27643398326498a13dc393073228846c7425781261482008c011225d05ae078849a801305ac12b800881d72bac19e8ad0801309ec004816b01d500260048761067210dc29c932d256605ac26683ff08272b349dd43398ca205ae004833925164cb40b543398b9e139413dc27b0bf5085610a91ca857312a426c427ba516002200cc019018206da03ece9f1d8609dc73e401d83be) (ReplayFast.packedGroup 6 0xe5c5d3827a877f001486843b3908a06b467f84a087631d8c1ac43ab87e605721ccd1d506090e5634591d50cd2148a1c2c49b067a0cec55f40eb81d617742f041b5836a086c004437583ba035a0bbcaf102ed00060fe80010de24d5c2d1417782ee065a1b9c25300710db692f829d06090d9e23e912886c30e1c4288382867f15542a8854a862f1d6c2c286ef0bfe1924387860485b70b6c18b41558c3e4da20a1c1d9098a1a541a48c8281d300e403a408586921d3c34a84c50c2602c40eb8391023a147449e8de90ff61ffc3fb879d108606b43dc814327a6021426d80e906c201b40378154865b173c9dd4317899a0f64631877708c10b6e1ec81bf8e521cdc2668bce804b06fc20240138026009408941eda0a2013c0f682da85830b6c16e801f10550af601b83668537092401c4261860a0c4c27b424f85320ec2050c1bb0141090e7838e7d047e3d0a11dc5450ef9084618283170d25076e2b7835283931c0437a832c82530c4409481ca83230dac3ec418d8a7a09620a2c4b30e1904a604b837510560cfa093c4a9097904362ba86af0d0503fe317814481f31e7442192e51c9644e2050c1c101fe1762044c9bb258d01360ae8741014200140ae8089009a043403c8249049e006c07c83d902ea048410f910b20da441c88785970d5e2082050c15d0e820224266810d07de00140ae804d00f201dc1278249097e05ac2f98329003602843c9829706a61d140c8836d06d60b4c014877f0bb21082050c495069a0c340508121088a4ea40c68cd31d1a4fcc6299395057a34441df82c1100a1dac41d8127186a04a4808418d82424ea408191d71a12205c217852f020a0bf41bf83790d9a0b720aec04d043e04341278249000a022400d8b2900f209840ae86090d1105760b5862d0bfa0574439880d0f0505ae231900f0af243aa0a6d4272039049e83393f520dd03e605a810319a64fcc1d940b5938202d2050d015056a3a342644089821a02241f781750142043404483ef009a01e4522800501f21c1c0a640f999ae0532050c10d01120fbc02680770492093c2098a450c5a00140e4408981421d04026810d049e0fec2678249043e151c04485110e1604444508353060200142fe87c3077e20148c5820301f10226026810d049e0fec05084cf04921b34002812711425084287843708560e1c081836b0b4e14bc3758088824f01e403b824900360e241a9838325a2143c0f287270cae049c4f380a90d0a15bc169816a81431824344804d021a093c1fd84cf2776186c050822316521d843168249043e4b4413f87970712228421b81db0bfa1f0c5f38168824f123c920812716e905763e18e4702d1053680c911b09620bdc7468faa821b05343a0815d021a05d632d920b28a60e22086c15d029a013400d84cd02ea0d4c08685110eba1c2c1c0853f0362063408880050f8a09520c6c24b0c06237c9038800821b05740a6804d099a05d41c492d10e4a0e0c0ad81e50a1e512c36683530be6006c0c683ed0b9a291c6eb85e31162376c3e88409091e4104086418d87060e240ad839707fe140c1f293a3031a4e5456f8dc2831b081c9ba417591421d94385818c82c33a2c31d8ed882bb057402681750fbe053410f85f306520d4c00291f30a9a3b44838911b21d24064883805105ee12c4a1e8fab237234620aec15d02ea0ff40a6837f022208441ec800502c108461bf8111148a00149da417582ea0574026801b06a60e5c26786a50f5208441f6824b0e9626aa108c14d02ba1c040ba8353099e1a941cb84dd0f5201341ff86f3048505d60ae814d009a0d341bf837b099e04440ba800502061cf416e417586fe0f641868121000a0e647d4415d809a05740a684050b9a375c523939b07fa1dcc11d818d07b20014090829b18a6107a0aec175029a1d9c026835306e6160c12a86f322ca41040ae4175829a1b34026801b04220fb42e6824b148e26ac6eb85e302ea116c090800509921912108c04d029a0d3426784bf0be60ca41ff825507b207f418681210e6600140eb910f202a0bdc108429b8242169a0c6d44b0d9a0e4c1a686a705fe160c12a867507fe1e6c0c6829b09aa106492c4373829a375c306939b04750cb630184f8862b1d2c2678353062a12f2086c6d30a420432151c9e7071108ee1a987431b89084618687ef04222ec45d78cf91751082e1ec8408832304840c881838902060c5ee41e788ca2f542358642831b1e6c0c6825483234ef43f891330fe618f4540418383be208a0a6c04d0b9e095402685cf07fe16bc13f840500ce1f74401822316521824344857f07fe101437d814c82d7006c014866d015905368b2867682570e542cd410da206447c269911280cb05f4086404d80ca1c1c0268cd700cb00e402680650e7e1ca439887cb07fe001409584ed06b21c2c1bf88a1029a0f6408881618242107a0a6c7d706b10196095801b06b20d5438086f507260192095c005009a1fb41ff944b09da04ac26683d907c2053476082c71065053666a815c825701341ac83a706aa058439b87ed07fe1b34a25816b029a0c9c095832d22ae11040bacc530e09053639f83111f7205342818459166505ae940891f03fd058602687ed07fe13b41ac839307520584a10811111420de4267816b07b2001415a862b137a0b1a0b0c04d06b20e9c1d483550fda))))) (q (q (q (ReplayFast.packedGroup 6 0x250c0a0860f0c3a2e0c28f80b3106e0364227806f00da0f340df8b890d2a04740a1946b07660f3c2ba943e8283009c06b832d1719035e0f58331004e035c2e781eb157603fc5c88a3f08ce2e0c30e800517720d9c23d8b93171213c41ec8b8b082a336206bc1eb15762e443a98a3f03ba0e6c07f802714422cc48f1855906ce11ec953807102821ffc2338b8909de069c08087911706035c1ec809f02da48cc1918b04866344cc07fcabb06862e42013cabb01fe28fc5c7802716f62e441a48331171a14445c9904128a613345c48f2f028503fe0138b7b171e28fc1ae80ff171a0cc60f583d281ff2c141ae8abb01fe2e4c5c7802716f628fc4ac87fb03ba129c2d980f9972201a442384bf099a03e45c440ff971e009c5bd8a3f12b21fe444587f703ba41042368b910e9e4f345c684a706621f1c5c182db18662e245c5851d0d2a050c27a80ff1a650cc651f93cd171a07743a78501022e2e2c28d83310b75129e5c7802716f628fc4ac87fb11262e443a78c7328d62e0c16d8b8886bb0e14013cb8f17222aec1a18abb004e2e3451f81eb22e2217c441885d112611ac0028b91094e2cc42db835d0e3e1b02253cb8d15762e4424290d8804f28fc5c887652516129c5c1802716620d345b6920b25aa4b4425f8b930faa2c12253c76517224b5461992d117262e2c0b98b04890b0d3468b8b6c8247048c5734399879a100a17cc029090a191a15dca450b25045e27785011a662e2a083c107184d02769d58c2281370dac1304069813a0f24288850d0eba01a4304853f035e0aec90b8cc50136045c9b384c080d301a497181af0137027428892d5094e48ac1c0406980d20fd44234069813a1bc41e4875d0732211c27e809d0e0e0f2400d85110a1a0a741e592e307ce467c0d88069044210fc9b383e301360be42f644fd89fa0a748df8e5f0136209227ec75d013a1bc41c6870707921444286845124b613061e5919f087d129e417809c88cb3ec41dfd01f04270bdc892409d8792006c288850d25aa1d741098603084e10d430485390a7e06bc0d881b3077e237c1e5882507ce0fd423286f5070202740af84fd10310efe10986090a224b541a980eb280a129a109c50d25aa1d743868213098214840758353029322440a4843705d60efa0a4c2ed0291148628881108427084c286875d05770fcc29c42138a1a1d741e4801b0ce22ac4931870d0a224b54963853902220f9c2d88213041e2cd415d44fd8dca13f42d48e5f134a0b5436344a78346129c2f3425784ae497a28ccb4f16ba2d1435c8a2a8987169c687865e800f001c261450f800e199a12bc00704ad0e660038398862f001c18b41c9800e0722130c00704c104a600381288423001c1084191800e06420c6c0070319140e00387d886df001c1b744ff800e1f2a24dc007093513f600385a282ff001c0bf42b9800e0ae2244c007091112ee00384ba89f3001c27f41b7800e06da17fc00705fd13de003870284c7001c13144ed800e13f2273c0070f510da6003836889c7001c3d844dd800e1a8a26dc0070a89136600384f689af001c27144d5800e137225bc00709ad124e003849288ef001c23b4451800e1142226c0070899112e003844a8893001c2244411800e104207bc00701ed016600380588743001c1d04307800e0c1a182c0070609072e00381ca8967155c0b744afa8fa00221ebcaa91bd633a460f43318d5203fa132c2f3086d00660038265003e0062189c58b009a0962060c0071c42030426141cf839e3e72168ca8526fe309a157c2f50f91089e10f80391d8108869d483e30625080e30e93a904410496113859d00aa00fc0f7857b075a32ac1578e3b100a17d413c876b2316153c43783d71a42080c6f3833105a204943e68d6489570fac02644a780963192236c38b07222dea199c04b008e110a158c0050561054e199881315c1001e0a9809f0f2a001a1c7c5a50b9508ce2ec845c83ff11b40ff40739b7a203c3c288052316165c11980510f4633443d393dd071e01ca1e3d211078e4492250c511099d0d763a7835c828301c41628140872f0e5c35283a088fb3df47d8866304f211f222cc05308b111f66238f9286a3158c23e41c7838e0d4211dc73b047511be3ae846e893b1d848d440ad8b9e02b2095c73702550af61de82bc8937092c25b448f872e1a02053c573014d120625f86e2840b087c102441da6ca10721b8c72b04b1004e009865685730ae441341c383860dc223ec56b09cd02ee3ca80ba88df1b445f440fb8b9a03ea232c50d114214441c0851102220dac38382be88c72a749e4415d83b24ebc28c40ad87e60572015c02b015a456a22cc083005a03441718fd287570eac0de444185ca0efa21bc0051f65108609e814d0d5e0b0a1ead367011e10ea191c1bb0366065a171c8110ed6014c22382e307a90c2e0e0832310f1049e18581268833181c34d827e864349641904413886a01321efc73f0e521cdc3248778872702d4247436d8ec24a121a8c09306d90c4e22d829d08b909ee5c98c2518521c74543406581de01920f8cee705da3b6a095c727062604aa0dec5cf02bb0014074815d07d20fdc2e1827b0c9619242c1801b0c1218042188427086a09fca4381bd08ee11241a881f107261edc5228d1887274454067916886a3136425a427b8b9e0e5c1c983510726) (ReplayFast.packedGroup 6 0x3ac3138353017a133c09787e280b3006c00386290c4218741bf85111366063c3358669000a03ac313835300b202f68d882ba80b319a439b8c950629006632880bd00b2096402082530e521cdc1bf8e5f06fa0664560818b145202a400c831e817b0164129837d1c82414202cc51306fa016421f923d20a102de3948737038e39046bf40598a261cdc00d837f0a220df40c7818b00b2188c0bb83532706081c02091730ab647140cd84cf053d01660c5818100b2095405b88f680b3062c0c0837f0082016426b801b017902de12a8cfd0926123a049c093016e403a049c03f00763e8a009c5cf04a9001e28980bf0c12004c003809306fe038205fc0130126001c062801b06fe498c55880bf01c341042f340138026024c0c781a881af149c18f40138126001c062801b01c20df4997870102fa061c37a801304a6096426e84db071a010c0b684d50c1609c425940138b06061c0be809306fa4cbc0708007018a006c28880130e6e1a6413880d70a1e08340c640d781ae170402585270db9035e0c3818f02fa10ec22984570822072c342818d1d8e0ff2009c09306fe004c82084e7018a160c37a818702fa1c04049800700360dfc28881c911be291426e834f01ad0386049837f00264104003851102421bb2049c513000e03140498ab10c520df4070936b040e48f430a850b04a609441fb83d481c3001c049800506fe2b04314861f0a22048486c40938126144c00380c526da081c931837d0639024e049837f158203840c780070ba50386003814081270dfc560800706fa1c0426c801b0a22182c0e484cf148a08f2003c1bf029e024c00380c506fe144c55880e103b706cc9f882a681c3065c9f880e0837f053c049851303531b5c21f414f86fa001c38086f5029e1cdc13082be829f004c305837f000a139c003837d0a22013420f842702420f2c00d89b31152202413883dd00520d4c16b81028027182400980c5003650dc05fc369042a09d2049c00506fa024c0d48413032a2ac40a78007018a0dfc28881bf083e04842fe8445017e4ff438982b10872105c22a847d0bee00f436d83c6837f107c214812108b645949d241a9800e0dfc131835306220afa0a7c609018a006c0a781950429053e3ad91770c9d02f605481da8127001c15f40138a26498a003c0070a26063c22180070a260dfc1a9809315620ce40628511009617048d88a4500260924125835304ea09549c19041061e12c2049c37f0a220d4c04985c1099e0f9c6484093800e144c0c78442800f0134049804b030e001a049c04d0b16012c062801b06fe180c1be87010dea024c0a78271017a176429380f30dba1d5a0a7c0930b16012c0d98cd301824fc435e409381261852062c0c52452053c1bf837d031e1fd415241a1876a12ea0b6c01b11bd03161bf8359029e063c1bf80c4829f001491485e6828300142f3413382060c3c2f3411f89b6086a08cc0050585045e30f869f1daa002207fc7250eb6371207ec30b232a0e3a07cc58508a205ba072c57707890376002894c81b318d437440d795824372059c77d02c502468178b65091901b62888688800728fc00181d71575000e0018aba804f0fb41f9820307f20022001c00316f603fc0138b91147e01b45c48091171a035c5988071016649cc3cf87a10f1e225c06c8b930a22037458240d9829e2e4206bc8a1110a4be4218804c8167000c5bd802701222e34905806d171203fc5c88a3f043e01c45729273079a1e6442680b31706035c1f9820307f20024026849c81af009c5c880ff00da2e2451f807115ca02445c692730f3221340598b830c3a000c9958b7a8167009c0018b7b1142111c96a932d0a022e4c58292dd171502460368b89004e000c5bd8763172228fc2948751099e02442338b830c3a4d549838b3122b20d2c2d983cd1146230a048c06d0a52133c5c4811d172203fc97d932301ca217403585b310860e6489c406d804e000c5bd876301fe2e4451f8b39171a024442e879d00da01c459891ff1706119c242834081232e44013800316f62ce45c684c70ea228fca2690b7170618741ec845b082a2e2c63484f1160a0dfc5c9406d804e000c5bd8b39171a1d8c51f809100da119c59891ff1705024607f8b91147e1d4426393b71c56069c0d081a9000a04ca036c21f004e000c5bd876301fe2e4451f8f05171a131c9db822d08ce04645b68b83279e1a9430e83d90122336415c80fd064e080c995400381fe009c5c88a3f073607743a980d7171a1d8455d800314422cc41d280710ff61e749398b8905b613345c18b9f01661a3c5824003947e0364059800300d9036651f81dd17221d4c07f802701ae2e343b086e7074a1fec44988430f3a087c55d862d17060b6c5c484c5028644e4a3592e50aea3c6467a4003800603642f980d7171a009c51f81dd17221d4c07f87610dce0e943fc87c10fee1fec2e78abb071602cc99680f9160a2e4c052811713ee0a1ca438b8b04b6133408f8b8916ee0474a2240d9804e035c5c68a3f03ba2e443a980ff0ec21b9c1d287fb1086173c55d92c7265a03e45828b93014a1b3c5c585012662521c0d784cd09d24f6c5c4406d804e035c5c6876117221d4c51f806d13e212fc5cf8b0480db28fc0ee8b910ea603fc01380d7171a1d8437383a50ffe20b43c887fb1126087c55d838b0c5a)) (q (ReplayFast.packedGroup 6 0x1cc4970418d8ec6063212fc0a5050d08de79d8e7d1e863ce47a382430aea51048c78870846713340ba408f811e294a108c383000e0e020c6c61d23fe06348d441ff886200520fbcee917d9068e0d1823705d240820f4d4210885072e22184df087906e61e483fa82af170c24c4155846e0eda04cc01b046500de21d843d0e16145201ac0371e1a00d47c04095812a02640e5411382661f0a085c1b3201103fe002800e81ab042c42384511131030600381108167019c12f4097867e49a2007c097202a132404b82b52372130c0078e8c812f025c1248fa8812f040480a8fa905d6431c3358001244e2f1c32f8c47051101862f88dbc80af1bbc0fb4015809a012c7468057009a162c213801b00c21b34204939b26d2375c209804b0222334c7108097030e371406088a1075219cc00a84ce812f006c026804b00ae01842c5939b1c4204440ab842719a61b342048dd7030e371406083a90ce602cc14d881c80c301340258057015a025c0308e8d1652006c14d841904464fcc344867680c3012c0304097a6c608b2030c40316521f4c2674057809a0f9c0ba83e90956104c2c5842700ae375c366944b26d24e6c0309243257208a404b825506e2019c3b38210812f00140ff86df103d018602683e7084e006c2c580571bae012c20981b90d9a11cc92a84b90e4e0f849b483e909561e1c12a8015802a169a02bc04d07d20f9c025858b0c022ca402b8e2101aa141408940578c0201341f383e90956012c2c5842700ae0954033809724b2018422f85370d6a03fa04bc01b04aa16bc0b78b2919a60d4202bc04d07ce05d41f484ab0096162c213801b04c216bc9f1805700ce4a040aa80f30052252c35080970396061c0f44261800a01341f4822307ce05d42558413084e3b041c492e1268a207a0dbc2e5219d064680f80df85da433a040c36b08c5018e0d881c100c60c648cd80df028206dc8e781910f01018e13080630102466c2e787410ba507c60f88ea284c3466c00281a28103466c13080ed010109868cd91cf010105261fb83f300e9018e2d2806304360c648cd8149010209260d6811082931694031821b0632466c0a485a500c6086c18c919b0222001c0028689034500f601f8714807700f401d8ea4838b06bc243405580aa07144ec423d8506404a11bc2f3088108d6945838883e7160c12c401583e60134366939b0862109c1058211002a06cc29f8120845f11a45fc422d809a10c4115c8a1071108560028eca841f173c01c420d8b9e03a2101c0051f4107de37c830483d721c4223864d102906360c6865483b719541d58652829f076c0a7822e83b73a8c6aa8e8881b70ca4428800701b60e0a0e3d1250d6244820d4d1b507ca16ac19040db838e06a419481a50ca2088c129820f03fa21440028a0d16524c9c1c280b102b64cb43008183094609fc16a837704b60f8c14985370f9e47ec3c887f704b24b0c03580db08ce0b241a18bd6838f0ca44288ac0837f119c0a941ad800e1a220d4c32910a217ea0d2c32910a2173c2fd418d837a0eac01340f181e234320c5c23526560d5a0bec01b0f1105b6002912504f2428a018c0311d21053e1788264825b0f0c80b82e70a92402a07bc0050b5903d611b822b1ef1024e8b286c480031c1c9c88001189101ce20b840880832a5419e81e6800300043358a3d0d15000600380f500224acc1bd836b013e1c2416681f722ba4e449c7858500024a7c96790410126000c02080f7044e2d7c5a2833d00e503de07b825480e7089c5ac8b5f16ba2c045a28a2b04ce1aec158814b0e9e074405880730f7501069c88709000e03d4008836b00024a7c9c785850aa219ac16f92b303ee0c3c10c80f704b100069c785852722001c07a80110cd60b7c959837b06d6027c38486fd03ee0104187831b00024dac07b82470a3103de0d2843880831614008866b05be0dec1b5809f0dfa089c020836f04a61462020c58500221cdc5478735054201040e08255064903d6003866b00220b8205ec4bf09c1006600d8998800f00641bf80390c2203ac00c837f0a220df40038359000a194401c82470bf64364163819911522022003c37f000e006407583590e121bc437e837d0072161422583f30ba2002432980271c8202f482840eb8e0e001a06ec6ef0df20c5c27f40b3816612ea00cc0070e0e0062039c0dd00e5038606e87a4818b03740d640b781ba1dea024c6fd0de20c1200cc005016e144c00c800700360dfc1be8049001e005c062808f13ce1bf4244935704d2076c5148ac10b890316054905080930df400c800706fe144406286fd0de21224182804901d606641a9826104921a9414b829e818b0df4003935704d902de0038cd326ae02dc1be826c816f063c828404984b21c4412a40198092144c22180490a26006400385110b0a1cdc00d81a9134a19a41f483f3096a0166522916e8093001c289837d00b200642cf85850036144405e858507e601240548395016e0a7a05ec00700361ca439b80a9087213b46a68c6702dd0166003801b003216144d9866b0cd202f4062401980b20064062c62906fa02fe3da905080b3006400380590aaa163405f80c5017b063c05e40c5831606040ca801b0c520dfc14282631dbe03dc27b850b025e04b40d28353031902fe1be82e101ea144c1428262817b001439b837f0a22) (q (ReplayFast.packedGroup 6 0x101203ecc2715d2134400a807d1826133411980932236211c34440938cf211bc083407d802e2a0c0ee8c570ff6224c421879d0ea64f4c08e9139028651ac09f857503565094a20401595d22a0c0ee8c2718ae1ffc4308c21275a4bec1b3847b0242304c277801500f731c460d401589e2241400a8c28803b21744208a8303be007460d82891852001c5908c6909e6052c38b853102e2031c05b401d90ba2a0c0ef92a5082a000c1c880b101c2051c6e78c290d5a007459084ef04c231c43ba849f182500a608886f70405005e0148b21002e01360038c28802f0d1454182c500f607740388c2123c61ffc3c88017009a027c10f93ad08f600e476584ef09e2004c0848c1a80f701f45908029805201ea03eca83068a0b140ee851118521d341d287fb0f3a01c4613945324e61334609407b868a2a0c16281dd00f61e3c3fe839c80f72a0c162807106ea069c07a404d80e20d141628c210eb21eec0d393ad254d00a60528a82802f2a0c5fa8121240900560038b208027004c03d804d086a005c00a8007086207fc19181590d12354401485cf044601f41a6876303c61b9c11d810280fb0d4c1088dc502be1a14049407b884e013200bc017002a180413493970026181c003804d03fe10c41bc8d091aa2001c00d868906a60b2c0fe80050225005e026858b002a187c014801706a6213c10381c1063a07d48ec4017802a34ac0144013805200542e7862d009a10d403d842702b61d8ca378f5d03fe1b9c00780650d120fd41f382370026066c00b91bf0a5e16e403e415b871201ee3048015802a03fa02bd1d500ad005602684270b16006c00a802902b610c41e5807b0d9a4e6c66b81ff015e048405c845f0376028435a93a480f7013421884130316056c00a80070222291403d418b82b60054267415b809a109c00a9409024204f61ec803680d3458c2524015809a01a421888a1086a005409e81e5029b065c0ad8382827b0134034822c805300a4026843111420d62014c0ff009a04f41f483ab0052048209ec005009a05340c5862d084e10d4218860903fe35441ac83a72656019401c891f07ce1a2409e8236829b01342188005031618240ff814d085a3eb43048245071105360c5814d009a109c21a8005044e4f8c0d882d9257e090c00b8a2f027906c60c58609059d062e090804d084e05de37f82270bb505360a68177009a006c50f843503fe0f2c218818b254247640d9805f0545062e0a68a1f009a10d421881ff02ee1a243d68389000a065c0d991a50266062a0a6c14d009905de0268f5d029b109c22f8120827b001403e814d027a404c80881eb1ff104f6002807d04ee1ef40268005001e09dc2188427213a425c041813d213e0fa484a844705c61164418822508e2418c316921a827b09dc11f8459212a0f9c09e81750a5628c205dc1110cf6080a03bc1111d15019603b87630c0218240de80652416001400786550c3a013421a843103fe02ec344809d0206078421040bb83c60de434481770842027203bc06500ee482c02684350862001c0888005001e013403d8a4502420f64014407b800e00140078fab1e7e14cc88a407780ca482c02684350b16335c0028dd7001e048416880b907b2231c09e4065819e06c48f4876319ae05040d891e90ec6033c66b86cd28961c9c90580e918a601ec03c80650222064c1bc8ced00ee109c1fb858b04a6375c20e80ba80ef03a403c80770386093466b80e90386512c23183fb01760c7c9d181a88177113445480ba83871fac12941b18362078c08841b1819e05e63448140819f001c3838111028101ee0678179080a06f43f481b10876314c03d41b1a84201ea0bcc007022201ee186800500f5033e0f9944f2416033c30187070ebe47a49d081b10386291400290bc819f10d4218842703e6482c12888e904b24e8428b8cd70d9a375c0bc80cf24f21c9c240813c819f04441eb80cf0cf6080c74a8fd7233210da149c5cf0e810a26278801c83b307642728c56850f2834316874908d21a341a48bd0850b154c2b185e30811009e2e78027076246a213fc5cf06b1054e5df832b08d2054a13aca81143213cc53f41bb855e185a0aac4cd28a502ee05d862b24a22a541a1893281770edc0aa92e8817300dc2f18029148e0fec1ff802f005201340a040378052013422d8621006e291c1fd83ff005e050201bc029009a001c002845d03661c2c31281bb255e070401b80bb0bcd00a600d858b084e0f741ed845f08ba116c1108409037606cc05c87370e521cc400283cb086200a413a8ddd0a7e109c2678a450d0e0a6c24d840284eb006c1ee80291bba11740d981bb044218942ab844d148a133c34342718b022bf2122cef9061908e685d824504723ad2136c8e900e908ee2058502807f0fa46b74033806600fc74f415d84760572132c3370d2d05f630e817c83931a741a84035857a00d2018c03f006106fe09b80ec83371c8c12c41638e6e1d520aec16309750536002814c81eb0cec0ae40ef8c160722076c0f523f1016e5df81bf0b1d00be08883f919a6469c01c804304ca094c02d826d000e006c02d8043005203bc076852707de4fcc13283f5032609c4267819b097a00bc393872f24f23712138c00725164b441c187251b860884498426d803600a41838187022109961fa804c84c73f7479a42618f7e) (ReplayFast.packedGroup 6 0x1ce00f80b680db019c00a4069841e019e00f865080c3007c97c405d8602018202dc01f0ca500d600f80fb0b0601cc2e8401f8026007c32586010036055c3248449037a002c050401f8c02181c00d8013013a00d402d88e904a61f9403c805d0b5e05bc03388fd003e05f474681a880cf1804303801b0b5e05bc03286092832187c0348389030e019a034c5af049e356c0e4822880cf0194009860100da18241c480db0f020a640c984e325b209aa02dc03500da1f6c04e801300da019a01ac09d00da004c01a805b00cf00e43c6836d00cd016e00980e9006b027403686010c0e006c00988e904a61f9403c805d0b5e05d4032816f006a001400780cf01b602340648011233e022c0be92a118ee016c03488d2806b1804303801b013a004c12985af02de1f9410f806d000a00d431680ad0162033e313866b0bcd02c60b5862d01b602c41e290eb1e6e43a435b8139154102c6403876f05e2406480e86b70a8502b67d582031de63e8c7d7941d0d6e158204ec06d07fe0fec0178609002605e2036c42700da03fa033c6010c0e006c00980090b5e05bc0338609099e12b404e81b504360b541b0409d80261f92036c09d016202dc1f383f5086a02b4316801311d2091c002806d046e034451540b18b164e3c058409da8120272065cb5b169e119c515409d802602dc0ba80ad04da0fac66c856d013902de05b80c78026033a05bc3cb086210d406580b711420794063814c819710c411580b799ae109c2c58431016e10d49b481210f7e0c8c02580c79d1a02c205bc4310b164e6c9b48427016e0f5c58c8120816f162c2138dd7086210d49b48121027a132c52283088163004ca0480a1800a068a049c2391ddd020e08791870fce133a03ec5a5041a174203dc25916bd01dea4385ee80e716842cf84e7289501c629c810b0a7501be29c853b0e4e2782036c3f500da004c0a7406d80da10c4213801307e60f9c0378ea31d663a9c7558ea91d6e3ac435885750b2a020c22385bd10da1dac40883d1081e125426884d31b0e3ab2037c01300de09740f8406f80da0bcc13e8ed880db10d40098e871cf20bcc73f40638bce014e8dc81a28093158c20b820a80831a24020800b0dfa16149c781ad0d164d5c24486690222211c002800f009218a40904049800a058c15d40418b0a4e3c0d680130016173c1aa8359000a482c344837b2766166408882ba8057198c07b813722dd002e00586890b0a006c02483ed0082014c2b18d6f280e0fcc149922308860ccc53181270941002e2c2801b00920fb402080530cd6158c6b783f9280e0fcc005883d0142049c230872925a2133a005c04907da01046b7844507f2501c1f98293043e018c1258005044200ac1d7824104ce17dc1588c0506b630d42c881ef202e3fe47be881b01c6002a031c04100920fb41108063216a4ea42e3940705260d3c82892b326820872031c0490b9e0fb402093a90526161411086cb00c6003c0cc84a303ee11ac506405380e603ea020c0410092173c85a80050242003a026ca9503124944082834304050106029806d009a01242e78293097e19e42d985b5152a079c0208b030d7e00141cf4053809a01242e785850cf216cc031805301fd018e34586890cd607149714053897e2a540f3818903a60014722834924a10136911940707e601241f68293009900ee01d8f808093501c118801b0b86012406e83df0c96180407c404987da0fcc0249223009b10e422182210db101262c28689009a4b543ae805323ce4c142d0804880a7006c06e83f90c720e840ab86530cd60d6408b404d8036037402685a10c72479a026c01b01ba0fe4118875b0742055c8e886690cd601341aa8475099d01362ae8009022e18e407e402987d2157a00ec1a500c5005e235800e802b007400a8b5d1506001457486f7022201c401c8e8a802b013461480171842005496a8bde802b001400a4017800a00a400b80528053309c002802900a700545ef4029803a2ba408886f70686345c0148202809b1b8400e81070d12044437b8436803b03fc026801d184101360038c29002e2f7c5418ae9184e055460984c5187500760268ae9002e2f7c2968529024250141d1801d0ff613bc2788843183631c420a87751826098408e849e803b14b492e4017984e2ba41a18a8300de034c0688ae9002e014c61093ad0242007400381070d1209948728029869a2ec200ecb2100521bdc1a6801d1761014e45080530a02306a037cae9184e2a0c03792d5000e30849d6812116421bdc0888343040600745d8834d16ba00e40388e8b1d260acc26791b70005007657483430ea22a0c0eb89450236073c3d5801d0f3101be6138c290e8e2a0c57481d7020e1a2403788a125521404590819f183501be5748c2718424eb409088e5164200147a3911b0aca065426784f100f500566138ae906920052029d2d52552024a00bca8301a200e400b80070dee01da00bc689020e3b6200ac00f00fa306c00a8ae9002e2a0c0ee8c2718ae1fec44988430f3a1ffc3a9838b136a26e40588c1327a6047489c814324e651ac23c80530aea01bc0659441018a21b40a8876881632ba461384cd108e514c049cc2902e62c8203ec01515d2005c5ae8c27003601f425f84c5182614049f4853b0abe1c940d783e1252213ac27482f90836120c1e5807901f6)))) (q (q (ReplayFast.packedGroup 6 0x6688c800f0a5643e48888497001230444248120801b00640069121203e00947d8400d9f620efc00f85b323d6006431f866b001a01647d8801f1dae014409890ed186220148c585b3003241d412a8c8519a1003602980510032007c76b8f45009e00346c2907480a700647d8901f05ee449431f866b00b6014c0278d8480b73ec480f82f7224a18fc335801900a601666c2830f155a0d4c1bc801080a70144098801f0b6643b476b9075044e401a028d01f1f620bdc89293910c7d00b67d88019004b0104109401f88ca3ec400f90e305e2407a00fc0390c7e19ac0008bc7003e00941c4838306a602a41698684804b0d341d38e5505ba124c9ff401f809e07b400ec34d0421006680f8fb105e2438a006c59701860334068802d00a207bc6d8813121da0eb471d889517ce0d1c3a7880523163344100811b2702220444387e1018a4e74073807e8013019c02980610b92020403c87630012009400f805b003200741aa800d24160e1c16a916f02ca2912004c061001201640a4806680b3019c030800907d20fcc996801f004a0d544e0805880134cb400f80250012018421e84430a124d9c00e8067001a01a40408355091629147b8406980ce014e13f801c804b01a4029808303c6009400f8067001a482c03080810ec6002407f807d06f206041aa859902ba291424880ca81070094029808101061cb4030800901fe007c033800d2416032c18681110b864acc10c8927037e0902029c06704fe009200ec01d00cd009600280250d12014c012817881230324056406d81fe0854048809507ee01b204ac3f70c6618dc8704091842a019429a40898c6609641238088811b0d240ec4037803e00da041c01f0c71020600f93b280fb007c14a4065802e0fd40ba405f8466005a02bc0d9024901361768f328093031c00f804901fe004c08882350099012606380ff008e12fc024801f0be604843468749150e4aa417d8a668093031c00f80ff008e12fc090868d002a1334954846917de2f4461d8bf8808f05d400b4033a3e6011c01983c1101e202c3c2887b00923a7c808902108fe34fa024c01305e6068c03180810231011e80782f321dd005e0028017003e1b340248013008e0fb4007812100ae02fc3f281770241015e0028049008e003c1f683ef003e004c18982470bb5011e00b8005001e007c0908037817203742ef4017800a007c00985f3002e011c07f805703a2029400a81211846017c38393a9044200dc001842f0c260cd41318bc90b660dec7cd8bdc80bf007c02480ff0afe048202bca81002f005c023c005000e007c17e800e802f004c00280170e0e018a00bc01f0092001400a81d5000e12fc00985f3002e0c3426780cf0c1e028c23582d1068602ea00bc049097e17cc0ea8005003e0054197870b008e001c00b8a6714e2497421d841504e90126002801f001e0484007801f00260124041805705a21aac2c1805f0d9a02e43f4939b07b202ba02fc0130092015c00f800f05a21aac2c185b300ca005402f85f3000e180c17e83bb00fa0f640648f9b0c1e485202bc01f0b12335c33480a100ad020e032800f0e1610ac22f801f19ae004c2f982d1002a000c355805f0c2616cc0c18f9a809320d4032800f003e004c168801528121aac2c1805f00fa0bf4003944b0d9a1d9c05c83df2736012427c82ff240602f43488183113609ea03ec5b3003e005400985f30776300c3fc8f9b0f82184c0019375253e486c12d820704be2b048b4840c80bf299c2358bdc8093007c30693690399011e039800e807b007c66b403b9fa200ec7d74027a7520b1a00ec20d003e002c00e81408013019c2e78009031a0d62004c01f0c3a22340138009290e172430e803d148a20d463184770092036a01ec0270b9e17ec206400980120fa42128cd8801317242e780270072173c03e8008804f007c0138066801b17242e180470b9e0d643b181db0c3247248d482950c720e9c9d9835507e6017c50a812f09764b9c01e8181001a023202fc4cf06be0242023c00b07da173c1aa8c91099e173c1ac83550ec6172406981db00320b542e7835900f2235200ec5cf01060d641fc83f30012011c02f86390039017e1f980470b9e0fe400483ed0b86108c26680b100be025422140478b9e0fe41f980090b86011c3b0811523a20862023c3f3008e173c1fc800907da170c08a80b187e6072c10d40478b9e0fe41f980090b86011c05887270e52045410c821b1ab6035a058c5cf07f20fcc00491d1022a4b9a041c3f32842110ca1088a107da063c02386390105007602385a50b9e06140bd801d023e124c26d80d6812b00740bf403d887a13b404a80b10556068201dc28d001d00c601e8031007500d602e90748037006c01a40498036012206ec01b0509036e00d815681a7006c2df40cf803603ba064c01b095102fe00d82f4816f006c20440b1803619ba056c01b1535028600d89b2813b2bc42f4827281171994615408980ce2d7203cc7b306f61d6c012801f017e194a03ac76d02c20bdc076402580ce01e400385070866143400892b30b9e172401c802507da01d41aa84ae80eb133c3ad801b192204bc1cb826f096e20a41654025800e173c01c80790a0e10cc959875b00ea0d541ac801f276646a4245802480f3018400f801b0112472c03c8067001603a203cc04100cd) (ReplayFast.packedGroup 6 0x340008021026a4efc012800b05de1a243304025a0a200040279221070e0b040f18128804300140068001002d00761fb801480170014005401b897e011c0048005001a00042be905122de006c2e9801d1e0e007c3318139025a029450785f90089007e00481e8803b006c2e982f10cc60014006828305ca0bcc799803f0cc1006e000801f04920014006801b007200ac00b401b801215f4002800d0baa007c0208dfb01ca201c3b7801d0035007e3308005001a007c010800505060132010c01f000a009c805401f80120074330857d22de007c000802120a20094910802b0619009e330801905de508433140218afa45bc07b8d97101621ec0028dfb08020084086821f044e08fc32e92012015007e33080390f5e087c0438dfa803b0014008800c8037087c00f84fa80330024221400ba0160a0c799400980120014006800b0032003c00e8dfa8033161c02e400b80020014005800f0012414400d822100320fcc0148005001e00342fc83b900061b5200cc0190805006e002800d07d24e946fd82270c66016a005c009000a003401c83f707d60a6c10f8dfb001e002c00d86d7051600bc1419011004e3f8a017cf391e36009e8328c608037001411e8f3a80170014007800b05063ce478d82b718c1002e0078f0720220ab47f14009800a003c006801b0012002c1fa80891bf50026002800f0036174c828916f01d24e84110802707ee0dcc017813900120144331402f81d24e84110804901aa012a013d16f0ba60014006800101ee04ec00b401b8ba600140068001006619841fb83f301ee45bc09d86b300b1005e57680118bf200a2003c02f0036005a000c0050022040400080270022001c00080570cf60014007846b02464b543ae850d028900060088001000a04040188627008202ac383863f000e007c02b403185ce0bc4000900a8023001c0888011000a080c0188f7d05ca00047cf4031828200460038005002603040068031006e00447be810304f204ac7c9918106d61d7c04e40378026198a018c0130182198c0608005002600340208faf000e1b847be81fb03f209e47c9808f1f4600ec0534003a5520014003816728a61334007802d006200a45f189c9138a2a1c6158c17011a02141e693a9000500c60038aec805b010c01440178026017c002824704b200b40188017007a018a00bc013002e4a2c0758b0116ae2d144978aaa8063004c00b928b000a003c1238259145617ec9184019802600340078019203a007631980288033004c006800f00c218cc01b8019006207e402d8255003a19042be8209061e0a4200ec013001a18cc90880a7100e1b843b785430cfe1a2400e4061803202ac0b480010d1100de007803727220924009800d005218cc05540378026003c0308019006d018600a80611e0e3d1c17b8ef280c3003c0308037a03a00dc014406185060032004c00902410176004873880b700245ae4059801209c202bc0090ded0156004877280a7002413d404b80124942024c0091cbd01160048a0a808708bc54340158012003c6298015006e05a2019c063006604042f3403380921aac0218065001a00cc1f5804b06c60024007806b00da01140298a952416514c0a98c6500dd014e004800f00e20b42025c04300ca198c00480490086003c355804500d601b41f581b9084a012c54a8051a8a60442025c0b70cfa35bc1818557158101261fa80438066010c87082f32245010e004824704b22d74007803780e618cc00640338012003c80e807300660032016c24700f5009e00985e6803b00dc08185e72042009c009800d050600747a340278012179c009800d2042040c01390ef005a0fe476c83ed001e43ec02190770eda0a042a0835a8087002404b402d8bce004c8108103004e43bc21b911b005a3b6409b8e6d0cc205b40898290805b43bc1479077195620143b583f1223643ec0ce83932225009e01b84370206179c8108013005a010c7a3842908660124013804b20ed0076009816d05220dac00e404b87ee3b641f483f321f602d488d80550ad2444a013c009001e179c081824b0b4a02cc09983f300ee009c10b40498012003c1fb821f00ea0fcc37f80770241010e1419020806f448c2f38013006b0034004800f006718cc00a40298012005200dc3f318a601240048013001600142c1820507da00dc11080dd0dc21c2c00d865900661e0200cc01907ea314c14d87af07de004c00682830afa4f0479c80571e3500660098c530031007e319800e80330064124866080330034141801905e63cd200cc679001a00649e080f705063444006871904ba013c0788f370582017478d4019801a0a0c005866105e6344401293be801b003400c82492249006600c8ed7001a010c00f4019809600d487180290032071c80f800d007e06da025c06b003200d412c809316bd00fe027934c806b00a400c9121001a09248929051007e43b40c8804f01e200d4160403f801a0924892901f04ba037a014cc53001900960048c5320a2013c10882c119da0d34154401f9d1a064200cc019001a007c6298442803f50840064019801a5084004800f07d243e400683f32232012c2d9911d0032514c5fd802900e2461c1b284072222125c00a828718e62fba00cc009001e0fa400683f3003204842c380f307d20fcc0258099082a105c01f80911b0d)) (q (ReplayFast.packedGroup 3 0x3400084bf001610a400a801d0866003c1f480170052008c2fc852b005a1894612400b8022002c25f800918a6001487587af0ee20082008c00b000a00bc1de800918a605a43d784bf001a000400783fd002200b41ec808a8017001401a40098032508400485d30036001400680010cc600c400b8039026a03da004d051003e06cc0e08257053a0014004800d00020094005802f0cc20bbc0158662804b026c910876500a9007e002802f004e009400f8102804f174c002800d0036009c01c80318002005c01485f918560cdc1a48bb517c62c249458052805f00043444027804e007c331402ba8424b7a013c0f7000a) (q (ReplayFast.packedGroup 1 0xbc0318005001e002c0048329013e00340008017005217e43198631005a2a1c3908c25000630cc16d8b25183e305c0a58f5e80170024629802f000a) (ReplayFast.packedGroup 0 0x50002004c0178047000e179a000c009000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33668 : (runProg 6 (evenMask 217) (s33668,get4 s33668 0) p33668).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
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
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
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
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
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
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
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
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6169 := (m.poolC false [17, 18] [30] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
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
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h26 h42 h72 h76 h82 h86 h88 h90 h94 h100 h102 h104 h106 h124
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33668 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3619,(R Z7196 u82 82),(R u1 Z3 1)⟩,⟨Z940,(R (R Z4740 u72 72) u76 76),Z940,Z940⟩,⟨(R u100 Z1868 100),(R Z5826 u124 124),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u102 Z2782 102),Z6560,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u1 Z200 1),Z3828,Z7374,(R u1 Z200 1)⟩,⟨(R u22 Z1092 22),(R (R (R Z4885 u42 42) u72 72) u106 106),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨(R Z2108 u42 42),(R Z6036 u82 82),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u26 Z2980 26),Z6726,(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨Z459,(R Z4102 u76 76),(R Z7543 u88 88),Z459⟩,⟨Z1341,(R (R Z5066 u42 42) u106 106),Z1341,Z1341⟩,⟨(R u102 Z2376 102),(R Z6176 u82 82),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u94 Z3218 94),Z6900,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u94 Z705 94),Z4530,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),(R Z5462 u124 124),(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩,⟨(R u49 Z2551 49),Z6342,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3352,(R Z7043 u82 82),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3665,(R (R Z7214 u82 82) u88 88),(R u65 Z29 65)⟩,⟨Z971,(R Z4769 u72 72),Z971,Z971⟩,⟨Z1912,(R (R Z5847 u42 42) u106 106),Z1912,Z1912⟩,⟨(R u127 Z2846 127),Z6598,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u22 Z250 22),Z3874,(R Z7409 u88 88),(R u22 Z250 22)⟩,⟨(R Z1176 u88 88),(R (R Z4919 u76 76) u124 124),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2212,(R Z6076 u104 104),Z2212,Z2212⟩,⟨(R u127 Z3061 127),(R Z6751 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4170,(R Z7564 u88 88),(R u15 Z525 15)⟩,⟨Z1389,(R (R Z5175 u42 42) u106 106),Z1389,Z1389⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6206 u82 82) u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3242 63),Z6929,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4644 u124 124),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1629 u30 30),Z5600,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2622 113),(R (R Z6376 u88 88) u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3437,(R Z7083 u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3716,(R Z7255 u82 82),(R u65 Z62 65)⟩,⟨Z987,(R Z4808 u72 72),Z987,Z987⟩,⟨(R u102 Z1975 102),Z5882,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2882,(R Z6644 u104 104),Z2882,Z2882⟩⟩,⟨⟨(R Z349 u72 72),(R (R Z3976 u72 72) u76 76),(R Z7489 u88 88),(R Z349 u72 72)⟩,⟨(R u22 Z1197 22),(R Z4980 u76 76),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2248,Z6106,Z2248,Z2248⟩,⟨Z3096,Z6776,Z3096,Z3096⟩⟩,⟨⟨Z589,Z4252,(R Z7670 u104 104),Z589⟩,⟨(R u26 Z1409 26),(R (R Z5251 u42 42) u106 106),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R Z2505 u104 104),(R Z6231 u82 82),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3262 127),(R Z6955 u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4667 u42 42) u106 106) u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z5651,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R Z2673 u36 36),Z6410,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3528,Z7105,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3762,(R Z7292 u82 82),(R u65 Z127 65)⟩,⟨(R u22 Z1027 22),(R Z4846 u72 72),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R Z2028 u104 104),(R Z6002 u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2930 49),Z6695,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4034 u72 72),(R Z7509 u88 88),(R u1 Z411 1)⟩,⟨(R Z1286 u90 90),(R (R Z5034 u76 76) u124 124),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2330,Z6140,Z2330,Z2330⟩,⟨Z3177,(R Z6822 u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z657 79),Z4458,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1467,(R (R Z5297 u42 42) u106 106),Z1467,Z1467⟩,⟨(R u113 Z2533 113),Z6288,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3298 127),Z7008,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4709,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u100 Z1800 100),(R (R (R Z5736 u42 42) u106 106) u124 124),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2731 113),Z6472,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3575,Z7172,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3635,(R Z7201 u82 82),(R u1 Z9 1)⟩,⟨Z949,(R (R Z4747 u72 72) u76 76),Z949,Z949⟩,⟨Z1885,Z5834,Z1885,Z1885⟩,⟨(R u102 Z2793 102),Z6571,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u1 Z213 1),Z3832,Z7391,(R u1 Z213 1)⟩,⟨(R (R u22 Z1101 22) u30 30),(R Z4891 u72 72),(R (R u22 Z1101 22) u30 30),(R (R u22 Z1101 22) u30 30)⟩,⟨Z2128,Z6044,Z2128,Z2128⟩,⟨(R (R (R Z3014 u90 90) u106 106) u124 124),(R Z6731 u82 82),(R (R (R Z3014 u90 90) u106 106) u124 124),(R (R (R Z3014 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u26 Z476 26),(R Z4112 u76 76),(R (R Z7548 u88 88) u104 104),(R u26 Z476 26)⟩,⟨Z1363,(R Z5100 u124 124),Z1363,Z1363⟩,⟨(R u102 Z2383 102),(R Z6182 u82 82),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u94 Z3222 94),(R Z6904 u82 82),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨Z710,Z4544,Z710,Z710⟩,⟨(R u94 (R (R Z1552 u86 86) u90 90) 94),(R (R Z5488 u42 42) u106 106),(R u94 (R (R Z1552 u86 86) u90 90) 94),(R u94 (R (R Z1552 u86 86) u90 90) 94)⟩,⟨(R u113 Z2572 113),Z6347,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3392,(R Z7050 u82 82),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3680,(R (R Z7220 u82 82) u104 104),(R u65 Z34 65)⟩,⟨Z975,(R Z4776 u72 72),Z975,Z975⟩,⟨(R u102 Z1957 102),(R (R Z5851 u42 42) u106 106),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2852 127),Z6608,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u102 Z282 102),Z3879,Z7422,(R u102 Z282 102)⟩,⟨Z1181,(R Z4929 u76 76),Z1181,Z1181⟩,⟨Z2218,Z6088,Z2218,Z2218⟩,⟨Z3073,(R Z6756 u82 82),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z551 79),Z4186,Z7573,(R u79 Z551 79)⟩,⟨Z1394,(R Z5185 u124 124),Z1394,Z1394⟩,⟨Z2454,(R Z6212 u82 82),Z2454,Z2454⟩,⟨(R u127 Z3250 127),Z6934,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z736 15),(R (R Z4652 u42 42) u106 106),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u94 Z1645 94),(R (R Z5625 u42 42) u106 106),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u113 Z2633 113),(R Z6384 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3452,(R (R Z7088 u88 88) u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3727,(R Z7269 u82 82),(R u65 Z68 65)⟩,⟨Z1004,(R Z4812 u72 72),Z1004,Z1004⟩,⟨Z1980,Z5959,Z1980,Z1980⟩,⟨Z2886,Z6663,Z2886,Z2886⟩⟩,⟨⟨Z359,(R Z3998 u72 72),(R Z7496 u88 88),Z359⟩,⟨Z1202,(R Z4988 u76 76),Z1202,Z1202⟩,⟨(R (R Z2263 u36 36) u42 42),Z6112,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u63 Z3128 63),(R Z6793 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4344 u42 42) u106 106),Z7681,(R u15 Z621 15)⟩,⟨Z1413,Z5265,Z1413,Z1413⟩,⟨(R u49 Z2516 49),Z6242,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3266 63),Z6969,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4671 u42 42) u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R (R Z5689 u42 42) u106 106),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u100 Z2685 100),(R Z6424 u104 104),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3536,Z7117,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z139,Z3773,(R Z7308 u88 88),Z139⟩,⟨(R Z1071 u86 86),(R Z4855 u72 72),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2040,Z6016,Z2040,Z2040⟩,⟨(R u113 Z2946 113),Z6703,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4044 u72 72) u124 124),(R Z7526 u88 88),(R u1 Z424 1)⟩,⟨(R u26 Z1292 26),(R (R (R Z5039 u42 42) u76 76) u106 106),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2344,Z6156,Z2344,Z2344⟩,⟨(R Z3200 u30 30),(R Z6864 u104 104),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z680,Z4468,Z680,Z680⟩,⟨(R Z1471 u30 30),(R Z5310 u124 124),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2537 113),(R Z6296 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3317,(R Z7020 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R Z4714 u124 124),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨(R u100 Z1847 100),Z5747,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2739 113),Z6488,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3589,(R Z7178 u82 82),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,(R (R Z7206 u82 82) u88 88),(R u65 Z21 65)⟩,⟨Z960,(R Z4751 u72 72),Z960,Z960⟩,⟨(R Z1894 u38 38),(R (R Z5839 u42 42) u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2814 63),Z6580,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z227 65),Z3859,(R Z7399 u88 88),(R u65 Z227 65)⟩,⟨Z1141,(R (R Z4896 u72 72) u124 124),Z1141,Z1141⟩,⟨(R Z2134 u106 106),Z6050,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3018,Z6738,Z3018,Z3018⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),Z4124,(R Z7555 u88 88),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z1370,(R (R Z5141 u42 42) u106 106),Z1370,Z1370⟩,⟨Z2390,(R Z6195 u82 82),Z2390,Z2390⟩,⟨(R u63 Z3233 63),(R (R Z6910 u82 82) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z715,(R (R Z4624 u42 42) u106 106),Z715,Z715⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5492 u42 42) u106 106) u124 124),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2594,(R Z6362 u88 88),Z2594,Z2594⟩,⟨Z3397,Z7067,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3689,(R Z7228 u82 82),(R u1 Z38 1)⟩,⟨Z979,(R Z4780 u72 72),Z979,Z979⟩,⟨(R u102 Z1967 102),(R Z5855 u124 124),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2862,Z6620,Z2862,Z2862⟩⟩,⟨⟨(R u15 Z308 15),Z3883,Z7433,(R u15 Z308 15)⟩,⟨(R u22 Z1186 22),(R Z4933 u76 76),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2229,Z6095,Z2229,Z2229⟩,⟨Z3086,(R Z6760 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4228 u42 42) u106 106),Z7611,(R Z562 u76 76)⟩,⟨(R u26 Z1398 26),(R (R Z5215 u42 42) u106 106),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2476,(R Z6220 u82 82),Z2476,Z2476⟩,⟨(R u127 Z3254 127),Z6945,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4658 u42 42) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5635 u42 42) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2645,(R Z6393 u88 88),Z2645,Z2645⟩,⟨Z3458,(R Z7093 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3739,(R (R Z7276 u82 82) u104 104),(R u1 Z91 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R (R Z4831 u42 42) u72 72) u106 106),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2003,Z5968,Z2003,Z2003⟩,⟨(R (R Z2908 u88 88) u104 104),Z6672,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨Z366,(R Z4008 u72 72),(R Z7500 u88 88),Z366⟩,⟨(R u26 Z1239 26),(R (R (R Z5005 u42 42) u76 76) u106 106),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2295,Z6118,Z2295,Z2295⟩,⟨(R u127 Z3153 127),(R Z6801 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z633 15),Z4426,Z7790,(R u15 Z633 15)⟩,⟨(R (R Z1442 u90 90) u124 124),Z5288,(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨(R u113 Z2525 113),Z6260,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3270 63),Z6977,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4680,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1786 u36 36),(R (R Z5725 u42 42) u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2695 u124 124),Z6438,(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3543,(R Z7155 u104 104),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z158,Z3795,(R Z7315 u88 88),Z158⟩,⟨(R u22 Z1077 22),(R (R (R Z4876 u42 42) u72 72) u106 106),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6023,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u113 Z2955 113),Z6708,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4070 u76 76),(R (R Z7532 u88 88) u104 104),(R u65 Z440 65)⟩,⟨(R u26 Z1302 26),(R Z5043 u76 76),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2351,Z6163,Z2351,Z2351⟩,⟨(R u94 Z3210 94),(R Z6884 u82 82),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z693,(R (R Z4488 u42 42) u106 106),Z693,Z693⟩,⟨(R u94 Z1481 94),Z5440,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2541,Z6314,Z2541,Z2541⟩,⟨Z3321,Z7029,Z3321,Z3321⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4722 u124 124),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1854 100),(R (R Z5818 u42 42) u106 106),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2750,Z6536,Z2750,Z2750⟩,⟨Z3595,(R Z7184 u82 82),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3649,(R (R Z7210 u82 82) u88 88),(R u65 Z25 65)⟩,⟨Z966,(R (R (R Z4761 u42 42) u72 72) u106 106),Z966,Z966⟩,⟨(R u102 Z1901 102),(R (R Z5843 u42 42) u106 106),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2834 127),Z6591,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3864,(R (R Z7404 u88 88) u104 104),(R u65 Z238 65)⟩,⟨Z1167,(R (R Z4901 u72 72) u124 124),Z1167,Z1167⟩,⟨Z2192,Z6064,Z2192,Z2192⟩,⟨(R u63 Z3036 63),Z6747,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z512,Z4158,(R Z7559 u88 88),Z512⟩,⟨Z1381,(R Z5170 u124 124),Z1381,Z1381⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6200 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3237 63),(R Z6916 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4636,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5503,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2608 49),(R Z6371 u88 88),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3432,Z7077,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3694,(R Z7235 u82 82),(R u1 Z42 1)⟩,⟨Z983,(R Z4800 u72 72),Z983,Z983⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z5864 u124 124),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2876,Z6628,Z2876,Z2876⟩⟩,⟨⟨(R u79 Z341 79),(R Z3895 u72 72),Z7479,(R u79 Z341 79)⟩,⟨(R u22 Z1193 22),(R Z4955 u76 76),(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2238,Z6100,Z2238,Z2238⟩,⟨Z3092,(R Z6765 u88 88),Z3092,Z3092⟩⟩,⟨⟨Z581,Z4242,Z7632,Z581⟩,⟨(R u26 Z1405 26),Z5221,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R Z2501 u104 104),(R Z6226 u82 82),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3258 127),(R Z6950 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4663 u42 42) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5643,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2668 u36 36),(R Z6398 u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3465,Z7098,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3758,(R Z7285 u82 82),(R u65 Z116 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z4836 u72 72) u124 124),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2022,Z5996,Z2022,Z2022⟩,⟨Z2912,Z6684,Z2912,Z2912⟩⟩,⟨⟨Z377,(R (R (R Z4024 u42 42) u72 72) u106 106),(R (R Z7505 u88 88) u104 104),Z377⟩,⟨Z1280,(R (R (R Z5029 u42 42) u76 76) u106 106),Z1280,Z1280⟩,⟨Z2304,Z6131,Z2304,Z2304⟩,⟨(R u127 Z3164 127),(R Z6805 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4444 u42 42) u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R Z5293 u42 42) u106 106),(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨(R u113 Z2529 113),Z6276,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3274 63),Z6996,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z764 15),Z4696,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u100 Z1796 100),(R (R Z5732 u42 42) u106 106),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2712 49),Z6448,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3564,Z7165,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3814,Z7331,(R u100 Z183 100)⟩,⟨(R u22 Z1083 22),(R (R Z4881 u72 72) u124 124),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2096,Z6031,Z2096,Z2096⟩,⟨Z2965,(R Z6714 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z449 65),(R Z4092 u76 76),(R Z7537 u88 88),(R u65 Z449 65)⟩,⟨(R (R u26 Z1309 26) u30 30),(R Z5051 u76 76),(R (R u26 Z1309 26) u30 30),(R (R u26 Z1309 26) u30 30)⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6169 u82 82),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3214,(R Z6894 u104 104),Z3214,Z3214⟩⟩,⟨⟨(R Z697 u30 30),(R Z4506 u124 124),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u94 Z1529 94),Z5451,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u49 Z2545 49),Z6332,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3326,(R Z7037 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u26 (R u22 Z875 22) 26),(R (R Z4733 u72 72) u76 76),(R u26 (R u22 Z875 22) 26),(R u26 (R u22 Z875 22) 26)⟩,⟨(R u100 Z1864 100),(R (R Z5822 u42 42) u106 106),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u22 Z2768 22),Z6555,(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3615,(R (R Z7188 u82 82) u88 88),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3620,(R Z7197 u82 82),(R u1 Z4 1)⟩,⟨Z941,(R (R Z4743 u72 72) u76 76),Z941,Z941⟩,⟨(R (R u100 Z1869 100) u104 104),Z5829,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨(R u102 Z2787 102),Z6563,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u1 Z201 1),Z3829,(R Z7378 u104 104),(R u1 Z201 1)⟩,⟨(R u22 Z1095 22),(R (R (R Z4886 u42 42) u72 72) u106 106),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2121,Z6038,Z2121,Z2121⟩,⟨(R Z2986 u42 42),Z6727,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u26 Z465 26),(R Z4106 u76 76),(R Z7545 u88 88),(R u26 Z465 26)⟩,⟨Z1355,Z5070,Z1355,Z1355⟩,⟨Z2377,(R (R Z6178 u82 82) u88 88),Z2377,Z2377⟩,⟨(R u94 Z3219 94),(R Z6901 u82 82),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u94 Z707 94),Z4534,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),(R (R Z5481 u42 42) u106 106),(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,⟨(R u113 Z2568 113),Z6343,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3357,(R Z7044 u82 82),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3666,(R Z7215 u82 82),(R u65 Z30 65)⟩,⟨Z972,(R Z4771 u72 72),Z972,Z972⟩,⟨Z1923,(R (R (R Z5848 u42 42) u106 106) u124 124),Z1923,Z1923⟩,⟨(R u127 Z2847 127),Z6599,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u22 Z259 22),Z3875,(R Z7410 u88 88),(R u22 Z259 22)⟩,⟨(R Z1177 u88 88),(R Z4922 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2214,Z6079,Z2214,Z2214⟩,⟨(R u127 Z3062 127),(R Z6752 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4174,(R Z7565 u88 88),(R u15 Z530 15)⟩,⟨Z1390,(R (R (R Z5176 u42 42) u106 106) u124 124),Z1390,Z1390⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6208 u82 82) u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3247 63),Z6930,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4646,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1630 u30 30),Z5604,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u113 Z2623 113),(R Z6379 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3439,(R Z7085 u88 88),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3719,(R Z7256 u82 82),(R u65 Z63 65)⟩,⟨Z988,(R Z4809 u72 72),Z988,Z988⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z5898 u88 88),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨Z2883,(R Z6648 u104 104),Z2883,Z2883⟩⟩,⟨⟨Z354,(R Z3978 u72 72),(R Z7491 u88 88),Z354⟩,⟨(R u22 Z1198 22),(R Z4983 u76 76),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2249,Z6108,Z2249,Z2249⟩,⟨Z3097,(R Z6779 u88 88),Z3097,Z3097⟩⟩,⟨⟨Z590,(R (R Z4341 u42 42) u106 106),(R Z7671 u104 104),Z590⟩,⟨(R u26 Z1410 26),(R Z5256 u124 124),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u49 Z2509 49),(R Z6232 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3263 127),(R Z6956 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z4668 u42 42) u106 106) u124 124),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5656 u42 42) u106 106),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u100 Z2679 100),Z6412,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3530,(R Z7111 u104 104),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3763,(R Z7293 u88 88),(R u65 Z128 65)⟩,⟨Z1063,(R (R Z4847 u72 72) u124 124),Z1063,Z1063⟩,⟨Z2029,Z6007,Z2029,Z2029⟩,⟨(R u49 Z2932 49),Z6696,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4038 u72 72),(R Z7510 u88 88),(R u1 Z415 1)⟩,⟨Z1287,(R (R (R Z5036 u42 42) u76 76) u106 106),Z1287,Z1287⟩,⟨Z2338,(R Z6144 u104 104),Z2338,Z2338⟩,⟨Z3182,Z6826,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z659 79),Z4460,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1468 u30 30),Z5300,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2534 113),Z6290,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3299 127),Z7015,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z787 79),Z4710,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1808,(R (R Z5737 u42 42) u106 106),Z1808,Z1808⟩,⟨(R u113 Z2732 113),Z6476,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3577,(R (R Z7174 u82 82) u88 88),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3637,(R (R Z7202 u82 82) u88 88),(R u1 Z18 1)⟩,⟨Z950,(R (R Z4748 u72 72) u76 76),Z950,Z950⟩,⟨Z1886,(R Z5835 u124 124),Z1886,Z1886⟩,⟨(R u102 Z2796 102),Z6572,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u65 Z221 65),Z3847,Z7392,(R u65 Z221 65)⟩,⟨Z1129,(R (R Z4892 u72 72) u124 124),Z1129,Z1129⟩,⟨(R Z2130 u106 106),(R Z6046 u88 88),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R (R (R Z3015 u90 90) u106 106) u124 124),(R Z6734 u88 88),(R (R (R Z3015 u90 90) u106 106) u124 124),(R (R (R Z3015 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z4114 u76 76) u124 124),(R (R Z7549 u88 88) u104 104),(R Z481 u42 42)⟩,⟨Z1364,(R (R Z5120 u42 42) u106 106),Z1364,Z1364⟩,⟨Z2384,(R Z6184 u82 82),Z2384,Z2384⟩,⟨(R u94 Z3223 94),(R Z6905 u82 82),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u94 Z711 94),(R Z4546 u124 124),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5489 u42 42) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2573 113),Z6348,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3393,(R Z7051 u82 82),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z35,Z3684,(R Z7222 u82 82),Z35⟩,⟨Z976,(R (R (R Z4777 u42 42) u72 72) u106 106),Z976,Z976⟩,⟨(R u102 Z1958 102),(R (R (R Z5852 u42 42) u106 106) u124 124),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2855,Z6612,Z2855,Z2855⟩⟩,⟨⟨(R u102 Z291 102),Z3880,Z7429,(R u102 Z291 102)⟩,⟨(R u22 Z1183 22),(R (R (R Z4930 u42 42) u76 76) u106 106),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2223,Z6090,Z2223,Z2223⟩,⟨Z3080,(R (R Z6757 u82 82) u104 104),Z3080,Z3080⟩⟩,⟨⟨(R u79 Z555 79),Z4208,Z7577,(R u79 Z555 79)⟩,⟨(R u26 Z1395 26),Z5187,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2465,(R Z6215 u82 82),Z2465,Z2465⟩,⟨(R u127 Z3251 127),(R Z6939 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4654 u42 42) u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1657 u88 88),Z5629,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2634 113),(R Z6387 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3454,(R Z7090 u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3729,(R Z7271 u82 82),(R u65 Z70 65)⟩,⟨Z1005,(R Z4826 u72 72),Z1005,Z1005⟩,⟨Z1981,Z5960,Z1981,Z1981⟩,⟨Z2896,Z6664,Z2896,Z2896⟩⟩,⟨⟨Z360,(R Z4000 u72 72),(R Z7497 u88 88),Z360⟩,⟨Z1207,(R (R Z4989 u76 76) u124 124),Z1207,Z1207⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z6114 u88 88),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R u63 Z3140 63),(R Z6794 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4352,Z7685,(R u15 Z622 15)⟩,⟨Z1414,(R Z5266 u124 124),Z1414,Z1414⟩,⟨(R u49 Z2517 49),Z6244,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3267 63),Z6972,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4672 u42 42) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 (R u100 Z1751 100) 102),(R (R (R Z5691 u42 42) u106 106) u124 124),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨Z2686,Z6428,Z2686,Z2686⟩,⟨Z3538,Z7136,Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z141,Z3774,(R Z7311 u88 88),Z141⟩,⟨(R Z1072 u86 86),(R Z4856 u72 72),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2050,Z6019,Z2050,Z2050⟩,⟨(R u113 Z2947 113),Z6704,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4046 u72 72),(R Z7528 u88 88),(R u1 Z426 1)⟩,⟨(R u26 Z1296 26),(R (R (R (R Z5040 u42 42) u76 76) u106 106) u124 124),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2345,Z6159,Z2345,Z2345⟩,⟨(R Z3201 u30 30),(R Z6865 u104 104),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z686,Z4470,Z686,Z686⟩,⟨(R u94 Z1478 94),Z5311,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2538 113),Z6298,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3318,(R Z7021 u104 104),Z3318,Z3318⟩⟩,⟨⟨Z811,(R Z4716 u124 124),Z811,Z811⟩,⟨(R u100 Z1848 100),(R Z5748 u124 124),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2743 113),Z6490,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3591,(R Z7180 u82 82),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,(R (R Z7207 u82 82) u88 88),(R u65 Z22 65)⟩,⟨Z961,(R Z4753 u72 72),Z961,Z961⟩,⟨(R Z1896 u38 38),(R (R Z5840 u42 42) u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2815 63),Z6584,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3860,(R Z7401 u88 88),(R u65 Z232 65)⟩,⟨Z1150,(R Z4898 u72 72),Z1150,Z1150⟩,⟨Z2135,Z6052,Z2135,Z2135⟩,⟨(R u63 Z3023 63),Z6743,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),Z4140,(R Z7556 u88 88),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1371,(R (R Z5165 u42 42) u106 106),Z1371,Z1371⟩,⟨(R u102 Z2394 102),(R Z6196 u82 82),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3234 63),(R Z6912 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u94 Z716 94),Z4630,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5493 u42 42) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2596 49),(R Z6363 u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3399,(R Z7068 u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3690,(R Z7229 u82 82),(R u1 Z39 1)⟩,⟨Z980,(R Z4781 u72 72),Z980,Z980⟩,⟨(R u102 Z1968 102),Z5857,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2871,Z6623,Z2871,Z2871⟩⟩,⟨⟨(R u15 Z309 15),Z3884,Z7451,(R u15 Z309 15)⟩,⟨Z1188,(R Z4934 u76 76),Z1188,Z1188⟩,⟨Z2235,Z6096,Z2235,Z2235⟩,⟨Z3087,(R Z6761 u82 82),Z3087,Z3087⟩⟩,⟨⟨Z569,Z4236,(R Z7617 u104 104),Z569⟩,⟨Z1400,Z5218,Z1400,Z1400⟩,⟨Z2477,(R Z6222 u82 82),Z2477,Z2477⟩,⟨(R u127 Z3255 127),(R Z6946 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4660 u42 42) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5636 u42 42) u106 106) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2647,(R Z6394 u88 88),Z2647,Z2647⟩,⟨Z3460,(R Z7094 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3742,(R (R Z7277 u82 82) u104 104),(R u1 Z92 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4832 u72 72),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2015,Z5970,Z2015,Z2015⟩,⟨(R (R Z2909 u88 88) u104 104),Z6676,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z369,(R Z4018 u72 72),(R Z7502 u88 88),Z369⟩,⟨Z1273,(R Z5008 u76 76),Z1273,Z1273⟩,⟨Z2300,Z6120,Z2300,Z2300⟩,⟨(R u127 Z3154 127),(R Z6802 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4438,Z7796,(R u15 Z634 15)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),Z5289,(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R u113 Z2526 113),Z6264,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3271 63),Z6979,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4682,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1787 u36 36),Z5728,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2700,Z6440,Z2700,Z2700⟩,⟨Z3545,(R Z7156 u104 104),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3799,(R Z7317 u88 88),(R Z164 u36 36)⟩,⟨(R u22 Z1079 22),(R Z4878 u72 72),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨(R (R Z2056 u36 36) u38 38),Z6026,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u113 Z2956 113),Z6711,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4074 u76 76),(R Z7533 u88 88),(R u65 Z441 65)⟩,⟨(R u26 Z1303 26),(R Z5044 u76 76),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2352,Z6164,Z2352,Z2352⟩,⟨Z3211,(R Z6887 u88 88),Z3211,Z3211⟩⟩,⟨⟨(R Z694 u30 30),Z4498,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u94 Z1482 94),(R Z5441 u124 124),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2542 49),Z6316,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3323,Z7030,Z3323,Z3323⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4724 u124 124),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u100 Z1858 100),(R (R Z5819 u42 42) u106 106),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2753,Z6539,Z2753,Z2753⟩,⟨Z3596,(R Z7185 u82 82),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3651,(R (R Z7211 u82 82) u88 88),(R u65 Z26 65)⟩,⟨Z967,(R Z4764 u72 72),Z967,Z967⟩,⟨(R u102 Z1905 102),(R (R Z5844 u42 42) u106 106),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2837 127),Z6592,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3866,(R Z7406 u88 88),(R u65 Z239 65)⟩,⟨Z1168,(R Z4902 u72 72),Z1168,Z1168⟩,⟨Z2197,Z6068,Z2197,Z2197⟩,⟨(R u63 Z3037 63),(R Z6748 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4160,(R Z7560 u88 88),(R u15 Z518 15)⟩,⟨Z1382,(R (R Z5172 u42 42) u106 106),Z1382,Z1382⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6202 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3238 63),(R Z6918 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4638,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1606,(R Z5506 u124 124),Z1606,Z1606⟩,⟨(R u49 Z2609 49),(R Z6372 u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3433,Z7080,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3697,(R Z7236 u82 82),(R u1 Z43 1)⟩,⟨Z984,(R Z4801 u72 72),Z984,Z984⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z5869 u124 124),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2878,(R Z6632 u104 104),Z2878,Z2878⟩⟩,⟨⟨(R u79 Z343 79),Z3907,Z7481,(R u79 Z343 79)⟩,⟨(R u22 Z1194 22),(R (R (R Z4959 u42 42) u76 76) u106 106),(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2240,(R Z6102 u82 82),Z2240,Z2240⟩,⟨Z3093,Z6766,Z3093,Z3093⟩⟩,⟨⟨Z585,(R Z4246 u124 124),Z7650,Z585⟩,⟨(R u26 Z1406 26),Z5236,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R Z2502 u104 104),(R Z6227 u82 82),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3259 127),(R Z6951 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4664 u42 42) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5647,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2670 u36 36),(R Z6399 u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3498,(R Z7100 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3759,(R Z7286 u82 82),(R u65 Z117 65)⟩,⟨Z1023,(R Z4837 u72 72),Z1023,Z1023⟩,⟨(R Z2024 u104 104),Z5998,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2920 49),Z6688,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z378,(R Z4026 u72 72),(R Z7506 u88 88),Z378⟩,⟨(R Z1282 u90 90),(R Z5030 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2314,Z6132,Z2314,Z2314⟩,⟨(R u127 Z3165 127),Z6806,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4446,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1447,(R (R Z5294 u42 42) u106 106),Z1447,Z1447⟩,⟨(R u113 Z2530 113),Z6280,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3292 127),Z6999,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z765 15),Z4698,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u100 Z1797 100),(R (R Z5733 u42 42) u106 106),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2717 49),Z6456,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3566,Z7166,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3823,Z7338,(R (R Z188 u72 72) u76 76)⟩,⟨(R u22 Z1086 22),(R Z4882 u72 72),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2102,Z6032,Z2102,Z2102⟩,⟨(R u26 Z2969 26),Z6716,(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4094 u42 42) u76 76) u106 106),(R Z7538 u88 88),(R u65 Z450 65)⟩,⟨(R (R u26 Z1310 26) u30 30),(R (R Z5052 u76 76) u124 124),(R (R u26 Z1310 26) u30 30),(R (R u26 Z1310 26) u30 30)⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z6170 u82 82),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3215,Z6896,Z3215,Z3215⟩⟩,⟨⟨Z702,Z4522,Z702,Z702⟩,⟨(R u94 Z1530 94),(R (R Z5457 u42 42) u106 106),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u49 Z2547 49),Z6336,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3327,(R Z7038 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u26 (R u22 Z881 22) 26),(R (R Z4734 u72 72) u76 76),(R u26 (R u22 Z881 22) 26),(R u26 (R u22 Z881 22) 26)⟩,⟨(R (R u100 Z1865 100) u104 104),Z5823,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R u22 Z2771 22),Z6556,(R u22 Z2771 22),(R u22 Z2771 22)⟩,⟨Z3616,(R Z7189 u82 82),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3632,(R Z7199 u82 82),(R u1 Z6 1)⟩,⟨Z943,(R (R (R (R Z4744 u42 42) u72 72) u76 76) u106 106),Z943,Z943⟩,⟨(R (R u100 Z1870 100) u104 104),Z5832,(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨Z2790,Z6566,Z2790,Z2790⟩⟩,⟨⟨(R u1 Z211 1),Z3830,(R Z7380 u104 104),(R u1 Z211 1)⟩,⟨(R (R u22 Z1098 22) u30 30),(R (R (R (R Z4887 u42 42) u72 72) u106 106) u124 124),(R (R u22 Z1098 22) u30 30),(R (R u22 Z1098 22) u30 30)⟩,⟨Z2122,Z6040,Z2122,Z2122⟩,⟨(R (R Z3012 u106 106) u124 124),Z6729,(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4108 u76 76),(R (R Z7546 u88 88) u104 104),(R u26 Z471 26)⟩,⟨Z1356,(R (R Z5095 u42 42) u106 106),Z1356,Z1356⟩,⟨Z2378,(R (R Z6179 u82 82) u88 88),Z2378,Z2378⟩,⟨Z3220,(R Z6902 u82 82),Z3220,Z3220⟩⟩,⟨⟨Z708,Z4538,Z708,Z708⟩,⟨(R u94 (R Z1550 u86 86) 94),Z5483,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u113 Z2569 113),Z6344,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3359,(R (R Z7046 u82 82) u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3668,(R Z7217 u82 82),(R u65 Z31 65)⟩,⟨Z973,(R Z4772 u72 72),Z973,Z973⟩,⟨(R u102 Z1955 102),(R (R Z5849 u42 42) u106 106),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z2849 127),Z6600,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u22 Z261 22),Z3876,(R Z7416 u104 104),(R u22 Z261 22)⟩,⟨(R Z1179 u88 88),(R Z4924 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2215,Z6080,Z2215,Z2215⟩,⟨(R u127 Z3063 127),(R Z6754 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4176,(R Z7566 u88 88),(R u15 Z531 15)⟩,⟨Z1392,(R (R Z5177 u42 42) u106 106),Z1392,Z1392⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6210 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3248 127),(R Z6932 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4648,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1631,Z5605,Z1631,Z1631⟩,⟨(R u113 Z2624 113),(R Z6380 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3445,(R Z7086 u88 88),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3722,(R Z7263 u82 82),(R u65 Z65 65)⟩,⟨Z989,(R Z4810 u72 72),Z989,Z989⟩,⟨Z1977,Z5942,Z1977,Z1977⟩,⟨Z2884,Z6656,Z2884,Z2884⟩⟩,⟨⟨Z356,(R Z3982 u72 72),(R Z7492 u88 88),Z356⟩,⟨Z1199,(R (R (R Z4984 u42 42) u76 76) u106 106),Z1199,Z1199⟩,⟨Z2252,Z6110,Z2252,Z2252⟩,⟨Z3124,Z6788,Z3124,Z3124⟩⟩,⟨⟨Z591,(R (R Z4342 u42 42) u106 106),(R Z7672 u104 104),Z591⟩,⟨Z1411,(R (R Z5261 u42 42) u106 106),Z1411,Z1411⟩,⟨(R u49 Z2514 49),Z6236,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3264,(R Z6957 u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4669 u42 42) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5680 u42 42) u106 106),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2680,Z6416,Z2680,Z2680⟩,⟨Z3531,Z7113,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3764,Z7305,(R u65 Z129 65)⟩,⟨Z1064,(R Z4851 u72 72),Z1064,Z1064⟩,⟨Z2038,Z6008,Z2038,Z2038⟩,⟨(R u113 Z2940 113),Z6700,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4040 u72 72),(R Z7511 u88 88),(R u1 Z421 1)⟩,⟨(R u26 Z1290 26),(R (R (R Z5037 u42 42) u76 76) u106 106),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2342,Z6148,Z2342,Z2342⟩,⟨Z3194,Z6827,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z660 79),(R Z4462 u124 124),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1469 u30 30),Z5304,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2535 113),Z6292,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3300 127),(R Z7017 u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4711,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1817,Z5738,Z1817,Z1817⟩,⟨(R u113 Z2733 113),Z6480,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3578,(R Z7175 u82 82),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3639,(R (R Z7203 u82 82) u88 88),(R u65 Z19 65)⟩,⟨Z951,(R (R (R Z4749 u72 72) u76 76) u124 124),Z951,Z951⟩,⟨(R Z1892 u38 38),Z5836,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2801 u86 86),(R Z6576 u104 104),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u65 Z225 65),Z3854,Z7397,(R u65 Z225 65)⟩,⟨Z1130,(R Z4894 u72 72),Z1130,Z1130⟩,⟨(R Z2131 u106 106),(R Z6047 u88 88),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z3016 u90 90) u106 106),Z6735,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4116 u76 76) u124 124),(R (R Z7550 u88 88) u104 104),(R (R Z506 u76 76) u90 90)⟩,⟨Z1366,Z5124,Z1366,Z1366⟩,⟨(R u102 Z2388 102),(R Z6186 u82 82),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3224,(R Z6907 u82 82),Z3224,Z3224⟩⟩,⟨⟨(R u94 Z713 94),Z4550,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5490 u42 42) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2575 113),(R Z6350 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3394,(R Z7052 u82 82),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3686,(R Z7224 u82 82),(R u1 Z36 1)⟩,⟨Z977,(R Z4778 u72 72),Z977,Z977⟩,⟨(R u102 Z1959 102),Z5853,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2859,Z6616,Z2859,Z2859⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z3881,Z7431,(R (R Z294 u72 72) u86 86)⟩,⟨(R u22 Z1184 22),(R Z4931 u76 76),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2224,Z6092,Z2224,Z2224⟩,⟨Z3082,(R Z6758 u82 82),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z556 79),Z4222,Z7596,(R u79 Z556 79)⟩,⟨(R u26 Z1396 26),(R Z5190 u124 124),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2471,(R Z6216 u82 82),Z2471,Z2471⟩,⟨(R u127 Z3252 127),Z6941,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4656 u42 42) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5630 u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2635 113),(R Z6388 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3455,(R Z7091 u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3733,(R (R Z7273 u82 82) u104 104),(R Z87 u82 82)⟩,⟨Z1006,(R Z4827 u72 72),Z1006,Z1006⟩,⟨Z2001,(R Z5962 u82 82),Z2001,Z2001⟩,⟨(R Z2906 u104 104),Z6667,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z364,(R Z4002 u72 72),(R Z7498 u88 88),Z364⟩,⟨Z1235,(R (R (R Z4995 u42 42) u76 76) u106 106),Z1235,Z1235⟩,⟨(R u100 Z2273 100),(R Z6115 u88 88),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u127 Z3151 127),(R Z6796 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4356,(R Z7749 u104 104),(R u15 Z630 15)⟩,⟨Z1425,Z5267,Z1425,Z1425⟩,⟨(R u49 Z2520 49),Z6248,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3268 63),Z6973,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z758,Z4676,Z758,Z758⟩,⟨Z1765,Z5702,Z1765,Z1765⟩,⟨(R u100 Z2689 100),Z6432,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3540,Z7144,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z146,Z3793,(R (R Z7313 u88 88) u104 104),Z146⟩,⟨(R Z1074 u86 86),(R (R Z4857 u72 72) u124 124),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R Z2051 u36 36) u38 38),Z6020,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u113 Z2952 113),Z6706,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4052 u76 76),(R Z7529 u88 88),(R u65 Z434 65)⟩,⟨(R u26 Z1297 26),(R (R (R Z5041 u42 42) u76 76) u106 106),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2347,Z6160,Z2347,Z2347⟩,⟨(R Z3203 u30 30),Z6876,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z689,Z4482,Z689,Z689⟩,⟨(R u94 Z1479 94),(R (R Z5436 u42 42) u106 106),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2539 113),Z6302,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3319,Z7027,Z3319,Z3319⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4718,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u100 Z1852 100),(R Z5750 u124 124),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u113 Z2744 113),Z6492,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3593,(R (R Z7181 u82 82) u104 104),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3645,(R (R (R Z7208 u82 82) u88 88) u104 104),(R u65 Z23 65)⟩,⟨Z964,(R Z4755 u72 72),Z964,Z964⟩,⟨(R u102 Z1899 102),(R (R (R Z5841 u42 42) u106 106) u124 124),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z2821 63),Z6587,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u65 Z233 65),Z3861,(R Z7402 u88 88),(R u65 Z233 65)⟩,⟨Z1153,(R (R Z4899 u72 72) u124 124),Z1153,Z1153⟩,⟨Z2189,Z6056,Z2189,Z2189⟩,⟨(R u63 Z3024 63),Z6744,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4142,(R Z7557 u88 88),(R (R Z510 u90 90) u106 106)⟩,⟨Z1375,Z5168,Z1375,Z1375⟩,⟨(R Z2397 u106 106),(R Z6198 u82 82),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3235 63),(R Z6914 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u94 Z717 94),Z4632,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5496,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2597 49),(R Z6367 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3412,Z7069,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3691,(R (R Z7231 u82 82) u104 104),(R u1 Z40 1)⟩,⟨Z981,(R (R Z4782 u72 72) u124 124),Z981,Z981⟩,⟨(R u102 Z1969 102),Z5859,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2872,Z6624,Z2872,Z2872⟩⟩,⟨⟨(R u15 Z320 15),Z3885,Z7459,(R u15 Z320 15)⟩,⟨Z1190,(R (R Z4935 u76 76) u124 124),Z1190,Z1190⟩,⟨Z2236,Z6098,Z2236,Z2236⟩,⟨Z3088,(R Z6762 u82 82),Z3088,Z3088⟩⟩,⟨⟨Z579,Z4238,Z7626,Z579⟩,⟨Z1401,Z5219,Z1401,Z1401⟩,⟨Z2478,(R Z6223 u82 82),Z2478,Z2478⟩,⟨(R u127 Z3256 127),(R Z6947 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4661 u42 42) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5637 u42 42) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2652,(R Z6395 u88 88),Z2652,Z2652⟩,⟨Z3463,Z7095,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3746,(R Z7283 u82 82),(R u1 Z104 1)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4834 u72 72),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2016,Z5982,Z2016,Z2016⟩,⟨(R (R Z2910 u88 88) u104 104),Z6680,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z372,(R Z4020 u72 72),(R Z7503 u88 88),Z372⟩,⟨Z1274,(R Z5009 u76 76),Z1274,Z1274⟩,⟨Z2302,Z6122,Z2302,Z2302⟩,⟨(R u127 Z3162 127),(R Z6803 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z643,Z4440,(R Z7824 u104 104),Z643⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R Z5290 u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨(R u113 Z2527 113),(R Z6268 u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3272 63),Z6980,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4692,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1788 u36 36),Z5729,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2706 49),Z6442,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3550,(R Z7157 u104 104),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3800,(R Z7318 u88 88),(R Z165 u36 36)⟩,⟨(R u22 Z1080 22),(R Z4879 u72 72),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2083,Z6027,Z2083,Z2083⟩,⟨(R u113 Z2958 113),Z6712,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4078 u76 76),(R Z7534 u88 88),(R u65 Z446 65)⟩,⟨(R u26 Z1304 26),(R Z5047 u76 76),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2358,Z6166,Z2358,Z2358⟩,⟨(R u94 Z3212 94),Z6889,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R Z695 u30 30),Z4500,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1490,Z5442,Z1490,Z1490⟩,⟨(R u49 Z2543 49),Z6319,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3324,Z7034,Z3324,Z3324⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4726,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u100 Z1859 100),(R (R Z5820 u42 42) u106 106),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u22 Z2757 22),Z6547,(R u22 Z2757 22),(R u22 Z2757 22)⟩,⟨Z3613,(R Z7186 u82 82),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3661,(R (R Z7212 u82 82) u88 88),(R u65 Z27 65)⟩,⟨Z969,(R Z4765 u72 72),Z969,Z969⟩,⟨(R u102 Z1906 102),(R (R (R Z5845 u42 42) u106 106) u124 124),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2840 127),Z6595,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z244,Z3868,(R Z7407 u88 88),Z244⟩,⟨Z1171,(R (R (R Z4914 u42 42) u76 76) u106 106),Z1171,Z1171⟩,⟨Z2198,Z6071,Z2198,Z2198⟩,⟨(R u127 Z3056 127),(R Z6749 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4162 u42 42) u106 106),(R Z7562 u88 88),(R u15 Z519 15)⟩,⟨Z1387,(R (R Z5173 u42 42) u106 106),Z1387,Z1387⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6203 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3239 63),Z6920,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4640,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1627 u30 30),Z5507,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u49 Z2610 49),(R (R Z6374 u88 88) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3434,Z7081,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3699,(R Z7237 u82 82),(R u1 Z44 1)⟩,⟨Z985,(R Z4802 u72 72),Z985,Z985⟩,⟨(R (R u102 Z1973 102) u104 104),Z5870,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z2880,(R Z6636 u104 104),Z2880,Z2880⟩⟩,⟨⟨(R u79 Z344 79),Z3959,Z7486,(R u79 Z344 79)⟩,⟨(R u22 Z1195 22),(R Z4963 u76 76),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2241,(R Z6103 u82 82),Z2241,Z2241⟩,⟨Z3094,Z6767,Z3094,Z3094⟩⟩,⟨⟨Z586,(R Z4248 u124 124),Z7658,Z586⟩,⟨(R u26 Z1407 26),Z5244,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2503,(R Z6228 u82 82),Z2503,Z2503⟩,⟨(R u127 Z3260 127),(R (R Z6952 u88 88) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z4665 u42 42) u106 106) u124 124),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1712,(R Z5648 u124 124),Z1712,Z1712⟩,⟨(R Z2671 u36 36),Z6402,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3505,Z7102,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3760,(R Z7290 u82 82),(R u65 Z118 65)⟩,⟨(R u22 Z1025 22),(R (R (R Z4842 u42 42) u72 72) u106 106),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z2025 u104 104),Z5999,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2921 49),Z6691,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z379,(R Z4030 u72 72),(R Z7507 u88 88),Z379⟩,⟨(R Z1283 u90 90),(R Z5032 u76 76),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2319,Z6136,Z2319,Z2319⟩,⟨(R u127 Z3166 127),(R Z6811 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4454,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1464,(R (R Z5295 u42 42) u106 106),Z1464,Z1464⟩,⟨(R u113 Z2531 113),Z6284,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3293 127),Z7000,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4704 u124 124),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u100 Z1798 100),(R (R Z5734 u42 42) u106 106),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2719 49),Z6460,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3572,Z7170,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z194,Z3826,Z7340,Z194⟩,⟨(R u22 Z1088 22),(R (R (R Z4883 u42 42) u72 72) u106 106),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R Z2104 u42 42),(R Z6034 u82 82),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u26 Z2972 26),(R Z6717 u88 88),(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4096 u42 42) u76 76) u106 106),(R (R Z7539 u88 88) u104 104),(R u65 Z452 65)⟩,⟨(R (R u26 Z1311 26) u30 30),(R (R Z5054 u76 76) u124 124),(R (R u26 Z1311 26) u30 30),(R (R u26 Z1311 26) u30 30)⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z6172 u82 82),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u94 Z3216 94),Z6898,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u94 Z703 94),(R (R Z4526 u42 42) u106 106),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u94 Z1536 94),Z5460,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2549 49),Z6338,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3328,(R (R Z7039 u82 82) u88 88),Z3328,Z3328⟩⟩,⟨⟨Z917,(R (R Z4736 u72 72) u76 76),Z917,Z917⟩,⟨(R (R u100 Z1866 100) u104 104),Z5824,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R Z2774 u38 38),Z6558,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3617,(R Z7190 u82 82),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3633,(R Z7200 u82 82),(R u1 Z7 1)⟩,⟨Z948,(R (R Z4746 u72 72) u76 76),Z948,Z948⟩,⟨Z1871,(R Z5833 u124 124),Z1871,Z1871⟩,⟨(R u102 Z2791 102),Z6567,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u1 Z212 1),Z3831,Z7389,(R u1 Z212 1)⟩,⟨(R (R u22 Z1100 22) u30 30),(R (R (R Z4888 u42 42) u72 72) u106 106),(R (R u22 Z1100 22) u30 30),(R (R u22 Z1100 22) u30 30)⟩,⟨Z2125,Z6042,Z2125,Z2125⟩,⟨(R (R Z3013 u90 90) u124 124),Z6730,(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R u26 Z473 26),(R Z4110 u76 76),(R (R Z7547 u88 88) u104 104),(R u26 Z473 26)⟩,⟨Z1361,Z5099,Z1361,Z1361⟩,⟨(R u102 Z2382 102),(R (R Z6180 u82 82) u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u94 Z3221 94),(R (R Z6903 u82 82) u88 88),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u94 Z709 94),Z4542,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),Z5485,(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨(R u113 Z2570 113),Z6346,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3380,(R Z7048 u82 82),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3670,(R Z7218 u82 82),(R u65 Z32 65)⟩,⟨Z974,(R Z4773 u72 72),Z974,Z974⟩,⟨(R u102 Z1956 102),(R (R (R Z5850 u42 42) u106 106) u124 124),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2850 127),(R Z6604 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z269 u38 38),Z3877,Z7421,(R Z269 u38 38)⟩,⟨(R Z1180 u88 88),(R Z4926 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2217,Z6084,Z2217,Z2217⟩,⟨(R Z3068 u124 124),(R Z6755 u82 82),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4184 u124 124),(R Z7571 u104 104),(R u79 Z550 79)⟩,⟨Z1393,Z5179,Z1393,Z1393⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6211 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3249 127),Z6933,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4650 u42 42) u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u94 Z1644 94),(R Z5606 u124 124),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u113 Z2632 113),(R Z6383 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3451,(R Z7087 u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3726,(R Z7264 u82 82),(R u65 Z66 65)⟩,⟨Z990,(R (R Z4811 u72 72) u124 124),Z990,Z990⟩,⟨Z1978,Z5956,Z1978,Z1978⟩,⟨Z2885,Z6660,Z2885,Z2885⟩⟩,⟨⟨Z357,(R Z3984 u72 72),(R (R Z7494 u88 88) u104 104),Z357⟩,⟨Z1201,(R Z4987 u76 76),Z1201,Z1201⟩,⟨Z2261,Z6111,Z2261,Z2261⟩,⟨(R u63 Z3127 63),Z6791,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z618,(R (R Z4343 u42 42) u106 106),Z7680,Z618⟩,⟨Z1412,Z5264,Z1412,Z1412⟩,⟨(R u49 Z2515 49),(R Z6240 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3265 63),(R Z6958 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4670 u42 42) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5688 u42 42) u106 106),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u100 Z2683 100),Z6420,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3533,Z7116,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3765,(R Z7307 u88 88),(R u65 Z130 65)⟩,⟨(R Z1070 u86 86),(R (R (R Z4852 u42 42) u72 72) u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2039,Z6015,Z2039,Z2039⟩,⟨(R u113 Z2943 113),Z6702,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4042 u72 72) u124 124),(R (R Z7524 u88 88) u104 104),(R u1 Z423 1)⟩,⟨(R u26 Z1291 26),(R (R (R Z5038 u42 42) u76 76) u106 106),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2343,Z6152,Z2343,Z2343⟩,⟨(R Z3199 u30 30),Z6828,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z671,(R Z4464 u124 124),Z671,Z671⟩,⟨(R Z1470 u30 30),Z5307,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2536 113),(R Z6294 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R Z3316 u124 124),(R Z7018 u104 104),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u79 Z794 79),Z4712,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u100 Z1846 100),Z5743,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2738 113),Z6482,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3579,(R Z7176 u82 82),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,(R (R Z7205 u82 82) u88 88),(R u65 Z20 65)⟩,⟨Z952,(R (R Z4750 u72 72) u76 76),Z952,Z952⟩,⟨(R Z1893 u38 38),(R (R Z5838 u42 42) u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2806,Z6579,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z226 65),Z3858,(R Z7398 u88 88),(R u65 Z226 65)⟩,⟨Z1135,(R Z4895 u72 72),Z1135,Z1135⟩,⟨(R Z2133 u106 106),(R Z6048 u88 88),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R (R Z3017 u90 90) u106 106) u124 124),Z6736,(R (R (R Z3017 u90 90) u106 106) u124 124),(R (R (R Z3017 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4118 u76 76),(R (R Z7551 u88 88) u104 104),(R (R Z507 u76 76) u106 106)⟩,⟨Z1369,(R (R Z5131 u42 42) u106 106),Z1369,Z1369⟩,⟨(R u102 Z2389 102),(R Z6194 u82 82),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3232 63),(R Z6908 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u94 Z714 94),(R (R Z4622 u42 42) u106 106),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5491 u42 42) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2593 u82 82),(R Z6354 u88 88),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3395,(R Z7054 u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3688,(R Z7225 u82 82),(R u1 Z37 1)⟩,⟨Z978,(R Z4779 u72 72),Z978,Z978⟩,⟨(R u102 Z1960 102),Z5854,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2860,Z6619,Z2860,Z2860⟩⟩,⟨⟨Z300,Z3882,Z7432,Z300⟩,⟨(R u22 Z1185 22),(R Z4932 u76 76),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2225,Z6094,Z2225,Z2225⟩,⟨Z3085,(R Z6759 u82 82),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z557 79),Z4224,Z7604,(R u79 Z557 79)⟩,⟨(R u26 Z1397 26),Z5211,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2475,(R Z6218 u82 82),Z2475,Z2475⟩,⟨(R u127 Z3253 127),Z6944,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4657 u42 42) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5634 u42 42) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2636 113),(R Z6391 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3456,(R Z7092 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z88,Z3735,(R (R Z7275 u82 82) u104 104),Z88⟩,⟨Z1016,(R Z4830 u72 72),Z1016,Z1016⟩,⟨Z2002,(R Z5963 u82 82),Z2002,Z2002⟩,⟨(R Z2907 u88 88),Z6668,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z365,(R Z4006 u72 72),(R Z7499 u88 88),Z365⟩,⟨(R u26 Z1236 26),(R Z5004 u76 76),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R Z6116 u88 88),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3152 127),(R (R Z6799 u88 88) u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4364 u124 124),Z7767,(R u15 Z631 15)⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R Z5285 u42 42) u106 106),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u49 Z2524 49),Z6256,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3269 63),(R Z6975 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z759 15),Z4678,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1782,(R Z5705 u124 124),Z1782,Z1782⟩,⟨(R u100 Z2692 100),Z6436,(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3542,Z7151,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z152,Z3794,(R Z7314 u88 88),Z152⟩,⟨Z1075,(R Z4858 u72 72),Z1075,Z1075⟩,⟨(R (R Z2052 u36 36) u38 38),Z6022,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u113 Z2953 113),Z6707,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4054 u76 76),(R Z7530 u88 88),(R u65 Z437 65)⟩,⟨(R u26 Z1298 26),(R Z5042 u76 76),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2348,Z6162,Z2348,Z2348⟩,⟨Z3208,Z6881,Z3208,Z3208⟩⟩,⟨⟨(R Z692 u30 30),(R (R Z4486 u42 42) u106 106),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u94 Z1480 94),Z5438,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2540 113),Z6310,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3320,Z7028,Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4720,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u100 Z1853 100),(R (R Z5817 u42 42) u106 106),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2745 113),Z6535,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3594,(R Z7183 u82 82),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3647,(R (R Z7209 u82 82) u88 88),(R u65 Z24 65)⟩,⟨Z965,(R Z4760 u72 72),Z965,Z965⟩,⟨(R u102 Z1900 102),(R (R Z5842 u42 42) u106 106),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u63 Z2826 63),Z6588,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z237 65),Z3863,(R Z7403 u88 88),(R u65 Z237 65)⟩,⟨Z1154,(R Z4900 u72 72),Z1154,Z1154⟩,⟨Z2191,Z6063,Z2191,Z2191⟩,⟨(R u63 Z3025 63),Z6746,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),Z4146,(R Z7558 u88 88),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1376,Z5169,Z1376,Z1376⟩,⟨Z2401,(R Z6199 u82 82),Z2401,Z2401⟩,⟨(R u63 Z3236 63),(R Z6915 u82 82),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨Z719,Z4634,Z719,Z719⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5500,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2598 49),(R Z6368 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3420,Z7070,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3692,(R Z7233 u82 82),(R u1 Z41 1)⟩,⟨Z982,(R Z4783 u72 72),Z982,Z982⟩,⟨(R u102 Z1970 102),Z5863,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2875,Z6627,Z2875,Z2875⟩⟩,⟨⟨(R u79 Z340 79),Z3886,(R Z7472 u104 104),(R u79 Z340 79)⟩,⟨Z1192,(R Z4953 u76 76),Z1192,Z1192⟩,⟨Z2237,Z6099,Z2237,Z2237⟩,⟨Z3091,(R Z6763 u82 82),Z3091,Z3091⟩⟩,⟨⟨Z580,Z4240,Z7631,Z580⟩,⟨Z1404,(R Z5220 u124 124),Z1404,Z1404⟩,⟨Z2479,(R Z6224 u82 82),Z2479,Z2479⟩,⟨(R u127 Z3257 127),(R Z6949 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4662 u42 42) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5640,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2665,(R Z6396 u88 88),Z2665,Z2665⟩,⟨Z3464,Z7097,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3756,(R Z7284 u82 82),(R u65 Z115 65)⟩,⟨(R Z1021 u88 88),(R Z4835 u72 72),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2019,Z5994,Z2019,Z2019⟩,⟨(R (R Z2911 u88 88) u104 104),Z6683,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨Z374,(R (R (R Z4022 u42 42) u72 72) u106 106),(R Z7504 u88 88),Z374⟩,⟨Z1277,(R (R Z5010 u76 76) u124 124),Z1277,Z1277⟩,⟨Z2303,Z6130,Z2303,Z2303⟩,⟨(R u127 Z3163 127),(R Z6804 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4442 u42 42) u106 106),Z7852,(R u79 Z645 79)⟩,⟨(R (R Z1445 u76 76) u124 124),(R (R Z5292 u42 42) u106 106),(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨(R u113 Z2528 113),Z6272,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3273 63),Z6981,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z763 15),Z4694,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1789 u36 36),(R Z5730 u124 124),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2707 49),Z6446,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3563,Z7163,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3813,(R Z7319 u88 88),(R u100 Z177 100)⟩,⟨(R u22 Z1082 22),(R Z4880 u72 72),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2095,Z6030,Z2095,Z2095⟩,⟨Z2961,Z6713,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z447 65),(R Z4090 u76 76),(R Z7536 u88 88),(R u65 Z447 65)⟩,⟨(R u26 Z1308 26),(R Z5048 u76 76),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2364,Z6168,Z2364,Z2364⟩,⟨(R u94 Z3213 94),Z6891,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R Z696 u30 30),Z4502,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1499,(R (R Z5447 u42 42) u106 106),Z1499,Z1499⟩,⟨(R u49 Z2544 49),Z6320,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3325,Z7036,Z3325,Z3325⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4732 u124 124),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u100 Z1860 100),(R (R (R Z5821 u42 42) u106 106) u124 124),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u22 Z2762 22),Z6551,(R u22 Z2762 22),(R u22 Z2762 22)⟩,⟨Z3614,(R Z7187 u82 82),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3663,(R (R Z7213 u82 82) u88 88),(R u65 Z28 65)⟩,⟨Z970,(R (R Z4766 u72 72) u124 124),Z970,Z970⟩,⟨Z1911,(R (R Z5846 u42 42) u106 106),Z1911,Z1911⟩,⟨(R u127 Z2841 127),Z6596,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z247,Z3873,(R Z7408 u88 88),Z247⟩,⟨Z1174,(R Z4918 u76 76),Z1174,Z1174⟩,⟨Z2211,Z6072,Z2211,Z2211⟩,⟨(R u127 Z3057 127),(R (R Z6750 u82 82) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4164 u42 42) u106 106),(R Z7563 u88 88),(R u15 Z524 15)⟩,⟨Z1388,(R (R Z5174 u42 42) u106 106),Z1388,Z1388⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6204 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3241 63),Z6927,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4642 u124 124),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1628 u30 30),Z5595,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u113 Z2621 113),(R (R Z6375 u88 88) u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3436,(R Z7082 u88 88),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3703,(R Z7254 u82 82),(R u1 Z45 1)⟩,⟨Z986,(R (R (R Z4806 u42 42) u72 72) u106 106),Z986,Z986⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z5872 u124 124),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2881,(R Z6640 u104 104),Z2881,Z2881⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z3974 u72 72) u76 76),Z7488,(R u79 Z346 79)⟩,⟨(R u22 Z1196 22),(R (R Z4964 u76 76) u124 124),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2242,(R Z6104 u82 82),Z2242,Z2242⟩,⟨Z3095,Z6774,Z3095,Z3095⟩⟩,⟨⟨Z588,Z4250,(R Z7668 u104 104),Z588⟩,⟨(R u26 Z1408 26),(R Z5245 u124 124),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R Z2504 u104 104),(R Z6230 u82 82),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3261 127),(R Z6954 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z4666 u42 42) u106 106) u124 124),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z5650 u124 124),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R Z2672 u36 36),Z6404,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3506,Z7104,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3761,(R Z7291 u82 82),(R u65 Z126 65)⟩,⟨(R u22 Z1026 22),(R Z4845 u72 72),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨(R Z2027 u104 104),Z6000,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2927 49),Z6692,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z406,(R Z4032 u72 72),(R Z7508 u88 88),Z406⟩,⟨(R Z1285 u90 90),(R Z5033 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2326,Z6139,Z2326,Z2326⟩,⟨Z3175,Z6817,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z656 79),Z4456,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1465,(R (R (R Z5296 u42 42) u106 106) u124 124),Z1465,Z1465⟩,⟨(R u113 Z2532 113),Z6286,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3294 127),Z7007,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4706,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u100 Z1799 100),(R (R Z5735 u42 42) u106 106),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2727 113),(R Z6468 u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3574,Z7171,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3827,Z7359,(R u1 Z199 1)⟩,⟨(R u22 Z1089 22),(R (R (R Z4884 u42 42) u72 72) u106 106),(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨(R Z2107 u42 42),(R Z6035 u82 82),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u26 Z2978 26),Z6719,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨Z455,(R Z4098 u76 76),(R Z7541 u88 88),Z455⟩,⟨(R (R u26 Z1314 26) u30 30),(R (R Z5056 u76 76) u124 124),(R (R u26 Z1314 26) u30 30),(R (R u26 Z1314 26) u30 30)⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z6174 u82 82),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3217,Z6899,Z3217,Z3217⟩⟩,⟨⟨Z704,(R (R Z4528 u42 42) u106 106),Z704,Z704⟩,⟨(R u94 Z1542 94),Z5461,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 Z2550 49),Z6340,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3351,(R Z7041 u82 82),Z3351,Z3351⟩⟩,⟨⟨Z922,(R (R Z4738 u72 72) u76 76),Z922,Z922⟩,⟨(R (R u100 Z1867 100) u104 104),Z5825,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2781,Z6559,Z2781,Z2781⟩,⟨Z3618,(R (R Z7195 u82 82) u104 104),Z3618,Z3618⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33668 ok33668)
