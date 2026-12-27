import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1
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
private def s30868 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195211) (lf 9002812830075578630164) (lf 57349)) (node (lf 1368103) (lf 864785690750451728) (lf 1368103) (lf 1368103)) (node (lf 8634058124478159274122) (lf 9298167925027583557696) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136355080093864) (lf 1044957721713770556) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 11342520455) (lf 3383707) (lf 7453331372673524531236) (lf 11342520455)) (node (lf 3020251149) (lf 95667980976156) (lf 3020251149) (lf 3020251149)) (node (lf 133605361377491) (lf 1004410478170505224) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905641320661) (lf 1004423677276291154) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14161240211) (lf 878304193461829676) (lf 945863679390810168) (lf 14161240211)) (node (lf 1089973376418857106) (lf 8043735271623384268840) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 67626072694859) (lf 747678908379611156) (lf 67626072694859) (lf 67626072694859)) (node (lf 17249050845) (lf 846751500763332616) (lf 17249050845) (lf 17249050845))) (node (node (lf 88521223348365) (lf 981897979403911246) (lf 8117513257211776352326) (lf 88521223348365)) (node (lf 1135011022429847708) (lf 8265123225404600696878) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 942181) (lf 1004410480183771174) (lf 942181) (lf 942181)) (node (lf 3293453) (lf 7305676342096147333132) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597575) (lf 3408215) (lf 8560136008302017871892) (lf 1597575)) (node (lf 31338833174565) (lf 12885426192) (lf 31338833174565) (lf 31338833174565)) (node (lf 14832672909) (lf 9298167932724164952142) (lf 14832672909) (lf 14832672909)) (node (lf 2072811) (lf 1004423676336767044) (lf 2072811) (lf 2072811))) (node (node (lf 7453250302387237781643) (lf 105564055535632) (lf 7748569349845961801764) (lf 7453250302387237781643)) (node (lf 11611185293) (lf 7822284264148849655836) (lf 11611185293) (lf 11611185293)) (node (lf 64327672045589) (lf 1044940126038065160) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130775) (lf 6567671468958578475016) (lf 16712130775) (lf 16712130775))) (node (node (lf 117108525670533) (lf 107214061568046) (lf 990907372917112888) (lf 117108525670533)) (node (lf 1405158271937331240) (lf 113261241024556) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 68725718605853) (lf 936830091722743828) (lf 68725718605853) (lf 68725718605853)) (node (lf 115457138689183988937637950) (lf 8117450172732132589576) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 86441664369572614215221262) (lf 116559172206676) (lf 8117513262709334491216) (lf 86441664369572614215221262)) (node (lf 1153027620231151776) (lf 119859653066816) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1925283) (lf 882810541734133802) (lf 1925283) (lf 1925283)) (node (lf 3195173) (lf 7305757406889440149516) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630683653) (lf 3473761) (lf 8117477200926966628372) (lf 4630683653)) (node (lf 7046897705) (lf 1116998268757737488) (lf 7046897705) (lf 7046897705)) (node (lf 131405532717199) (lf 9298140915524447191126) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040911055) (lf 1004423676470984774) (lf 16040911055) (lf 16040911055))) (node (node (lf 3154255887) (lf 138551552344080) (lf 9002812842170206535722) (lf 3154255887)) (node (lf 4362461229) (lf 981870488190664732) (lf 4362461229) (lf 4362461229)) (node (lf 16443416725) (lf 1004396184787566604) (lf 16443416725) (lf 16443416725)) (node (lf 141303956283625) (lf 7231790284410349322248) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1220745) (lf 837769597188259894) (lf 8117504244514963456060) (lf 1220745)) (node (lf 138001260109979) (lf 864785693971841068) (lf 138001260109979) (lf 138001260109979)) (node (lf 15101305045) (lf 1004400584444756004) (lf 15101305045) (lf 15101305045)) (node (lf 2105473) (lf 8117513223126915891208) (lf 2105473) (lf 2105473))) (node (node (lf 2214830097) (lf 1117015865977405536) (lf 2214830097) (lf 2214830097)) (node (lf 5839118407) (lf 123159664394326) (lf 5839118407) (lf 5839118407)) (node (lf 1876165) (lf 1004411580500721714) (lf 1876165) (lf 1876165)) (node (lf 3211569) (lf 8560226075896518934540) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4764852231) (lf 3178869) (lf 8560036937906308562980) (lf 4764852231)) (node (lf 90068884478223274941366282) (lf 1008926169741606928) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7583965201) (lf 122608834625599) (lf 7583965201) (lf 7583965201)) (node (lf 16577880275) (lf 1044957722653294666) (lf 16577880275) (lf 16577880275))) (node (node (lf 5435957257) (lf 1008895937198424092) (lf 7674728338052042227762) (lf 5435957257)) (node (lf 7583834153) (lf 100066832859176) (lf 7583834153) (lf 7583834153)) (node (lf 118211661586583) (lf 1004413776973873164) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846119099) (lf 7748371176069194350600) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698111115) (lf 981891933633462330) (lf 8117504248913009967172) (lf 14698111115)) (node (lf 68723570745373) (lf 1116987273641852972) (lf 68723570745373) (lf 68723570745373)) (node (lf 1827031) (lf 990896932388569124) (lf 1827031) (lf 1827031)) (node (lf 1157563659344150720) (lf 9002677717688710758412) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 1368227) (lf 1134992876326060048) (lf 1368227) (lf 1368227)) (node (lf 7047094341) (lf 8043744288718243676218) (lf 7047094341) (lf 7047094341)) (node (lf 16577781927) (lf 122609505796152) (lf 16577781927) (lf 16577781927)) (node (lf 3522881) (lf 7748371182666264117268) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 155655) (lf 3342667) (lf 909808493555810324) (lf 155655)) (node (lf 96218610196615) (lf 1008900880973791248) (lf 96218610196615) (lf 96218610196615)) (node (lf 14027415693) (lf 8043735292514105196622) (lf 14027415693) (lf 14027415693)) (node (lf 8255266891) (lf 1004411581708681284) (lf 8255266891) (lf 8255266891))) (node (node (lf 2885787659) (lf 1597475) (lf 8560136017098110894116) (lf 2885787659)) (node (lf 4094009381) (lf 105563585773596) (lf 4094009381) (lf 4094009381)) (node (lf 8929188018558074372242) (lf 909832137216704520) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298276040563618513108) (lf 1099000918718709842) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1243008891726479364) (lf 94568939651116) (lf 909835981346619448) (lf 1243008891726479364)) (node (lf 31339772796951) (lf 8265123222106065813544) (lf 31339772796951) (lf 31339772796951)) (node (lf 121510733439131) (lf 122605479067668) (lf 121510733439131) (lf 121510733439131)) (node (lf 139104664395965) (lf 945830694041878536) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 6936696433977169445004) (lf 113260637323342) (lf 9003002008747719229510) (lf 6936696433977169445004)) (node (lf 516151) (lf 105565330604086) (lf 516151) (lf 516151)) (node (lf 106994141370981130044981282) (lf 936839988334166054) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227925) (lf 7674647252368028483596) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1335443) (lf 3359067) (lf 7748515297854340235284) (lf 1335443)) (node (lf 2751782921) (lf 15033171984) (lf 2751782921) (lf 2751782921)) (node (lf 1695823) (lf 8265105231896812109908) (lf 1695823) (lf 1695823)) (node (lf 16980418733) (lf 1098986074036666436) (lf 16980418733) (lf 16980418733))) (node (node (lf 9887652990688889487364) (lf 116559171977232) (lf 8560235096289913225252) (lf 9887652990688889487364)) (node (lf 3154468903) (lf 7896134290838605381660) (lf 3154468903) (lf 3154468903)) (node (lf 16443416787) (lf 1098953083654496264) (lf 16443416787) (lf 16443416787)) (node (lf 16577781975) (lf 7305541231908302716936) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237139) (lf 13087752250) (lf 7305793462074738245692) (lf 1237139)) (node (lf 1531963) (lf 123156845821996) (lf 1531963) (lf 1531963)) (node (lf 68725718556701) (lf 945837291984273428) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105567) (lf 7748524298456525225992) (lf 2105567) (lf 2105567))) (node (node (lf 1564833) (lf 981902379597906006) (lf 9003002014245277368400) (lf 1564833)) (node (lf 614467) (lf 138551351017536) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 1004413778987139114) (lf 1876069) (lf 1876069)) (node (lf 3326245) (lf 8560136003903971360780) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11074084997) (lf 3162467) (lf 8117504222524730900500) (lf 11074084997)) (node (lf 128104447402149) (lf 981897974504865808) (lf 128104447402149) (lf 128104447402149)) (node (lf 8781650092566125297806) (lf 1008926170815397978) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584161873) (lf 1098987173548294214) (lf 7584161873) (lf 7584161873))) (node (node (lf 11745222795) (lf 878301993364799516) (lf 7674692304856976687146) (lf 11745222795)) (node (lf 3154452497) (lf 9150593952646429409308) (lf 3154452497) (lf 3154452497)) (node (lf 9003002017000365523092) (lf 122604942196748) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153058410315284712) (lf 7748299118475156291592) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1946378251) (lf 954863187500105782) (lf 9002956967253887303740) (lf 1946378251)) (node (lf 9224227824150619963546) (lf 9150512896649229615148) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139103322218653) (lf 882810541331480612) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067521) (lf 9003056017858387312648) (lf 8658067521) (lf 8658067521))) (node (node (lf 6510092321) (lf 136352529055856) (lf 6510092321) (lf 6510092321)) (node (lf 127008023109831) (lf 136354475212896) (lf 127008023109831) (lf 127008023109831)) (node (lf 15369543845) (lf 1004418177570586674) (lf 15369543845) (lf 15369543845)) (node (lf 3227955) (lf 9002956940865608237068) (lf 3227955) (lf 3227955)))) (node (node (node (lf 9597689991) (lf 3252619) (lf 7674647265562168016932) (lf 9597689991)) (node (lf 129204361732267) (lf 1117015860944044048) (lf 129204361732267) (lf 129204361732267)) (node (lf 1728595) (lf 666607518017028104) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 945870277333106768) (lf 16309182643) (lf 16309182643))) (node (node (lf 3422724115) (lf 1135014318951071772) (lf 9002920932959310135346) (lf 3422724115)) (node (lf 11216124835161132335144) (lf 117659019165736) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 1761493) (lf 945832893937762316) (lf 1761493) (lf 1761493)) (node (lf 14020102025499227619420) (lf 747672308692598792) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 15944730714125) (lf 1135009371618508858) (lf 8560235113882099269700) (lf 15944730714125)) (node (lf 139101174472891) (lf 123156980039726) (lf 139101174472891) (lf 139101174472891)) (node (lf 12986944728738600452128) (lf 1044925280483532836) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3285391) (lf 7231862344203410636812) (lf 3285391) (lf 3285391))) (node (node (lf 10773096719422698307588) (lf 837761893560287248) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1477237857751449608) (lf 7822347334334842257472) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 8121032807) (lf 882810542942093372) (lf 8121032807) (lf 8121032807)) (node (lf 3260741) (lf 747678905762365460) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1106053) (lf 3490127) (lf 1044916484390191124) (lf 1106053)) (node (lf 100617059360903) (lf 864786790262095888) (lf 100617059360903) (lf 100617059360903)) (node (lf 14832722061) (lf 8043744299713359953998) (lf 14832722061) (lf 14832722061)) (node (lf 2056427) (lf 936856480001851455) (lf 2056427) (lf 2056427))) (node (node (lf 9597722763) (lf 107213926793232) (lf 8560172045895129923620) (lf 9597722763)) (node (lf 103915460059301) (lf 119857237147676) (lf 103915460059301) (lf 103915460059301)) (node (lf 51132995625029) (lf 936823495659749384) (lf 51132995625029) (lf 51132995625029)) (node (lf 1135041812513980628) (lf 1098999263142838335) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10182981046450943836164) (lf 878301994572759086) (lf 1098987168514752568) (lf 10182981046450943836164)) (node (lf 1107989974220161190) (lf 1134999473396514856) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9224371956933029609626) (lf 882786897200971796) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056887) (lf 7305757404690416893960) (lf 1056887) (lf 1056887))) (node (node (lf 8117414155484147122316) (lf 963886879429279828) (lf 8560226109981379395658) (lf 8117414155484147122316)) (node (lf 1564855) (lf 105565599039546) (lf 1564855) (lf 1564855)) (node (lf 1876163) (lf 990896932522786854) (lf 1876163) (lf 1876163)) (node (lf 3375389) (lf 891789696731381772) (lf 3375389) (lf 3375389)))) (node (node (node (lf 872488965) (lf 3244381) (lf 7453376399873705295892) (lf 872488965)) (node (lf 57727112241161) (lf 864793387331960848) (lf 57727112241161) (lf 57727112241161)) (node (lf 100949364644900102929465358) (lf 9298140914424935563348) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1957999) (lf 1004413780866187334) (lf 1957999) (lf 1957999))) (node (node (lf 10537246859) (lf 119857706909712) (lf 1044926379994841126) (lf 10537246859)) (node (lf 131403384971431) (lf 7896161312436369653788) (lf 131403384971431) (lf 131403384971431)) (node (lf 134704470319301) (lf 860277698176778252) (lf 134704470319301) (lf 134704470319301)) (node (lf 66528440393785) (lf 8117197971152999383048) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12282159251) (lf 14362632278) (lf 8560172059089269456956) (lf 12282159251)) (node (lf 94905178124558541550600218) (lf 7084369473998944649260) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101305051) (lf 1044916484390510612) (lf 15101305051) (lf 15101305051)) (node (lf 2056415) (lf 7674755336560062316552) (lf 2056415) (lf 2056415))) (node (node (lf 1564827) (lf 1135024766928781398) (lf 9003056058540317540434) (lf 1564827)) (node (lf 1663171) (lf 123159127523406) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 990885382885965866) (lf 7852564549) (lf 7852564549)) (node (lf 3260711) (lf 7674737324360576057356) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221601413) (lf 3211625) (lf 8560235087493820203028) (lf 13221601413)) (node (lf 127554691580068) (lf 963886874261880848) (lf 127554691580068) (lf 127554691580068)) (node (lf 6510223439) (lf 9298276025712291807322) (lf 6510223439) (lf 6510223439)) (node (lf 7852679219) (lf 936859779543466058) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892968591) (lf 927848736091652124) (lf 8560172049193664806954) (lf 13892968591)) (node (lf 7583686673) (lf 6420241649148895789096) (lf 7583686673) (lf 7583686673)) (node (lf 12618104422856248672278) (lf 882810539720867852) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980599027) (lf 6125057697579801018376) (lf 16980599027) (lf 16980599027))) (node (node (lf 6107389979) (lf 1008913531129298998) (lf 7674737355146901635140) (lf 6107389979)) (node (lf 35738222026781) (lf 9150539918246993887276) (lf 35738222026781) (lf 35738222026781)) (node (lf 9298167940976811344028) (lf 1004411579561197604) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8657969249) (lf 6936642381429482881036) (lf 8657969249) (lf 8657969249))) (node (node (lf 1581217) (lf 783712100156669968) (lf 1581217) (lf 1581217)) (node (lf 1035945575395639430) (lf 138555109113976) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6912794663) (lf 1098983324385181746) (lf 6912794663) (lf 6912794663)) (node (lf 3211577) (lf 6125057704176870785044) (lf 3211577) (lf 3211577)))) (node (node (node (lf 11208351879) (lf 3187075) (lf 909817289648832548) (lf 11208351879)) (node (lf 6862972516324592599178) (lf 92369446043676) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 102158438020456222141603906) (lf 1004392885984198664) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727597867109) (lf 1004423677142073424) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5570453523) (lf 878304193193394216) (lf 9003001997752602951730) (lf 5570453523)) (node (lf 11289920813158002606098) (lf 138549740404776) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 16711950549) (lf 1044940126306500620) (lf 16711950549) (lf 16711950549)) (node (lf 14020102025498824769596) (lf 7231889363602151653384) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 51131384569877) (lf 1008911880586788928) (lf 9003056050843736145988) (lf 51131384569877)) (node (lf 106115557073053) (lf 7822284274044454305838) (lf 106115557073053) (lf 106115557073053)) (node (lf 15101305041) (lf 860280998456541222) (lf 15101305041) (lf 15101305041)) (node (lf 3457287) (lf 7748371178268217606156) (lf 3457287) (lf 3457287))) (node (node (lf 10773348923200854310916) (lf 963862685005709328) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12175256455500754599946) (lf 8265096213702441074752) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8121032745) (lf 909830485197799484) (lf 8121032745) (lf 8121032745)) (node (lf 3211591) (lf 7674593213570546450452) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597573) (lf 3277139) (lf 7453331363877431509012) (lf 1597573)) (node (lf 8486322021408760414342) (lf 1116988373152940048) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1810641) (lf 9298122896727891165262) (lf 1810641) (lf 1810641)) (node (lf 16040943787) (lf 945863680263340100) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476787339) (lf 100066497314832) (lf 8117459195324550135844) (lf 11476787339)) (node (lf 12684992683) (lf 138548935098396) (lf 12684992683) (lf 12684992683)) (node (lf 46734814781461) (lf 990866690986729480) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147447) (lf 1099005867393450088) (lf 8121147447) (lf 8121147447))) (node (node (lf 117108525670547) (lf 954870335063883822) (lf 945870276460675128) (lf 117108525670547)) (node (lf 35737953558569) (lf 9150368781461153497132) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725987057755) (lf 1004411578487455764) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007711) (lf 8560136001704948105224) (lf 1007711) (lf 1007711))) (node (node (lf 221207) (lf 981901280086278228) (lf 9002956974950468698186) (lf 221207)) (node (lf 4362543137) (lf 138550948364346) (lf 4362543137) (lf 4362543137)) (node (lf 1892547) (lf 1098983323579875366) (lf 1892547) (lf 1892547)) (node (lf 3473695) (lf 990868890009927692) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1409392645) (lf 3318163) (lf 8560181044298291658772) (lf 1409392645)) (node (lf 31338833158153) (lf 954868679756480528) (lf 31338833158153) (lf 31338833158153)) (node (lf 131405666967751) (lf 1117009263874408532) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449927759) (lf 945864786217418822) (lf 7449927759) (lf 7449927759))) (node (node (lf 11611119757) (lf 10939662352) (lf 9002893904764476096550) (lf 11611119757)) (node (lf 1071961176664260750) (lf 9298113862040845713436) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16443482325) (lf 747674510333100044) (lf 16443482325) (lf 16443482325)) (node (lf 13872528070710259515448) (lf 6124985639985762959368) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1237141) (lf 1335408) (lf 8560181066288524214332) (lf 1237141)) (node (lf 138001394393267) (lf 7600923344060025405484) (lf 138001394393267) (lf 138001394393267)) (node (lf 139103053766869) (lf 1099000914557960212) (lf 139103053766869) (lf 139103053766869)) (node (lf 2023615) (lf 7748569334452799012872) (lf 2023615) (lf 2023615))) (node (node (lf 1826967) (lf 119859854573658) (lf 1826967) (lf 1826967)) (node (lf 15369674949) (lf 123159530176596) (lf 15369674949) (lf 15369674949)) (node (lf 16443580645) (lf 122607492333618) (lf 16443580645) (lf 16443580645)) (node (lf 3244331) (lf 8117477196528920117260) (lf 3244331) (lf 3244331)))) (node (node (node (lf 7231862348606289805445) (lf 3408241) (lf 9003056024455457079316) (lf 7231862348606289805445)) (node (lf 127554691563656) (lf 1135023662652096528) (lf 127554691563656) (lf 127554691563656)) (node (lf 53331750412305) (lf 122606687084582) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577896691) (lf 990902975072010314) (lf 16577896691) (lf 16577896691))) (node (node (lf 44531361882121) (lf 963877533110681628) (lf 8560226092389193351210) (lf 44531361882121)) (node (lf 4362444817) (lf 95668786282536) (lf 4362444817) (lf 4362444817)) (node (lf 14430134423) (lf 891789698409218060) (lf 14430134423) (lf 14430134423)) (node (lf 16846315739) (lf 7231862342004387381256) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698127515) (lf 927848738104918074) (lf 7674755369545411149892) (lf 14698127515)) (node (lf 68723570860061) (lf 9298140892434703007788) (lf 68723570860061) (lf 68723570860061)) (node (lf 778327) (lf 936853736860024868) (lf 778327) (lf 778327)) (node (lf 17249050817) (lf 7674512144379207122956) (lf 17249050817) (lf 17249050817))) (node (node (lf 319523) (lf 954848888546885648) (lf 319523) (lf 319523)) (node (lf 4765294601) (lf 8265006138411358617658) (lf 4765294601) (lf 4765294601)) (node (lf 15638257831) (lf 122608700391480) (lf 15638257831) (lf 15638257831)) (node (lf 3522875) (lf 7231862348601457147924) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13356032135) (lf 3416479) (lf 1044925280483213348) (lf 13356032135)) (node (lf 8633913991695749628042) (lf 7822194192156302082076) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102158438020456222074355730) (lf 122604673761288) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13724918087124272316500) (lf 1098992666072973375) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 14161191059) (lf 981891932425502760) (lf 990895278289027128) (lf 14161191059)) (node (lf 133603213598867) (lf 864783494948585512) (lf 133603213598867) (lf 133603213598867)) (node (lf 136354475983060) (lf 1099000914021089292) (lf 136354475983060) (lf 136354475983060)) (node (lf 16980598973) (lf 7748398197666958622728) (lf 16980598973) (lf 16980598973))) (node (node (lf 85837127663781805736280076) (lf 954876381639639118) (lf 7748569368537659473990) (lf 85837127663781805736280076)) (node (lf 864795044787617948) (lf 9298023799943902789678) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 15101206689) (lf 122606687027238) (lf 15101206689) (lf 15101206689)) (node (lf 3178765) (lf 6936723446222775697420) (lf 3178765) (lf 3178765))) (node (node (lf 1026915284316102818) (lf 1134999473395925008) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 14698537163) (lf 963875880890449984) (lf 14698537163) (lf 14698537163)) (node (lf 136355080093924) (lf 1004417078730031164) (lf 136355080093924) (lf 136355080093924)) (node (lf 3424585) (lf 6936741465019331723284) (lf 3424585) (lf 3424585)))))) (node (node (node (node (node (lf 90117) (lf 3244363) (lf 846758097833099284) (lf 90117)) (node (lf 88859811084653856798556166) (lf 927836086473162768) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027415749) (lf 1116998268758130752) (lf 14027415749) (lf 14027415749)) (node (lf 136355080077480) (lf 1098981670956818492) (lf 136355080077480) (lf 136355080077480))) (node (node (lf 11342520453) (lf 3408255) (lf 7674692301558441803812) (lf 11342520453)) (node (lf 33538124898341) (lf 7084333436405832597532) (lf 33538124898341) (lf 33538124898341)) (node (lf 133605361344659) (lf 891817738707189768) (lf 133605361344659) (lf 133605361344659)) (node (lf 139104664576213) (lf 1044950569250971730) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14161436819) (lf 954870334929666092) (lf 990899676335603768) (lf 14161436819)) (node (lf 8929061901273685835922) (lf 8265096200508301541416) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104576584825608357357961242) (lf 1004393986301149204) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249050813) (lf 882780298319167496) (lf 17249050813) (lf 17249050813))) (node (node (lf 103914386137229) (lf 981897981551394894) (lf 8560235114981610897478) (lf 103914386137229)) (node (lf 1135012671898615964) (lf 1008901981559586862) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 876647) (lf 891817740720455718) (lf 876647) (lf 876647)) (node (lf 3326221) (lf 7674611223571009454092) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1204363) (lf 3424599) (lf 9002857866071852417044) (lf 1204363)) (node (lf 22542605918217) (lf 13825064976) (lf 22542605918217) (lf 22542605918217)) (node (lf 1613965) (lf 1117005965339525198) (lf 1613965) (lf 1613965)) (node (lf 16980467885) (lf 1044942878508122180) (lf 16980467885) (lf 16980467885))) (node (node (lf 1155085) (lf 107215269134352) (lf 8117504231320823922724) (lf 1155085)) (node (lf 12684992653) (lf 8265006121918684200988) (lf 12684992653) (lf 12684992653)) (node (lf 64327135043605) (lf 1044909887320743944) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130743) (lf 630578718380752904) (lf 16712130743) (lf 16712130743))) (node (node (lf 954848892909928580) (lf 1116999921649516590) (lf 1044950569250865208) (lf 954848892909928580)) (node (lf 11511308769138242404392) (lf 116559775957036) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 68725987057749) (lf 936853735786283028) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105595) (lf 8560172030501967134728) (lf 2105595) (lf 2105595))) (node (node (lf 1319067) (lf 116561319690324) (lf 8560235120479169036368) (lf 1319067)) (node (lf 140750441922720) (lf 123158187999296) (lf 140750441922720) (lf 140750441922720)) (node (lf 1990851) (lf 1004410480452206634) (lf 1990851) (lf 1990851)) (node (lf 3227941) (lf 7674692288364302270476) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630814725) (lf 3490145) (lf 8560199058696801173524) (lf 4630814725)) (node (lf 7046766601) (lf 1135012667535654928) (lf 7046766601) (lf 7046766601)) (node (lf 131405532684431) (lf 1008923971792142422) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040911023) (lf 1044943978019749958) (lf 16040911023) (lf 16040911023))) (node (node (lf 5301739535) (lf 878296495806578716) (lf 891806189405798442) (lf 5301739535)) (node (lf 3154485265) (lf 9150566931048665137180) (lf 3154485265) (lf 3154485265)) (node (lf 134705007206597) (lf 801717705861644300) (lf 134705007206597) (lf 134705007206597)) (node (lf 17249018101) (lf 7305577260705321746440) (lf 17249018101) (lf 17249018101))) (node (node (lf 1319049) (lf 864791194952532022) (lf 8560226102284798001212) (lf 1319049)) (node (lf 7010609527555859234970) (lf 9150449846254446313516) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 123709890928797) (lf 122606552809508) (lf 123709890928797) (lf 123709890928797)) (node (lf 8658067577) (lf 9002956938666584981512) (lf 8658067577) (lf 8658067577))) (node (node (lf 4362346525) (lf 1135030262339436640) (lf 4362346525) (lf 4362346525)) (node (lf 6912860231) (lf 123159932829786) (lf 6912860231) (lf 6912860231)) (node (lf 1876133) (lf 1004413779524010034) (lf 1876133) (lf 1876133)) (node (lf 3244337) (lf 9002947933666353479692) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4764917767) (lf 3277173) (lf 6936741473815424745508) (lf 4764917767)) (node (lf 90068884532266470469812234) (lf 119854284357648) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 62128917192721) (lf 860264503768612872) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577880243) (lf 1098989367538212938) (lf 16577880243) (lf 16577880243))) (node (node (lf 82209907356971112272592904) (lf 1008913529384468508) (lf 9002893911361545863218) (lf 82209907356971112272592904)) (node (lf 7583637521) (lf 102265856147496) (lf 7583637521) (lf 7583637521)) (node (lf 9076798001593970114710) (lf 936853735249412108) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072701) (lf 8117306057544056471560) (lf 2072701) (lf 2072701))) (node (node (lf 14698373275) (lf 1008913531397734458) (lf 8560226106682844512324) (lf 14698373275)) (node (lf 11658900736126696652828) (lf 100067235512366) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 1827023) (lf 990882084351082532) (lf 1827023) (lf 1827023)) (node (lf 3162371) (lf 6272631652368769122316) (lf 3162371) (lf 3162371))) (node (node (lf 1400995) (lf 774711497837576208) (lf 1400995) (lf 1400995)) (node (lf 5436383241) (lf 1008908578629353530) (lf 5436383241) (lf 5436383241)) (node (lf 15503777959) (lf 122609640030264) (lf 15503777959) (lf 15503777959)) (node (lf 3547567) (lf 8117306064141126238228) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155659) (lf 3359055) (lf 936830091722686484) (lf 155659)) (node (lf 127005338443943) (lf 94565516541968) (lf 127005338443943) (lf 127005338443943)) (node (lf 1663173) (lf 8265096221399022469198) (lf 1663173) (lf 1663173)) (node (lf 7181262891) (lf 909834889686761540) (lf 7181262891) (lf 7181262891))) (node (node (lf 5033271307) (lf 107212852920336) (lf 9002857874867945439268) (lf 5033271307)) (node (lf 3020201997) (lf 113260167282716) (lf 3020201997) (lf 3020201997)) (node (lf 8929206032956583854226) (lf 909801897895477256) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1135043461982863588) (lf 1044956072647655516) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10182981046450943836164) (lf 107213927350316) (lf 936857579513495608) (lf 10182981046450943836164)) (node (lf 65424767508531) (lf 981877085260431400) (lf 65424767508531) (lf 65424767508531)) (node (lf 9224371956933029675210) (lf 846758100181942292) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980353213) (lf 990866690986672136) (lf 16980353213) (lf 16980353213))) (node (node (lf 8117288054694580748428) (lf 113262784806990) (lf 9003056051943247773766) (lf 8117288054694580748428)) (node (lf 516143) (lf 116560447045686) (lf 516143) (lf 516143)) (node (lf 1892581) (lf 1004417077253636134) (lf 1892581) (lf 1892581)) (node (lf 3277077) (lf 9002812825677532119052) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597587) (lf 3391835) (lf 8117450179329202356244) (lf 1597587)) (node (lf 7046766631) (lf 917520) (lf 7046766631) (lf 7046766631)) (node (lf 44535523139655) (lf 963886876006727764) (lf 44535523139655) (lf 44535523139655)) (node (lf 1876141) (lf 1098986069003329604) (lf 1876141) (lf 1876141))) (node (node (lf 9887652997286160605194) (lf 116561319460880) (lf 8560280132286187012132) (lf 9887652997286160605194)) (node (lf 3154436111) (lf 8043708243428550230044) (lf 3154436111) (lf 3154436111)) (node (lf 14295916693) (lf 1099000913752653832) (lf 14295916693) (lf 14295916693)) (node (lf 16577781943) (lf 7453115184498247565320) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237127) (lf 13087801408) (lf 7674728343549600366652) (lf 1237127)) (node (lf 33539064487979) (lf 11543642156) (lf 33539064487979) (lf 33539064487979)) (node (lf 12839492374438441861204) (lf 1004418175557320724) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2105535) (lf 8117459179931387346952) (lf 2105535) (lf 2105535))) (node (node (lf 1826977) (lf 1008923977362178134) (lf 9003056057440805912656) (lf 1826977)) (node (lf 680003) (lf 116562057658446) (lf 680003) (lf 680003)) (node (lf 7852597349) (lf 936853737262678058) (lf 7852597349) (lf 7852597349)) (node (lf 3162407) (lf 7305793435686459179020) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221568645) (lf 3309923) (lf 8560226080294565445652) (lf 13221568645)) (node (lf 128104447402121) (lf 1008919572671741968) (lf 128104447402121) (lf 128104447402121)) (node (lf 8781650092566125265038) (lf 9150593986731289870426) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13577380161132323209296) (lf 1098987168514957382) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 13892706443) (lf 837759151358033948) (lf 8560136020396645777450) (lf 13892706443)) (node (lf 7583686697) (lf 9298167905236374257692) (lf 7583686697) (lf 7583686697)) (node (lf 1761367) (lf 860290892316508172) (lf 1761367) (lf 1761367)) (node (lf 8389615707) (lf 8117233999950018412552) (lf 8389615707) (lf 8389615707))) (node (node (lf 3959660571) (lf 954870335600754742) (lf 8560280145480326545468) (lf 3959660571)) (node (lf 9224227823600260169882) (lf 8043735273822407524396) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980353237) (lf 882795693293994020) (lf 16980353237) (lf 16980353237)) (node (lf 8658034801) (lf 6051198665889813790732) (lf 8658034801) (lf 8658034801))) (node (node (lf 1319069) (lf 138549404860528) (lf 1319069) (lf 1319069)) (node (lf 1035945575865442498) (lf 138553498501216) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1892455) (lf 1004423675128807474) (lf 1892455) (lf 1892455)) (node (lf 3277107) (lf 8560280119092047478796) (lf 3277107) (lf 3277107)))) (node (node (node (lf 10134560903) (lf 3424633) (lf 9002812838871671652388) (lf 10134560903)) (node (lf 102815948431499) (lf 1135030259721961488) (lf 102815948431499) (lf 102815948431499)) (node (lf 50033618231379) (lf 1004384089891045384) (lf 50033618231379) (lf 50033618231379)) (node (lf 9224480056519836713138) (lf 1004418179583852624) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5570207763) (lf 11275624488) (lf 8560226096787239862322) (lf 5570207763)) (node (lf 11216124835160998084624) (lf 119858042454056) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 16711950551) (lf 1004418175020449804) (lf 16711950551) (lf 16711950551)) (node (lf 14020102025499227619388) (lf 8560036922513145774088) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 18143888187405) (lf 1135014320964337722) (lf 9002956971651933814852) (lf 18143888187405)) (node (lf 103916399599773) (lf 11677859886) (lf 103916399599773) (lf 103916399599773)) (node (lf 12987084341976450695200) (lf 1044957720103157796) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3293443) (lf 7305649320498383061004) (lf 3293443) (lf 3293443))) (node (node (lf 10773348923201055662114) (lf 864783491727163408) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1477237857751433224) (lf 927847083871420480) (lf 1477237857751433224) (lf 1477237857751433224)) (node (lf 8121098345) (lf 882808887433527356) (lf 8121098345) (lf 8121098345)) (node (lf 3293509) (lf 6936723450620822208532) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138821) (lf 3162451) (lf 1098959680723943444) (lf 1138821)) (node (lf 6715398561535624495238) (lf 954858784151683088) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1663117) (lf 8265105228598277226574) (lf 1663117) (lf 1663117)) (node (lf 1925323) (lf 936856487451033668) (lf 1925323) (lf 1925323))) (node (node (lf 10403029131) (lf 107214061027344) (lf 7453376408669798318116) (lf 10403029131)) (node (lf 95119232770189) (lf 123155772080156) (lf 95119232770189) (lf 95119232770189)) (node (lf 64327672045651) (lf 1004417075240370184) (lf 64327672045651) (lf 64327672045651)) (node (lf 1135043461982748884) (lf 1098999263142862940) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 1243039678521843716) (lf 878304193596047406) (lf 936859778536783928) (lf 1243039678521843716)) (node (lf 1107989974220161174) (lf 95669054717996) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9224371956382669815962) (lf 1004410478975811604) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056879) (lf 7674692286165279014920) (lf 1056879) (lf 1056879))) (node (node (lf 8117414157133615890572) (lf 963886881576763476) (lf 9002947967751213940810) (lf 8117414157133615890572)) (node (lf 1564847) (lf 116560715481146) (lf 1564847) (lf 1564847)) (node (lf 1876131) (lf 1004423674323501094) (lf 1876131) (lf 1876131)) (node (lf 3391773) (lf 909804095509299212) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1409359877) (lf 3277149) (lf 7674737328758622568468) (lf 1409359877)) (node (lf 3825541157) (lf 954865381221548048) (lf 3825541157) (lf 3825541157)) (node (lf 100949364644900102929432590) (lf 1008922872280514644) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584211023) (lf 936857586962661446) (lf 7584211023) (lf 7584211023))) (node (node (lf 11610988683) (lf 119859854393360) (lf 8560136018197622521894) (lf 11610988683)) (node (lf 131403384938639) (lf 8043735265026314502172) (lf 131403384938639) (lf 131403384938639)) (node (lf 117112149942421) (lf 738667311078342668) (lf 117112149942421) (lf 117112149942421)) (node (lf 70926621122617) (lf 8559919828922833928200) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 12282159239) (lf 14362894422) (lf 9002893916859104002108) (lf 12282159239)) (node (lf 94905178124557991190806554) (lf 7600878308063751618604) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 139103322218715) (lf 1044957719029415956) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056383) (lf 7748542312855034740744) (lf 2056383) (lf 2056383))) (node (node (lf 1826971) (lf 1008926174237950042) (lf 9003056064037875679324) (lf 1826971)) (node (lf 1728707) (lf 13825343566) (lf 1728707) (lf 1728707)) (node (lf 7852564517) (lf 1004423674591936554) (lf 7852564517) (lf 7852564517)) (node (lf 3309863) (lf 8560181039900245147660) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074183301) (lf 3457387) (lf 9002956945263654748180) (lf 11074183301)) (node (lf 1044928033423917192) (lf 981901273039798288) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7583965263) (lf 1117015860944175200) (lf 7583965263) (lf 7583965263)) (node (lf 7986896979) (lf 1004417079669555274) (lf 7986896979) (lf 7986896979))) (node (node (lf 927837190347636870) (lf 954852741669879836) (lf 7674737340853250474026) (lf 927837190347636870)) (node (lf 4362444841) (lf 94569274638376) (lf 4362444841) (lf 4362444841)) (node (lf 12618104422856248573974) (lf 882782499154460684) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980599019) (lf 6567779555349635563528) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537361555) (lf 100066497790006) (lf 8117459212916736180292) (lf 10537361555)) (node (lf 68723839311931) (lf 8265105209906579554348) (lf 68723839311931) (lf 68723839311931)) (node (lf 1826911) (lf 909832139095752740) (lf 1826911) (lf 1826911)) (node (lf 8657838145) (lf 7231790286609372577804) (lf 8657838145) (lf 8657838145))) (node (node (lf 1843361) (lf 10469212176) (lf 1843361) (lf 1843361)) (node (lf 8486466157489704943750) (lf 8043735279319965663286) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040927463) (lf 1099000916571226162) (lf 16040927463) (lf 16040927463)) (node (lf 3277113) (lf 6272631656766815633428) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13355835527) (lf 3219847) (lf 936838887815708708) (lf 13355835527)) (node (lf 8633913991695816810658) (lf 7822176177757792567324) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 102157552558725185994768402) (lf 860278797419986952) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 68727597867093) (lf 1044949475577888848) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10134659219) (lf 927848736896958504) (lf 9003056040948131495986) (lf 10134659219)) (node (lf 11289920815357025861650) (lf 7600923341861002149928) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1843413) (lf 1044912086343999500) (lf 1843413) (lf 1843413)) (node (lf 16980599029) (lf 7305676339897124077576) (lf 16980599029) (lf 16980599029))) (node (node (lf 51131384569869) (lf 105564055928896) (lf 7674755370644922777670) (lf 51131384569869)) (node (lf 139101174472877) (lf 8265006131814288850990) (lf 139101174472877) (lf 139101174472877)) (node (lf 17248821469) (lf 860285396503117862) (lf 17248821469) (lf 17248821469)) (node (lf 3211529) (lf 8117306059743079727116) (lf 3211529) (lf 3211529))) (node (node (lf 95119098552453) (lf 1008898681950502928) (lf 95119098552453) (lf 95119098552453)) (node (lf 12175328513094792527882) (lf 954868681635692608) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 108807751488355205487820840) (lf 1004413780195098684) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3293511) (lf 7748380189865518874644) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1138823) (lf 3293523) (lf 7674692292762348781588) (lf 1138823)) (node (lf 8486322024707295297670) (lf 1135002771930857488) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14832771213) (lf 8265123242996786741326) (lf 14832771213) (lf 14832771213)) (node (lf 16846250187) (lf 1004418178778546244) (lf 16846250187) (lf 16846250187))) (node (node (lf 13624270987) (lf 107214597963792) (lf 8560181053094384680996) (lf 13624270987)) (node (lf 11611234445) (lf 7084387479601361141788) (lf 11611234445) (lf 11611234445)) (node (lf 64327135158293) (lf 990896930509520904) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986667575) (lf 5460866824533992112136) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537312389) (lf 963877534318641198) (lf 990906273405468728) (lf 10537312389)) (node (lf 66524816023607) (lf 100067101294636) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332555816989) (lf 909808493555867668) (lf 53332555816989) (lf 53332555816989)) (node (lf 974959) (lf 7305793433487435923464) (lf 974959) (lf 974959))) (node (node (lf 778267) (lf 1008922871206674467) (lf 8560280153176907939914) (lf 778267)) (node (lf 8657575993) (lf 113262583201856) (lf 8657575993) (lf 8657575993)) (node (lf 1892515) (lf 1098969576328912934) (lf 1892515) (lf 1892515)) (node (lf 3490079) (lf 1044912086343680012) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483134469) (lf 3375457) (lf 9002902902068126203924) (lf 2483134469)) (node (lf 57728185999397) (lf 981890277923356688) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912858267791) (lf 8265123247394833252438) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449731119) (lf 1004418178912763974) (lf 7449731119) (lf 7449731119))) (node (node (lf 774704907278172292) (lf 13087146000) (lf 8560226090190170095654) (lf 774704907278172292)) (node (lf 1071961176664227982) (lf 8043744272225569259548) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14832803989) (lf 1004393985764278284) (lf 14832803989) (lf 14832803989)) (node (lf 136905775554793) (lf 6272559592575707807752) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1237129) (lf 1597552) (lf 7674755365147364638780) (lf 1237129)) (node (lf 103916399583387) (lf 7822284272944942678060) (lf 103916399583387) (lf 103916399583387)) (node (lf 16980353243) (lf 860278799299035172) (lf 16980353243) (lf 16980353243)) (node (lf 1958111) (lf 8117504215927661133832) (lf 1958111) (lf 1958111))) (node (node (lf 1564815) (lf 1135026965952036954) (lf 1564815) (lf 1564815)) (node (lf 14295801989) (lf 14227996756) (lf 14295801989) (lf 14295801989)) (node (lf 15638241477) (lf 1004406082942500914) (lf 15638241477) (lf 15638241477)) (node (lf 3309867) (lf 9002920912068589207564) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1105927) (lf 3457393) (lf 747687701855387684) (lf 1105927)) (node (lf 1400875) (lf 981902372551442448) (lf 1400875) (lf 1400875)) (node (lf 62127843434513) (lf 122607492390962) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846332147) (lf 1004423676739420234) (lf 16846332147) (lf 16846332147))) (node (node (lf 2214731789) (lf 981870486713819164) (lf 9003001993354556440618) (lf 2214731789)) (node (lf 7583834157) (lf 7084333443002902364200) (lf 7583834157) (lf 7583834157)) (node (lf 16577650887) (lf 1004411577950584844) (lf 16577650887) (lf 16577650887)) (node (lf 16846315707) (lf 7305649318299359805448) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550627475) (lf 954865386523361338) (lf 8117477227315245695044) (lf 12550627475)) (node (lf 35738221912093) (lf 1008900882047959084) (lf 35738221912093) (lf 35738221912093)) (node (lf 778319) (lf 936838888822538276) (lf 778319) (lf 778319)) (node (lf 17249018081) (lf 7748299120674179547148) (lf 17249018081) (lf 17249018081))) (node (node (lf 352291) (lf 981870486713761808) (lf 352291) (lf 352291)) (node (lf 7047094343) (lf 9298023806540972556346) (lf 7047094343) (lf 7047094343)) (node (lf 16040911047) (lf 122608834625592) (lf 16040911047) (lf 16040911047)) (node (lf 3326269) (lf 7305649324896429572116) (lf 3326269) (lf 3326269)))) (node (node (node (lf 7305658333200028598407) (lf 3506557) (lf 1098968476816965668) (lf 7305658333200028598407)) (node (lf 1417261) (lf 8043555121041219354652) (lf 1417261) (lf 1417261)) (node (lf 120410953392339) (lf 1004406080123928584) (lf 120410953392339) (lf 120410953392339)) (node (lf 13724936101522781798484) (lf 1098992666073096272) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12013723795) (lf 1008913530189774888) (lf 1044938474622779448) (lf 12013723795)) (node (lf 837769598262853778) (lf 9150449844055423057960) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1794139) (lf 738671709124853780) (lf 1794139) (lf 1794139)) (node (lf 17249050869) (lf 8117333079141820743688) (lf 17249050869) (lf 17249050869))) (node (node (lf 86322065875085) (lf 954876383787122766) (lf 8117504250012521594950) (lf 86322065875085)) (node (lf 1135012671898730668) (lf 927837188266770478) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 9445746397716005126304) (lf 860290894061338662) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3195149) (lf 7674593209172499939340) (lf 3195149) (lf 3195149))) (node (node (lf 8412490009117514285188) (lf 783720896249823248) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15772278987) (lf 8265123235300205346880) (lf 15772278987) (lf 15772278987)) (node (lf 1117020816129425576) (lf 1004418178241675324) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3457353) (lf 9002776801278559600660) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 155653) (lf 3260747) (lf 882786895388934164) (lf 155653)) (node (lf 88859811120682653817520134) (lf 954857684640038928) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14832771275) (lf 1135012667536048192) (lf 14832771275) (lf 14832771275)) (node (lf 1925227) (lf 891820491177246788) (lf 1925227) (lf 1925227))) (node (node (lf 92368171745412) (lf 3473791) (lf 7748479277853414228004) (lf 92368171745412)) (node (lf 24741897609229) (lf 783712104586002460) (lf 24741897609229) (lf 24741897609229)) (node (lf 8929206034056162730178) (lf 891787499385962504) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104933028069) (lf 1044957723190165586) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 7748434236364146507923) (lf 963864889196724268) (lf 1044942872669356088) (lf 7748434236364146507923)) (node (lf 1499191) (lf 954855487496159272) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357895706) (lf 1004396185324437524) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980549853) (lf 891787497708126216) (lf 16980549853) (lf 16980549853))) (node (node (lf 121506572181645) (lf 1008919577168183374) (lf 9002956972751445442630) (lf 121506572181645)) (node (lf 532543) (lf 1116988373153480750) (lf 532543) (lf 532543)) (node (lf 942183) (lf 1004411579695415334) (lf 942183) (lf 942183)) (node (lf 3490065) (lf 7748398199865981878284) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1335435) (lf 3473751) (lf 7305793440084505690132) (lf 1335435)) (node (lf 57727112241189) (lf 14227767312) (lf 57727112241189) (lf 57727112241189)) (node (lf 1810573) (lf 1135020364117442638) (lf 1810573) (lf 1810573)) (node (lf 1925293) (lf 1044942872669577284) (lf 1925293) (lf 1925293))) (node (node (lf 24740957921293) (lf 113260637044752) (lf 8560226089090658467876) (lf 24740957921293)) (node (lf 846771849111306380) (lf 864776897878818844) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14832804051) (lf 1044957718224109576) (lf 14832804051) (lf 14832804051)) (node (lf 16577880279) (lf 6936606350433440595976) (lf 16577880279) (lf 16577880279))) (node (node (lf 1237015) (lf 1135014320159031342) (lf 1098993765584617528) (lf 1237015)) (node (lf 1405189058262908968) (lf 117659287601196) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 53332555767837) (lf 936830092729516052) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105591) (lf 9002893888271801679880) (lf 2105591) (lf 2105591))) (node (node (lf 1319063) (lf 1117009268907638868) (lf 9002956978249003581520) (lf 1319063)) (node (lf 565315) (lf 12885819456) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 891817740988891178) (lf 1990819) (lf 1990819)) (node (lf 3260709) (lf 7748479264659274694668) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9463472261) (lf 3514795) (lf 9002920916466635718676) (lf 9463472261)) (node (lf 57728185999369) (lf 954876376337989648) (lf 57728185999369) (lf 57728185999369)) (node (lf 8781650092566125297862) (lf 9298167937122211463254) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040714415) (lf 1044943972181205062) (lf 16040714415) (lf 16040714415))) (node (node (lf 5301723147) (lf 13087506460) (lf 7231970447087142141994) (lf 5301723147)) (node (lf 7583686701) (lf 9298140883638609985564) (lf 7583686701) (lf 7583686701)) (node (lf 134705007206549) (lf 1004400582834143244) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712114409) (lf 7453151213295266594824) (lf 16712114409) (lf 16712114409))) (node (node (lf 87970997764232) (lf 927841589735833654) (lf 9002947960054632546364) (lf 87970997764232)) (node (lf 9224227824150620029098) (lf 8043708252224643252268) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16980386013) (lf 860290893927120932) (lf 16980386013) (lf 16980386013)) (node (lf 8658067569) (lf 8560280116893024223240) (lf 8658067569) (lf 8658067569))) (node (node (lf 6509830173) (lf 1135030264486920288) (lf 6509830173) (lf 6509830173)) (node (lf 47834057990151) (lf 138553095848026) (lf 47834057990151) (lf 47834057990151)) (node (lf 16443547845) (lf 936846585403932722) (lf 16443547845) (lf 16443547845)) (node (lf 3162419) (lf 8117513225325939146764) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4765048839) (lf 3309941) (lf 7674611236765148987428) (lf 4765048839)) (node (lf 102816082665643) (lf 1135026961187029008) (lf 102816082665643) (lf 102816082665643)) (node (lf 15101206735) (lf 630578720997998600) (lf 15101206735) (lf 15101206735)) (node (lf 16846315731) (lf 1099000918181838922) (lf 16846315731) (lf 16846315731))) (node (node (lf 1204243) (lf 107212853608476) (lf 7674737345251296985138) (lf 1204243)) (node (lf 7583834129) (lf 105564391079976) (lf 7583834129) (lf 7583834129)) (node (lf 15101255893) (lf 936825694683004940) (lf 15101255893) (lf 15101255893)) (node (lf 68727732084829) (lf 8560027915313891016712) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 8043618171440365453450) (lf 102265521045562) (lf 9002947964452679057476) (lf 8043618171440365453450)) (node (lf 106115557187757) (lf 105564793733166) (lf 106115557187757) (lf 106115557187757)) (node (lf 1843297) (lf 1004423674189283364) (lf 1843297) (lf 1843297)) (node (lf 3187075) (lf 738667308461096972) (lf 3187075) (lf 3187075))) (node (node (lf 1466531) (lf 783718697226534928) (lf 1466531) (lf 1466531)) (node (lf 7046995977) (lf 9298167921729048674362) (lf 7046995977) (lf 7046995977)) (node (lf 9076870068535266164902) (lf 127558314950712) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178821) (lf 8560027921910960783380) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 286739) (lf 3440975) (lf 945837291111645204) (lf 286739)) (node (lf 100616656707719) (lf 1116987273641295888) (lf 100616656707719) (lf 100616656707719)) (node (lf 13624713357) (lf 954876378217087054) (lf 13624713357) (lf 13624713357)) (node (lf 13355992209000575352874) (lf 909834883244310596) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 5033287691) (lf 92369915805712) (lf 7305793448880598712356) (lf 5033287691)) (node (lf 4094009357) (lf 116558702215196) (lf 4094009357) (lf 4094009357)) (node (lf 8929206034056095482002) (lf 1004413776705437704) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1135043461982863572) (lf 1044956066809110620) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1243039678521843730) (lf 11678277678) (lf 945864778902454328) (lf 1243039678521843730)) (node (lf 100617327796375) (lf 1008898683024703528) (lf 100617327796375) (lf 100617327796375)) (node (lf 8191345281055680184474) (lf 1004406080929234964) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445872513900345000124) (lf 1044909887320424456) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8117414157133615939732) (lf 1135020366734786638) (lf 7748569370736682729546) (lf 8117414157133615939732)) (node (lf 1581247) (lf 12214730806) (lf 1581247) (lf 1581247)) (node (lf 1925349) (lf 945860936248999974) (lf 1925349) (lf 1925349)) (node (lf 3293461) (lf 846753699786588172) (lf 3293461) (lf 3293461)))) (node (node (node (lf 7158066364012550996100) (lf 3490139) (lf 8560172037099036901396) (lf 7158066364012550996100)) (node (lf 31338833174537) (lf 16643981328) (lf 31338833174537) (lf 31338833174537)) (node (lf 61028197556295) (lf 8265123246295321624660) (lf 61028197556295) (lf 61028197556295)) (node (lf 2072749) (lf 1099000917779185732) (lf 2072749) (lf 2072749))) (node (node (lf 9887652997285959254020) (lf 117658683621392) (lf 9002812839971183280166) (lf 9887652997285959254020)) (node (lf 7449468967) (lf 8265069172313467502620) (lf 7449468967) (lf 7449468967)) (node (lf 134705007206611) (lf 666609717040283660) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577650871) (lf 7674476113383164837896) (lf 16577650871) (lf 16577650871))) (node (node (lf 1499287) (lf 13826023502) (lf 7748515319844572790844) (lf 1499287)) (node (lf 94902964506261946789871642) (lf 136350985551916) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 12839366271999406669852) (lf 990873288258060308) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2056439) (lf 8560181037701221892104) (lf 2056439) (lf 2056439))) (node (node (lf 1269911) (lf 117658683834454) (lf 8560280157574954451026) (lf 1269911)) (node (lf 1614019) (lf 117661569302606) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 936842187357421610) (lf 7047258181) (lf 7047258181)) (node (lf 3211559) (lf 7674728317161321299980) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000375941) (lf 3342691) (lf 9002947938064399990804) (lf 10000375941)) (node (lf 128104447385737) (lf 113257214492688) (lf 128104447385737) (lf 128104447385737)) (node (lf 8781650092016033906830) (lf 9298167939321234718810) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1990771) (lf 1099000917913403462) (lf 1990771) (lf 1990771))) (node (node (lf 11745222791) (lf 878304192388087836) (lf 7305793452179133595690) (lf 11745222791)) (node (lf 4362461201) (lf 1134992876326748188) (lf 4362461201) (lf 4362461201)) (node (lf 65426780905495) (lf 846753702135431180) (lf 65426780905495) (lf 65426780905495)) (node (lf 8389615675) (lf 8559955857719852957704) (lf 8389615675) (lf 8389615675))) (node (node (lf 6107144219) (lf 963877534855512118) (lf 9003002003250161090620) (lf 6107144219)) (node (lf 1548349) (lf 8265096202707324796972) (lf 1548349) (lf 1548349)) (node (lf 14832803997) (lf 1004410480049553444) (lf 14832803997) (lf 14832803997)) (node (lf 8658034785) (lf 6272559594774731063308) (lf 8658034785) (lf 8658034785))) (node (node (lf 12953329821) (lf 138551552344176) (lf 12953329821) (lf 12953329821)) (node (lf 963883583311200390) (lf 16643981424) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7047274567) (lf 1044932977064927282) (lf 7047274567) (lf 7047274567)) (node (lf 3309875) (lf 9003001976861882023948) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11208302727) (lf 3449251) (lf 846766893926121508) (lf 11208302727)) (node (lf 129205167038635) (lf 136347495825424) (lf 129205167038635) (lf 129205167038635)) (node (lf 63228026216531) (lf 860277697908342792) (lf 63228026216531) (lf 63228026216531)) (node (lf 2007157) (lf 990906280049344592) (lf 2007157) (lf 2007157))) (node (node (lf 5570224147) (lf 13087604776) (lf 9002947954557074407474) (lf 5570224147)) (node (lf 1466419) (lf 123156577386536) (lf 1466419) (lf 1466419)) (node (lf 1843415) (lf 990868890211549196) (lf 1843415) (lf 1843415)) (node (lf 114852675792889672658288700) (lf 6567806576947399835656) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 33537050976269) (lf 927847087293972544) (lf 8560280149878373056580) (lf 33537050976269)) (node (lf 139100906021037) (lf 138550143057966) (lf 139100906021037) (lf 139100906021037)) (node (lf 106390194929471084095471648) (lf 1098968476817285156) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3318163) (lf 7453223273088327909388) (lf 3318163) (lf 3318163))) (node (node (lf 88255274378863047984037892) (lf 927833887449874448) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 58829979639883) (lf 7896161332227578953792) (lf 58829979639883) (lf 58829979639883)) (node (lf 66528037642281) (lf 1004410481660166204) (lf 66528037642281) (lf 66528037642281)) (node (lf 3342661) (lf 7231871355800711905300) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204357) (lf 3195219) (lf 7231970434992514236436) (lf 1204357)) (node (lf 8486322024707362447522) (lf 1008901980485435408) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1712325) (lf 963883577471844430) (lf 1712325) (lf 1712325)) (node (lf 1925291) (lf 936856481008582724) (lf 1925291) (lf 1925291))) (node (node (lf 11476770955) (lf 1335312) (lf 7674737337554715590692) (lf 11476770955)) (node (lf 11611234469) (lf 10469900316) (lf 11611234469) (lf 11611234469)) (node (lf 51132995624981) (lf 945830694914506760) (lf 51132995624981) (lf 51132995624981)) (node (lf 2023543) (lf 1099000919389798492) (lf 2023543) (lf 2023543))) (node (node (lf 10537312403) (lf 878307492130979886) (lf 990902974870536248) (lf 10537312403)) (node (lf 1107989974220062870) (lf 7084333445201925619756) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1810525) (lf 891817739512496148) (lf 1810525) (lf 1810525)) (node (lf 1056863) (lf 7748479262460251439112) (lf 1056863) (lf 1056863))) (node (node (lf 270359) (lf 981901273039798307) (lf 8117513259410799607882) (lf 270359)) (node (lf 1581121) (lf 12483166266) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 1044940128051331110) (lf 1925351) (lf 1925351)) (node (lf 3522845) (lf 936825693676175372) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483101701) (lf 3293533) (lf 7748524305053594992660) (lf 2483101701)) (node (lf 2751766537) (lf 102262098051088) (lf 2751766537) (lf 2751766537)) (node (lf 114912858300615) (lf 9150593983432754987092) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584210991) (lf 936857580520210502) (lf 7584210991) (lf 7584210991))) (node (node (lf 10537246853) (lf 123156241842192) (lf 7674728331454972461094) (lf 10537246853)) (node (lf 855780147877691534) (lf 8265096193911231774748) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134704470319253) (lf 1004392886252634124) (lf 134704470319253) (lf 134704470319253)) (node (lf 66528306077753) (lf 9002641686692668473352) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14429905047) (lf 14631329882) (lf 7674737350748855124028) (lf 14429905047)) (node (lf 103916399648939) (lf 8264961094718503436332) (lf 103916399648939) (lf 103916399648939)) (node (lf 123709890977949) (lf 1098983322371915796) (lf 123709890977949) (lf 123709890977949)) (node (lf 2023663) (lf 8117477194329896861704) (lf 2023663) (lf 2023663))) (node (node (lf 1237135) (lf 1008926176385433690) (lf 1237135) (lf 1237135)) (node (lf 1613893) (lf 117661971955796) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 1044940128319766570) (lf 6778560549) (lf 6778560549)) (node (lf 3162411) (lf 7674755338759085572108) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221666949) (lf 3506539) (lf 8560280123490093989908) (lf 13221666949)) (node (lf 1044928033423917192) (lf 1008922871206674448) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5436465169) (lf 1135030259722092640) (lf 5436465169) (lf 5436465169)) (node (lf 8255332435) (lf 945866978798223434) (lf 8255332435) (lf 8255332435))) (node (node (lf 1140973577) (lf 954870333855924252) (lf 8560181056392919564330) (lf 1140973577)) (node (lf 3020234769) (lf 7084324435803647606824) (lf 3020234769) (lf 3020234769)) (node (lf 14430134471) (lf 1004410478438940684) (lf 14430134471) (lf 14430134471)) (node (lf 16980599003) (lf 738665109437841416) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537361547) (lf 107214598438966) (lf 8560181070686570725444) (lf 10537361547)) (node (lf 33539064438813) (lf 8265123224305089069100) (lf 33539064438813) (lf 33539064438813)) (node (lf 794719) (lf 909817291058266148) (lf 794719) (lf 794719)) (node (lf 17249050873) (lf 7305577262904345001996) (lf 17249050873) (lf 17249050873))) (node (node (lf 15101075617) (lf 864776894657298448) (lf 15101075617) (lf 15101075617)) (node (lf 5436399685) (lf 8043744286519220420662) (lf 5436399685) (lf 5436399685)) (node (lf 16577798375) (lf 107764957872184) (lf 16577798375) (lf 16577798375)) (node (lf 3359035) (lf 738671706507608084) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208417415) (lf 3375485) (lf 945846087204667428) (lf 11208417415)) (node (lf 8633859947400709554314) (lf 9297915703657241051164) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 102158438002440724053245970) (lf 1004393985495842824) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13724936103172250681444) (lf 1044949469739343952) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10403094675) (lf 954870334661230632) (lf 882808885621522488) (lf 10403094675)) (node (lf 133603213631667) (lf 7822284270745919422504) (lf 133603213631667) (lf 133603213631667)) (node (lf 2040021) (lf 1044957718492545036) (lf 2040021) (lf 2040021)) (node (lf 139105067245757) (lf 7453250292487068925960) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 85835946946058649289785356) (lf 107215269527616) (lf 7748542346939895201862) (lf 85835946946058649289785356)) (node (lf 139101174472861) (lf 864786793483468846) (lf 139101174472861) (lf 139101174472861)) (node (lf 15101304993) (lf 1004400584578973734) (lf 15101304993) (lf 15101304993)) (node (lf 3227913) (lf 8560027917512914272268) (lf 3227913) (lf 3227913))) (node (node (lf 125905692598437) (lf 92366493253648) (lf 125905692598437) (lf 125905692598437)) (node (lf 12175328519691862294538) (lf 9150539929242110165056) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 136904835915945) (lf 936853738470637628) (lf 136904835915945) (lf 136904835915945)) (node (lf 3342663) (lf 9002758786880050085908) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204359) (lf 3342675) (lf 7748479269057321205780) (lf 1204359)) (node (lf 1384489) (lf 12214255632) (lf 1384489) (lf 1384489)) (node (lf 1712269) (lf 9298140911126400680014) (lf 1712269) (lf 1712269)) (node (lf 16846250155) (lf 990899682979577924) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476885643) (lf 102265520603152) (lf 7674755351953225105444) (lf 11476885643)) (node (lf 103915460010125) (lf 8264979100320919928860) (lf 103915460010125) (lf 103915460010125)) (node (lf 64327672045637) (lf 990866691188293640) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130803) (lf 6051162634893771505672) (lf 16712130803) (lf 16712130803))) (node (node (lf 14295474325) (lf 981891932828155950) (lf 1044949469739221048) (lf 14295474325)) (node (lf 66524279136297) (lf 102266124582956) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718605909) (lf 909808494965243924) (lf 68725718605909) (lf 68725718605909)) (node (lf 974943) (lf 7674728314962298044424) (lf 974943) (lf 974943))) (node (node (lf 188431) (lf 1008922875703066708) (lf 9003002010946742485066) (lf 188431)) (node (lf 96718788228421268288241696) (lf 116561118134336) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990891) (lf 1099000915765919782) (lf 1990891) (lf 1990891)) (node (lf 3522847) (lf 1098955282677432332) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630618117) (lf 3408225) (lf 7674755343157132083220) (lf 4630618117)) (node (lf 57727112224777) (lf 1008911876090232848) (lf 57727112224777) (lf 57727112224777)) (node (lf 131405532717255) (lf 981902374027870294) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943823) (lf 990900782491205702) (lf 16040943823) (lf 16040943823))) (node (node (lf 1171471) (lf 136352529055760) (lf 9002947947960004640806) (lf 1171471)) (node (lf 8781505959233624260750) (lf 8265105201110486532124) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16443416773) (lf 860280996711710732) (lf 16443416773) (lf 16443416773)) (node (lf 16712130805) (lf 666607515399782408) (lf 16712130805) (lf 16712130805))) (node (node (lf 10805747849) (lf 16912769148) (lf 8560199080687033729084) (lf 10805747849)) (node (lf 138001394393259) (lf 7896071249239915102252) (lf 138001394393259) (lf 138001394393259)) (node (lf 14832853149) (lf 1004393987374891044) (lf 14832853149) (lf 14832853149)) (node (lf 1958079) (lf 8560226073697495678984) (lf 1958079) (lf 1958079))) (node (node (lf 1826959) (lf 123156241973344) (lf 1826959) (lf 1826959)) (node (lf 1026937276495052932) (lf 138552693194836) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638241445) (lf 882803389875388466) (lf 15638241445) (lf 15638241445)) (node (lf 3326251) (lf 7748569336651822268428) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2617319431) (lf 3482023) (lf 6936723459416915230756) (lf 2617319431)) (node (lf 25841543503883) (lf 1008923970718318608) (lf 25841543503883) (lf 25841543503883)) (node (lf 7584096337) (lf 105015306608690) (lf 7584096337) (lf 7584096337)) (node (lf 16443662547) (lf 1044946177043005514) (lf 16443662547) (lf 16443662547))) (node (node (lf 5435957261) (lf 981874339434151964) (lf 1098976173398360114) (lf 5435957261)) (node (lf 7583670289) (lf 783718701655769128) (lf 7583670289) (lf 7583670289)) (node (lf 14430036119) (lf 909832137485139980) (lf 14430036119) (lf 14430036119)) (node (lf 16846250203) (lf 7453223270889304653832) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698111123) (lf 963877535123947578) (lf 9002920942854914785348) (lf 14698111123)) (node (lf 68723839311917) (lf 9150593961442522431532) (lf 68723839311917) (lf 68723839311917)) (node (lf 1843423) (lf 1004417077119418404) (lf 1843423) (lf 1843423)) (node (lf 17249018049) (lf 8117234002149041668108) (lf 17249018049) (lf 17249018049))) (node (node (lf 417827) (lf 1008892084880637968) (lf 417827) (lf 417827)) (node (lf 5436399625) (lf 7896134307331279798330) (lf 5436399625) (lf 5436399625)) (node (lf 16040911015) (lf 111057050353720) (lf 16040911015) (lf 16040911015)) (node (lf 3350935) (lf 7453223277486374420500) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122313) (lf 3539325) (lf 7231970443788607258660) (lf 1122313)) (node (lf 3020251173) (lf 8264916049926136627228) (lf 3020251173) (lf 3020251173)) (node (lf 133605361361107) (lf 882810539452432392) (lf 133605361361107) (lf 133605361361107)) (node (lf 13724936103172250566740) (lf 1099000918584492112) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 14161207443) (lf 878297596391964716) (lf 891820483057057848) (lf 14161207443)) (node (lf 1089973376620322978) (lf 8265069178910537269288) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 51133398278219) (lf 1004392886789505044) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224719069) (lf 8560054936911655288840) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 103914386186389) (lf 963883580894396494) (lf 8560226107782356140102) (lf 103914386186389)) (node (lf 1135012671898730652) (lf 954858786031042606) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 843877) (lf 882810541465698342) (lf 843877) (lf 843877)) (node (lf 3244301) (lf 6936741460621285212172) (lf 3244301) (lf 3244301))) (node (node (lf 1026913085091496068) (lf 11543085072) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13893197963) (lf 981890279399964736) (lf 13893197963) (lf 13893197963)) (node (lf 128108541542568) (lf 990895278490615868) (lf 128108541542568) (lf 128108541542568)) (node (lf 3490121) (lf 7674647256766074994708) (lf 3490121) (lf 3490121)))))) (node (node (node (node (node (lf 90119) (lf 3293515) (lf 891794094777892884) (lf 90119)) (node (lf 100617059377319) (lf 963864884028997648) (lf 100617059377319) (lf 100617059377319)) (node (lf 1712331) (lf 7896161339924160348238) (lf 1712331) (lf 1712331)) (node (lf 7449960523) (lf 891820484734795844) (lf 7449960523) (lf 7449960523))) (node (node (lf 1138699) (lf 3506559) (lf 8117414159328276348964) (lf 1138699)) (node (lf 33538124898317) (lf 102265050841116) (lf 33538124898317) (lf 33538124898317)) (node (lf 8043744303020015894674) (lf 1004411577682149384) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905641205973) (lf 1098993765584724050) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1220629) (lf 963877534184423468) (lf 1098986069003108408) (lf 1220629)) (node (lf 31339772796967) (lf 9150539916047970631720) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003542139091) (lf 1004400583371014164) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980549821) (lf 936823494652919816) (lf 16980549821) (lf 16980549821))) (node (node (lf 121508719730837) (lf 1008919579315667022) (lf 8560280150977884684358) (lf 121508719730837)) (node (lf 516155) (lf 1135002771931398190) (lf 516155) (lf 516155)) (node (lf 942187) (lf 1004413778718703654) (lf 942187) (lf 942187)) (node (lf 3178773) (lf 8560054939110678544396) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597579) (lf 3490135) (lf 7674728321559367811092) (lf 1597579)) (node (lf 3825541159) (lf 14630469648) (lf 3825541159) (lf 3825541159)) (node (lf 990906280788394124) (lf 8043744303011894837332) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 2072805) (lf 1044957722250641476) (lf 2072805) (lf 2072805))) (node (node (lf 9887580933094851559428) (lf 113262784528400) (lf 9002947946860493013028) (lf 9887580933094851559428)) (node (lf 1433647) (lf 9298023790048298139676) (lf 1433647) (lf 1433647)) (node (lf 14295916741) (lf 1098983321566609416) (lf 14295916741) (lf 14295916741)) (node (lf 16577880247) (lf 7231754255613330292744) (lf 16577880247) (lf 16577880247))) (node (node (lf 5838921751) (lf 13087719478) (lf 1098999263142838328) (lf 5838921751)) (node (lf 1405189058732695592) (lf 119858310889516) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 68725987057693) (lf 1004417076045676564) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105583) (lf 7674737322161552801800) (lf 2105583) (lf 2105583))) (node (node (lf 1319055) (lf 981902377450422358) (lf 8560280156475442823248) (lf 1319055)) (node (lf 581699) (lf 136352327729216) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 909832139498405930) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309861) (lf 8117414146134136815628) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000343173) (lf 3539297) (lf 7748569341049868779540) (lf 10000343173)) (node (lf 92919941079177) (lf 963883575726948368) (lf 92919941079177) (lf 92919941079177)) (node (lf 8191291231262545068174) (lf 1117010363386036310) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1076488969238724782) (lf 1044957722384859206) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 5301723143) (lf 819744752848519196) (lf 7305757423382114566186) (lf 5301723143)) (node (lf 4362461225) (lf 1008892085954936860) (lf 4362461225) (lf 4362461225)) (node (lf 134704470204565) (lf 76972189745164) (lf 134704470204565) (lf 134704470204565)) (node (lf 17249018089) (lf 7674512142180183867400) (lf 17249018089) (lf 17249018089))) (node (node (lf 1269787) (lf 927848737836482614) (lf 8560235109484052758588) (lf 1269787)) (node (lf 9224227824150620029082) (lf 8265069181109560524844) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101304989) (lf 1004406082002976804) (lf 15101304989) (lf 15101304989)) (node (lf 8658067553) (lf 9003001974662858768392) (lf 8658067553) (lf 8658067553))) (node (node (lf 6509830161) (lf 136350381572208) (lf 6509830161) (lf 6509830161)) (node (lf 98531217821735768159698950) (lf 15033303136) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16443547813) (lf 1004417078058942514) (lf 16443547813) (lf 16443547813)) (node (lf 3195187) (lf 8560235083095773691916) (lf 3195187) (lf 3195187)))) (node (node (node (lf 79187223900077411688054791) (lf 3342709) (lf 801730897383931940) (lf 79187223900077411688054791)) (node (lf 96218878664843) (lf 123152819290128) (lf 96218878664843) (lf 96218878664843)) (node (lf 15034097870) (lf 1004379691844468744) (lf 15034097870) (lf 15034097870)) (node (lf 16846315699) (lf 945870283775557712) (lf 16846315699) (lf 16846315699))) (node (node (lf 1812111379) (lf 1134996726765027356) (lf 9002902918560800620594) (lf 1812111379)) (node (lf 11215908652483279650832) (lf 116559507521576) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 16711868629) (lf 1004417075508805644) (lf 16711868629) (lf 16711868629)) (node (lf 68727329235005) (lf 9002749773083725561864) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1286173) (lf 107214866874426) (lf 8117513256112264724548) (lf 1286173)) (node (lf 106115557187741) (lf 116559910174766) (lf 106115557187741) (lf 106115557187741)) (node (lf 12987084341976450695248) (lf 1044940127917113380) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3219847) (lf 6936714439023520940044) (lf 3219847) (lf 3219847))) (node (node (lf 1351717) (lf 11274616848) (lf 1351717) (lf 1351717)) (node (lf 7047094281) (lf 1116994970223247418) (lf 7047094281) (lf 7047094281)) (node (lf 1908841) (lf 134155384815672) (lf 1908841) (lf 1908841)) (node (lf 3227973) (lf 9002749779680795328532) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457359) (lf 990873288056438804) (lf 77978150488493595035746308)) (node (lf 127005875314855) (lf 11677319184) (lf 127005875314855) (lf 127005875314855)) (node (lf 1810635) (lf 9298113889528636407886) (lf 1810635) (lf 1810635)) (node (lf 1958123) (lf 1004413780731969604) (lf 1958123) (lf 1958123))) (node (node (lf 5033517067) (lf 107213658325008) (lf 7674728330355460833316) (lf 5033517067)) (node (lf 33538124849165) (lf 117658213859356) (lf 33538124849165) (lf 33538124849165)) (node (lf 1744981) (lf 936853734980976648) (lf 1744981) (lf 1744981)) (node (lf 1117027414004498644) (lf 1044957723861254236) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1243039678052057092) (lf 13087653934) (lf 1044943972181000248) (lf 1243039678052057092)) (node (lf 855784546461073558) (lf 1116985074618597416) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9224371956933029675162) (lf 882810540257738772) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056891) (lf 7231970428395444469768) (lf 1056891) (lf 1056891))) (node (node (lf 8117414157133615939724) (lf 1135020368882270286) (lf 8117504252211544850506) (lf 8117414157133615939724)) (node (lf 1564859) (lf 138550679928886) (lf 1564859) (lf 1564859)) (node (lf 1990885) (lf 1004418176765280294) (lf 1990885) (lf 1990885)) (node (lf 3326229) (lf 882782497342423052) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1089541) (lf 3178845) (lf 9002893894868871446548) (lf 1089541)) (node (lf 57728185999399) (lf 16912449552) (lf 57728185999399) (lf 57728185999399)) (node (lf 100948774286038799349235726) (lf 981901274516242516) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 138554170441900) (lf 909835982755938374) (lf 138554170441900) (lf 138554170441900))) (node (node (lf 9887652997286160605188) (lf 117660831105040) (lf 936839987327336486) (lf 9887652997286160605188)) (node (lf 96218744414351) (lf 927827292662120476) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510330785941) (lf 1004384090159480844) (lf 121510330785941) (lf 121510330785941)) (node (lf 2039929) (lf 7748263089678137262088) (lf 2039929) (lf 2039929))) (node (node (lf 1761431) (lf 14228676692) (lf 8117450201319434911804) (lf 1761431)) (node (lf 94905178124558541550665754) (lf 138550008840236) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12839492372788973043740) (lf 1004423673115541524) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2056431) (lf 9002902895471056437256) (lf 2056431) (lf 2056431))) (node (node (lf 1269903) (lf 117660831318102) (lf 9003002015344788996178) (lf 1269903)) (node (lf 1630403) (lf 119860592590926) (lf 1630403) (lf 1630403)) (node (lf 7047258149) (lf 1004418177033715754) (lf 7047258149) (lf 7047258149)) (node (lf 3227943) (lf 8560172032700990390284) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074117765) (lf 3178857) (lf 8117513229723985657876) (lf 11074117765)) (node (lf 92919873962120) (lf 1135020364117164048) (lf 92919873962120) (lf 92919873962120)) (node (lf 1712209) (lf 1135026961187209306) (lf 1712209) (lf 1712209)) (node (lf 7852679251) (lf 936859785985917002) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892706439) (lf 927831143905607708) (lf 7674728333653995716650) (lf 13892706439)) (node (lf 7583834159) (lf 9298275991627431346204) (lf 7583834159) (lf 7583834159)) (node (lf 12618104422856248672326) (lf 1004406080392364044) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8255135803) (lf 9002677715489687502856) (lf 8255135803) (lf 8255135803))) (node (node (lf 3959644171) (lf 981884785264377910) (lf 9003056046445689634876) (lf 3959644171)) (node (lf 35738222026797) (lf 954857686519414828) (lf 35738222026797) (lf 35738222026797)) (node (lf 16980353181) (lf 891817740586237988) (lf 16980353181) (lf 16980353181)) (node (lf 8658034753) (lf 666609714423037964) (lf 8658034753) (lf 8658034753))) (node (node (lf 15100813469) (lf 756690501989793808) (lf 15100813469) (lf 15100813469)) (node (lf 1035941177349128326) (lf 16912449648) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7047274535) (lf 1044957721042681906) (lf 7047274535) (lf 7047274535)) (node (lf 3326259) (lf 9003056020057410568204) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13355786375) (lf 3539321) (lf 891802890870915108) (lf 13355786375)) (node (lf 102816082649227) (lf 138546787516432) (lf 102816082649227) (lf 102816082649227)) (node (lf 50033618214931) (lf 738665112055087112) (lf 50033618214931) (lf 50033618214931)) (node (lf 68727597867123) (lf 990906273606893648) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5570256915) (lf 878301994170105896) (lf 9002956961756329164850) (lf 5570256915)) (node (lf 11289920815357227327522) (lf 11275206696) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 2040023) (lf 1004423672578670604) (lf 2040023) (lf 2040023)) (node (lf 14020102025499227422780) (lf 6936741458422261956616) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 51129237020685) (lf 963875884313002048) (lf 9003002007648207601732) (lf 51129237020685)) (node (lf 139100906021021) (lf 837765195719196718) (lf 139100906021021) (lf 139100906021021)) (node (lf 12987084341976450596896) (lf 1099000915631702052) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3326211) (lf 7674584201973245181964) (lf 3326211) (lf 3326211))) (node (node (lf 10773348921001831055364) (lf 954855485616750608) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12175328519692063694914) (lf 8043735284817523802176) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7584161833) (lf 1004411581171810364) (lf 7584161833) (lf 7584161833)) (node (lf 3162439) (lf 7453232284685629177876) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335429) (lf 3227987) (lf 7305757411287486660628) (lf 1335429)) (node (lf 8486285992611741450374) (lf 95665028186128) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027366541) (lf 9150548944137946316878) (lf 14027366541) (lf 14027366541)) (node (lf 16040943819) (lf 1004417079266902084) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624254603) (lf 1597456) (lf 7748524313849688014884) (lf 13624254603)) (node (lf 103915460059277) (lf 136349911810076) (lf 103915460059277) (lf 103915460059277)) (node (lf 64327135158341) (lf 1004418174752014344) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121147479) (lf 1099005860212703327) (lf 8121147479) (lf 8121147479))) (node (node (lf 14295408787) (lf 927848737299611694) (lf 1098989367538040888) (lf 14295408787)) (node (lf 9076653868811560468630) (lf 783720900679024684) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555817045) (lf 891794096455729172) (lf 53332555817045) (lf 53332555817045)) (node (lf 1007727) (lf 8117414143935113560072) (lf 1007727) (lf 1007727))) (node (node (lf 778273) (lf 981901277938794580) (lf 8560235117180634153034) (lf 778273)) (node (lf 4362575929) (lf 136351925076026) (lf 4362575929) (lf 4362575929)) (node (lf 1990887) (lf 1044957720237375526) (lf 1990887) (lf 1990887)) (node (lf 3359007) (lf 945832893065134092) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630585349) (lf 3342685) (lf 8117459186528457113620) (lf 4630585349)) (node (lf 7046766629) (lf 1135009369000722448) (lf 7046766629) (lf 7046766629)) (node (lf 114912858300559) (lf 9298167936022699835476) (lf 114912858300559) (lf 114912858300559)) (node (lf 7449960527) (lf 1004417079401119814) (lf 7449960527) (lf 7449960527))) (node (node (lf 11610988677) (lf 123158389325840) (lf 7748515307749944885286) (lf 11610988677)) (node (lf 1071961176664260774) (lf 954848890426392604) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14832804037) (lf 860278797688422412) (lf 14832804037) (lf 14832804037)) (node (lf 13872528070710259515496) (lf 6051198663690790535176) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10134659209) (lf 15033983072) (lf 8117459208518689669180) (lf 10134659209)) (node (lf 103916399648923) (lf 819749697698054188) (lf 103916399648923) (lf 103916399648923)) (node (lf 14832853205) (lf 1098959680724262932) (lf 14832853205) (lf 14832853205)) (node (lf 2023647) (lf 9002920909869565952008) (lf 2023647) (lf 2023647))) (node (node (lf 1564823) (lf 119857707090010) (lf 1564823) (lf 1564823)) (node (lf 11953940565910645915652) (lf 119860995244116) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1908965) (lf 1044928579018416170) (lf 1908965) (lf 1908965)) (node (lf 3195179) (lf 7748542315054057996300) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221798021) (lf 3285391) (lf 9003001981259928535060) (lf 13221798021)) (node (lf 127554691580040) (lf 116555749425168) (lf 127554691580040) (lf 127554691580040)) (node (lf 62128917192783) (lf 9298276029010826690656) (lf 62128917192783) (lf 62128917192783)) (node (lf 7718199347) (lf 1004418179181199434) (lf 7718199347) (lf 7718199347))) (node (node (lf 1140957193) (lf 963859940924637212) (lf 8117504234619358806058) (lf 1140957193)) (node (lf 7583670313) (lf 774711502401011752) (lf 7583670313) (lf 7583670313)) (node (lf 16577650899) (lf 891817738975625228) (lf 16577650899) (lf 16577650899)) (node (lf 16980598971) (lf 6936714436824497684488) (lf 16980598971) (lf 16980598971))) (node (node (lf 12550643867) (lf 927843788759089210) (lf 9002902928456405270596) (lf 12550643867)) (node (lf 68723570860077) (lf 9150566939844758159404) (lf 68723570860077) (lf 68723570860077)) (node (lf 778331) (lf 1004413778584485924) (lf 778331) (lf 778331)) (node (lf 17249050849) (lf 7453151215494289850380) (lf 17249050849) (lf 17249050849))) (node (node (lf 303139) (lf 927827290380009488) (lf 303139) (lf 303139)) (node (lf 7047012421) (lf 8265123229802647207990) (lf 7047012421) (lf 7047012421)) (node (lf 15638257863) (lf 107758515421240) (lf 15638257863) (lf 15638257863)) (node (lf 3506491) (lf 6936714443421567451156) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13355901063) (lf 3391869) (lf 990882084149461028) (lf 13355901063)) (node (lf 8633913990596238000266) (lf 94568469331996) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 102158438020455122562727954) (lf 860280996443275272) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13724936103172250681428) (lf 1044957723055947856) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 12013707411) (lf 963877533915988008) (lf 891816085010481208) (lf 12013707411)) (node (lf 133602945163411) (lf 7896071247040891846696) (lf 133602945163411) (lf 133602945163411)) (node (lf 2040033) (lf 1098955282677751820) (lf 2040033) (lf 2040033)) (node (lf 16980599005) (lf 7674611221371986198536) (lf 16980599005) (lf 16980599005))) (node (node (lf 85837127663781805736280084) (lf 1116999922857476160) (lf 9002920943954426413126) (lf 85837127663781805736280084)) (node (lf 139100905906333) (lf 9150449847353957941294) (lf 139100905906333) (lf 139100905906333)) (node (lf 17248821457) (lf 105014500982822) (lf 17248821457) (lf 17248821457)) (node (lf 3293449) (lf 9002749775282748817420) (lf 3293449) (lf 3293449))) (node (node (lf 774711505958748292) (lf 1116985074618007568) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 99740291233317385788735498) (lf 8043744292016778559552) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136904835899561) (lf 936852082962071612) (lf 136904835899561) (lf 136904835899561)) (node (lf 3375433) (lf 765693304271880212) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1335431) (lf 3359063) (lf 8117414150532183326740) (lf 1335431)) (node (lf 2751782949) (lf 12482723856) (lf 2751782949) (lf 2751782949)) (node (lf 1810629) (lf 1008919573745631310) (lf 1810629) (lf 1810629)) (node (lf 15772246187) (lf 990899676537126980) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624500363) (lf 107214866432016) (lf 8560199067492894195748) (lf 13624500363)) (node (lf 12684992677) (lf 9297996768450533867548) (lf 12684992677) (lf 12684992677)) (node (lf 51132995510293) (lf 1004423672310235144) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130791) (lf 6272523563778688778248) (lf 16712130791) (lf 16712130791))) (node (node (lf 14295408773) (lf 1008913530592428078) (lf 1098992666072973368) (lf 14295408773)) (node (lf 66524816023593) (lf 105564659515436) (lf 66524816023593) (lf 66524816023593)) (node (lf 51133398294557) (lf 1004413777510744084) (lf 51133398294557) (lf 51133398294557)) (node (lf 909407) (lf 7748515291257270468616) (lf 909407) (lf 909407))) (node (node (lf 778255) (lf 1008922877850550356) (lf 9003056054142271029322) (lf 778255)) (node (lf 106115624304800) (lf 117660629778496) (lf 106115624304800) (lf 106115624304800)) (node (lf 1925315) (lf 860290894329774122) (lf 1925315) (lf 1925315)) (node (lf 3178789) (lf 7231970430594467725324) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483200005) (lf 3440993) (lf 7748542319452104507412) (lf 2483200005)) (node (lf 3825541129) (lf 105560632983568) (lf 3825541129) (lf 3825541129)) (node (lf 113813078204559) (lf 9150566962934502342742) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040943791) (lf 990900776048754758) (lf 16040943791) (lf 16040943791))) (node (node (lf 1140973575) (lf 138549404860432) (lf 9002956955159259398182) (lf 1140973575)) (node (lf 3154485289) (lf 8265123215508996046876) (lf 3154485289) (lf 3154485289)) (node (lf 14295802005) (lf 765688908842614796) (lf 14295802005) (lf 14295802005)) (node (lf 16712130793) (lf 6936642379230459625480) (lf 16712130793) (lf 16712130793))) (node (node (lf 1319061) (lf 16913031292) (lf 7748569363040101335100) (lf 1319061)) (node (lf 102816351084699) (lf 8265006130714777223212) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103053766813) (lf 860280998322323492) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445859000902036996286) (lf 9002947931467330224136) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8191210140627507527822) (lf 123158389456992) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1630279) (lf 119861129461846) (lf 1630279) (lf 1630279)) (node (lf 2007269) (lf 1004410480989077554) (lf 2007269) (lf 2007269)) (node (lf 3178801) (lf 8117504218126684389388) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4764803079) (lf 3506545) (lf 7674593222366639472676) (lf 4764803079)) (node (lf 58827831861259) (lf 117655261069328) (lf 58827831861259) (lf 58827831861259)) (node (lf 6510223377) (lf 12818571320) (lf 6510223377) (lf 6510223377)) (node (lf 16443662515) (lf 1044946171204460618) (lf 16443662515) (lf 16443662515))) (node (node (lf 2214731785) (lf 981891931620196380) (lf 9002857882564526833714) (lf 2214731785)) (node (lf 4362412049) (lf 9150368779262130241576) (lf 4362412049) (lf 4362412049)) (node (lf 135804116164807) (lf 909804096918732812) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846250171) (lf 7674584199774221926408) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550627467) (lf 981886984287633466) (lf 7748569367438147846212) (lf 12550627467)) (node (lf 68723839311901) (lf 9298167914032467279916) (lf 68723839311901) (lf 68723839311901)) (node (lf 1827035) (lf 1004418176631062564) (lf 1827035) (lf 1827035)) (node (lf 17248821441) (lf 8559955859918876213260) (lf 17248821441) (lf 17248821441))) (node (node (lf 1351843) (lf 85769423388688) (lf 1351843) (lf 1351843)) (node (lf 7047012361) (lf 8265096210403906191418) (lf 7047012361) (lf 7047012361)) (node (lf 16577781959) (lf 114355585286200) (lf 16577781959) (lf 16577781959)) (node (lf 3506497) (lf 7674584206371291693076) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9740061023700435124228) (lf 3359103) (lf 7305757420083579682852) (lf 9740061023700435124228)) (node (lf 4094009387) (lf 9297933718055750565916) (lf 4094009387) (lf 4094009387)) (node (lf 120410819158163) (lf 882780300131205128) (lf 120410819158163) (lf 120410819158163)) (node (lf 139104933028083) (lf 990907373118521426) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12013756563) (lf 13087637548) (lf 936856480001851448) (lf 12013756563)) (node (lf 1089971177395601554) (lf 927833889731887144) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 67626206978131) (lf 860278798225293332) (lf 67626206978131) (lf 67626206978131)) (node (lf 141304224719037) (lf 9002812823478508863496) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 121506572230805) (lf 963883583041880142) (lf 9002947965552190685254) (lf 121506572230805)) (node (lf 9298023808194401632412) (lf 8265105211006091182126) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 876645) (lf 882796792805621798) (lf 876645) (lf 876645)) (node (lf 3260685) (lf 7231889365801174908940) (lf 3260685) (lf 3260685))) (node (node (lf 1026915284114751620) (lf 819749693805658128) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14698504331) (lf 1008911877164236864) (lf 14698504331) (lf 14698504331)) (node (lf 1117020816129425576) (lf 1044940129527726140) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3162443) (lf 7748434233061047418900) (lf 3162443) (lf 3162443)))))))
set_option maxRecDepth 524288 in
private def p30868 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6823cbc79903411dc63ce81a08edf1e5c0d040678ee2019a007c76f001d1dae3b5800e8ec71d8c0074333870e0cca196c38706590cbe1c3832e86630e1c19845038aae140a267c559099d13462ac84d089a71564269442f8ab610ba219c55b08650fc61d483f087eb0ea41fa43ef87520fba23bc3ab08ed15ae2aa856a8acf15542b345698aaa15a285bc1c9216d0ef61d683bc874707541d1526983c249a292ec38f24b949ae1d9926aa473077c91c522b838e48aa131c60b04c5486e334921aa3f70e948fd51e783be479a949c5bb23b10ade1c982b6857b0e4c15e41fd83be07f20fbc1df03ed07e60ef81f8889b158c226427183c609c213ac1e304e909ce0f182728a17157c285440187621002349c1e50d25111e2b18446888b158c222444b8ac6112a188c39106210c561c88314862f0e4418b4485876612121a5c38f06950d161c7834486870e3c1a1421983c2086210ac1e10429086e0f0821a84ef078c13b51cb8132472a17dc1e505f50bfe0f282fe891b0ecc24644878766121a109c1e104250f461d783d089c71584271431387220c4a181c1e506050bf60f282fc86030794180427983c609e21e7c3af079d0f2e1d783ca879b0ebc1e6448b8766122a1cfc38d073d144e2af85128a1f157c287450d8abe1432288c55f0a2115ee2ae857a87a70ebc1e9404f8b86013a933c3b324cd49360f1924ca523171c90f524383be490a916c1cd2459482e0f2920aa3fb0e448fe528f82fa06fa3c6c8390f1a043a946c5970d15209e4228826a17342e433c528b82ae062285cc7eb10c93fb67f690b8a51307341d0528783a20e82942d23b10c917862f085d90d910f4e03c85e307a54a0e06680c900594a061c886a3025a0c4a85bc5550ea615aa7f9c2d505ae28fa244c3b309113fb67f68ff3094642da7f6c49b092e3fb293fc49b22cd49f6251849b22d120a63a6855924f211ac414882b110221e441d88210ad60654268527b8b6e17fa3cac7e30f2949e60a886cf08d6140a2b7c5550add0ef602583bca4ef15842ae84f8861f0e44096830e97fb20fc435c86d10d52fe65f98bf908d62ff28a4d14924ee05c40b98e9aa4ef3b2c0b68eb0a4eb17642fd51499d7e3a940b78f16a17f415c8b78499235d12263348488a1733fd485f849921713e968119149093244ca244c103091107ee7d28f5109323e7a027c04f054207ea1a3c38f068d49ce0d181ad02891ef63ee87bca4e306ac0dc8144a4df4984936c1cb035a0632935c0f9091549a60368218a4cf157c2b08484a4cb17842ee873ea4c709941a242f183ba0bc2930c1cb02892dde1688b76a4bf0ecc07c8488a4bb1b5c1a3525b876612223bbc8390eed49660968314a4af0ebc2eb83cea4ab455c8ae842b22c9494e0f085d904290d261c78348a4a30e3c36b8348a49f055c0c7524d8c3e027c13b42bb87260aea925c38d039a0e7a0ffc1df0b8e07fa924c2b7248f190c31f85a687471d7c1d148078752182c403826383b6023c131524583be0a7491c47eb90721faa921c5c900ae07f2920c5c70d1548fe075803f093647d491ed1ef021d48ee41c878ca473013c0ff52378b7e1c1c345523589721a32904c3a502de47ec90487ed0f1f1f743c752339e823d1c24b8f20a39f178c8e752318b6e1764909522f8ebe07541d0522d86ea1d641d047498e920e72915c5550ea2118c2b652298f6a1e7a913c7c50f0d489690987550e7d488e1d785630ac20f4a910c08f04c11f1643887c4a43f077c02981fca43b0b2c1708a10a437040c2465219806e00c47d652178b7a07ea90ac02d02620bdc189479390f21e4a909c6d30da2169a0fdc1df03f5085e0f08216a39f07848e75211871a1d741d1520f871a0e8a224c56301a21122906c7df10872114421520b8cd2040c17f41938cb2169c34f868e832306440d18192a413128c0748110a40f16bc0f752058f421dce4398772a40708f40f65201846e09f40f651ff846e07b28fec6ad026a0c4a3ffc7ff10e21f9209bc13d026e06fa8fdc5b10082128c1db51f9893647de0758110a3eb16cc0f851f38756193c0758476a3e304448f7c7a50f17215c3c551ed8ffe21c43bc51eb8d761b0439f51e9834e069415d87350629479e2de81f8a3cb17e48f1c6bf0d8e1cfa079c0f501e606fa224c64508910ae61c982b8a3c3158c322844ca39307948e451df8ac611223f9c7b310721fca428c8610fdf21c43ff47658eca1fba3dac8710f69206609781be8ed31da440c47678ece21423e5c7690f951fc63b387f0a3bb17248ea51db900621a440b480787e61eee3b687ba8f5b21cc3d642b587260ad23b6c76d100d1ede3d688730f6d476625f91d68f5721c43d551d7875a0ef23e4c7c90f7321a43dc51d583be07fa8e9c0f90956048a098c133026200b28e8c12b025200b21d0c38d0741473e03c8218a39b1f5444088748d2703dc17f468d8d26163c34651cb83c20abc13851c981ee197c17f51c783c200842cc821aa38b069c0d7818ea3871274248912483db075c0f651c183c2165c17a821a92eb1cac3918157068d24568df897511460b4448a51bfa37e248416688baa37f0b3c1728892a37b1cac39491bb80e201d40df4a19859e0b9450c51b9809a048a8dbd1b7237200c401a8f4aa37346dc75b803b1d3546de0198039007e3a728dac1c90739) (ReplayFast.packedGroup 6 0x14c0fe85bd1b2a4d8451686b51aed4d8639587390d914d7e02485c703f94d761c8839300da084a9adc3870d9a212298fc1a7035e4c7a9acc1e303c20ada523d30508be1144523530594ba115460946638cce198a412c02d25064c1240fc03f03d1203e15c82bb04d2082c2d347138186209440f880f107610cc3899352a6af07441cf531382c61b8428752018e8e4802954c1d324a31d5c954432f82961b34197436d86da49420eac1d526254d561b883a0a37b1c9c8de82baa6a7071c22f856ea6a3149c0bc534fa69e090c11a9078a69f3c3411b8ed4a69b148428f8c3694ff4d2c5ac851b14fd4d2e28c852714f54d2609a84e2a68f1a5c35c5345820203f40df53438bde0fa29a0c18f249e055413b533f871e055c0df533d82ae0d2299dc4f323ad4ce632280d108950ff60aa80cb07f94cde2fc8254a66b0254999c61504e94b6e1b792daa663055c92e532f8cbe1a3a301c14104a915262a481cf249d1806300858b0c054cb608b811f00594cae02280baa64b4c940ae82faa65316fc34553178c8a4c5a18bc2b5036a0c5a992d20b264a0bf2993c61d04ed4c96333850ea64702e41b5924ea643054c08c818aa63f02e40c4531d81ee0bea900c56b24021bb2958c74725614c6e94182baa6330ecc1d8850ca62f034415d4b1985a22c6298ac65f246d4c3e224924d24910ffe1ff81610a212f461fc930e901b2f4440653138ebe15ea988c6d90a154c3e3918727261b1444985c1af23bd4c2690792ff8e4a1c9c97f5307809a02ea982c26705714c0e1c387d50ede0cbc09282ed06254c060d78510a5fb081c15b82b50e6a4bf297fc20705764bf60da8314a5f7178c03c83d0952f0d9454b524981a2492297cc7830fd94bde36f826d069101ae023806b00594bd6900856aa5e7177c1e852a38daa4a8a978c4c723ad4bbe0ac8535031d4bb62c6859d0d1d4bae2de9238a5d30124973c5c323a94b96411883ea5c720ac41e52ab8eae4aaa970c72f25654b7e40f883b0add0cc60a58330a5bb054c0aa802c86630d6419852db82ae4942352c6a50e7d198e331873ea5b3014c0ff52d780a6475296ac72705754b4e3ef88430add4b2e0ab92caa5a300f405652cf8ec61e7c0f852cd907e1fe41f44b9786b22e5a5e6c5270e8e15b25d3c759250d2a5e94382650e461c9c1a481af256528b65168a97174e0b945e64a9783a22a5a965c26525664b26397834886631b341984a97952e0e7a963c61504e54b162e291d6a5870a2c7c148198ac2206295fc7fb10814af608d81150059481e1258eac97a3208c2694a97979a28b495f8a9706e24af2596c751240e48aa54bcbcd17a22cb416d8ba7152e3fca31fc2b5057618fc13b4a9797a22cb454b875925830b6c5d352bf85ca2e9a95ec2dd16594aee0da8144a56b04c418a4bd1979a2a5c1b992b4952f2a5c5968bd117994ade370851297a30b745164a97952e2f325e4c3c10d36049c2694b978d9a149c3a39206952f2a5c5e892b717924ad451685270e8e2e5c91552b9825a0c4a95bcbcd07464ad65d382e514594a66319929885f31b6c0ad82f906954ace13282b88f2b1e5443e52b1a40e15b2957c5d9042d4ab60e9857aa557073c2a4857aa55315142bd51f5839e47d2953c5d7088907e62e181f8a54b056428845058d961412951c3f90a214a860e5811d03150ff61fe80a0a53f0fe494ec1630dc2144294dc04903f94a660618430a52f18cc1e08432a52b01248f4527987820fa2931c06b010949660a686cb08d6140a924c645057148fe02485c303f92e5e41e8855069a0d945cb92318d9a1bba910c7690fd148761b28300a42b20fc41184d0a41315ac903c6ef2403215441e43a3871a0e8a8fac5470af51e6e3de879aa3d316f40fe51b5909220ea035c06900d606fa7f9c1d1241d221e0d0884a8fb31f644234885820619a4180488380220074091488187224852414c697105121fe1c8925890f30e4c92442d385a63fca43bc55724f1201e047880690e70e4c931487185c64872436c1e124611d261c2874890d3075c91f48638082482242ec60b2441216e0d491e8908b00fc8fa483983ae481a416c5af240107a60eb81e884c3076c13043f787520fda2b6c5550ad908160ec82048407076410143f387520fca0f7c1d703dd07ae0eb81ea83e3075c0f842f383ba0bca177c1dd05dd1f8e1c291b4873b0e141ce43b7874a0eda23ac3ab08e90f1e1d383c688e30eac2384479875611e2239c3ab08e514162ab85048863156c21847718fc61dc23f0c7e30fc11f663f187d8834321140d04811908a20423fec84510591e1642287848fbb21143fe400f8fba003a3edc7dd0fb51ea63ee87a88f071f743c147cf8fba1f3a3b5c8390ed520d641c88348f0320e43c0481b9072206a3cec85d0f39019e42e806690af217442d480f90ba203a3fdc85d0ff5208e43688228ff321b43fc485590f221da415c8791055212644088488edf22043b7481f9102207a405c88110151f5644087d490a7215c431483390ae20ca3e9c8570fa520c64348830900721a440147c390d21f0a3bec8690ef91f4643987d08f8321cc3e0458990e216223b1c8710ec5204e43888128e432214390484d91061c82425c8870e41212643f87208c1b2154306479d90a618322c4c8490b111e6e42685888f33212c2c441a18f36)) (q (ReplayFast.packedGroup 6 0xc2c7148c8f1a8a108c9de8e229a8b108c6a44d3f85860b645ba4c8f9c5206dc18593970e7a06ec0d481b1191e36846b38d4f1a7e352465893a32726107c20a844d1aa60a646b08d59085635140c7864902e62aba6d0c1b706164e5c39e81bb27764f046d08db518ee369465e80d7082a102c2258dab2732369a647ce29036e0c2c9cb93ab2776323c7118e43194233c420a840b01ae0a040448e731cba4e94215860b24a71de43f783f2991f0c2c9dd9397191e1054205925319060f7c1f38e32a4a7318c1ef8cd6991f4ef41854c8999c603849cd4c8383761cf42258c83191e494c64453ab9c5206dc18593970e7a06ec6b38d4f1a9232c4949c4150816112c6ac8d5324a710ac724c64901ba2932714c1b706164e5c71493bb275d38a60db830b272e4eac6f4c1b706164e5c1f283d91c853756185827b27260a2c13e93cf084632f2653c65d24b5326e2dc84bd23ad31b6075810e836f0e44185839324a6092c0db81a9028a0e44185839324a608741258249272e329c63685b31baa37a463e8c8327aa07bc3d387eb076e0f5424e8c8f0832326a6f4cca718da16cc1c8830b0726494c10e803503de31b401a8dd5194e16cc18583910726176410d805b24a608749cb87a70eee1fac6f483d927ae0edc24e8e3d08364f226f4c7a70f0200d418593971c0a4f3c1ee8e13083a334406b8e0b0151375618583910726176410d8011252531b618583910726176410d801124a6092c12493971a9e31b49498d48994f0e4418583930bb2086c0089293194e0c2c1c883930bb2086c00e801124a6087412582491a9231f47148035279e07a43d387811baa31f41c693d302ce39246688183017237a49edc397163d392606b8e0b0155329e185839107261764929824b1c924f446534e49861617649cb83d927a239229ecc5b90bf14f5e1ec83e31c6531b61ec8c6ca7ab010c01b8c6ca7a7130409153d18b724f1a9e7c27b04fa4e4c6d04e0b8112022c6d093a31c154f3615293cb8c2a09e29e4c07f07b2035c66b53c78d8a17e23cdc60b0f36098a9ded3971c0a4eec9de53c5a7764e5c9e1c3d707ca320a9c9c38f07220e4c139939304e14f0614a8d70a77f38149dec3df18f94eee123935ca7734ee42d785ad1a914ee671185b51acd2dc617282d116e14ede2df87050d114ed636493b38d6a28b29d8c59d0d154ebe6b383d71a9d4eb632e80f9096a496a9d5cca107ae320a9d4c38f07220e4c9d3c2fd05f6165c00e821aa74b022405453a3871e0e4c30f809f04f14e8630583f29ccf10ac73684fd1ccd348e736816f1a454e7e14581ec863303a418c539d8ed61e9a9cdc73d089e06ec2258cf119ae33749ccc42b0c9229329cbc39107264e562f1807904354e4e2ca801b04354e460459384a71f13549c6c06f07a14e2e047860b07e94e2604580aca70f1fac1db53858f4e1e0405646758f4a214c33a53838cba1a229c0c1030cd20c0a9bfc05525254df60f48d7da5e202a26bdc0571ae717248eb4d71871e0e4c9634d3b8ca203a43c6831d19ff043c9428678861735c41854cb7974a0b345b5430b861634ec1c7838d1ae632dc14f837a996f35cc1858d3b1aee32dc67f838f035206c41c68d7b031205b45434d73861634ec6bb8cb719fe35f46bd816d035206c40c4838d1ae62a226becd77071e06a40d8838d053e1c2c6be4d73861634ec6bb8cff035206c41c98d7b1ae6062454082cf152935de2e182a1247135ce1858d3b071e05b41a8835b196e0a8458e4b9986a22e626b8c30b1a76014c9738391071e4c746b9830b1a760e349be8d71053e35ec1958b91072e35da9bec30b052a34ea9bdc08901594de606b80a8a6df171c9b0c29f23a94bc63be87a2a37301549784d998b76475a6cac5b90d1d06160c291b89b1b1c143464d7d83160de2543ca89150e0d4c54c4ae98bd628b2395c03f0633043c8f788388617079c185821d1aee2ba46be872b145a363418c8d9504aa1ad49b04d8d891e129c25e84bf1b1a366467f8d9181d64dba6c1c03f26d91cae39584f5063316ec0db81a906311cae39587390d924dc412a4ae9861608740db81a90b6a010c0f787a724764de467f814515d20204087848f0946127c24c8d991b22363432e937b09de1b142428d9507ae360c1e8858b0a761a429bdd37919fe010c185821d0b6a07bc3d3923b15d2043c2518d990932363432e848f03ce1a3c2dc8250a6f30c2c0f38141049d4dde26a925ea6eb13542eb83d0a6e7195c0788474a6e3171425e83bca5e31714978536f807e16cc9b6d23d03dd2d8e0f886790f9b214c3d2430b86160e441c9838d16c51e36178878d0f994dae263936580aa475a5b1cb8915c20b1c5b153638b2e49ea9b0cd99242b17141de4c738ca219e2574c38f0722039407482fb1ae50c2e9b181b70e5606a439c93650d9213d41858d7d0b760c668eb936900aa0512185c38d1aee4d8c9b284f5063213dc2778d9926c234ec1c783910946125c24e8cff263a05046b98c7306120c2c11c8ae515d24854576431995ce0c645ce53698b760ef29b3c65d24d54d966bb93611a764d8c3628d9504764d9290ad215216d4d961c68ae507262b6416689e6a6c306dc0d493612522171c9b25361a6c24d8c0db872b03521ce436485bd26cb07f40248144a6c70e345168d7706360c7457253619b32) (ReplayFast.packedGroup 6 0x17049e791f7851635aa431c4a102de218c8fd8dcf0fda4f043c791f71d094f3e02b91d4a797129c1de53c9807205bc25081129a8b35143f64ab98aba157c55c8c310a3630da9e2c55f0ac6027c30f8400a50b101c2058e771c4e0f5494240c780b60f32062c0c5018e1d8a9e1c5c724714f062b0855f27314a1672385610abe158c1e583cd0b2a006c2004cd1866a0de260ac04319a12ac6942867a951f35dc6b54a47982a15742b08bc1156206cc54792a1148e4f0a547ca8f1d1d2efe9cc84c8951f15842af8bbf0a362a3a558c55d0ac2157c5588c151d1e4f0461d93c5275e3a1427e84911cc2102c71353c59a6649c4250849f1d32485471353c19d1e15842af85630a2e30449e08a5b08b24f0e20e8e76a783158474785170abe149455d81ab0366062c9d7811b1d0a12442498e27258a3a6260ac41918292ac69e0855f0ac2309c2ae8c29035606cc747851b15624f0c9e28e6109fa3a149d7841d03154f1620393c38ac215746148563277e301a9e0c5610ac6301c2ae8c2908324efe2288e76948f15742b18561148d4c1625184991d324eac7424c159cee15742b08563260a39dc22e85610ac6114460a5349a69233d29dec2a904054eee2e1921ea77315842af80e501d603a46758cc50cd212329d7c5610abe4e8a9d5c65d24cd4e8e07c8486a7371fb40b8878f02214e661d9921aa727061c2a8538799b60f4c65d537b853e4d762e192d6a69315842b183e507ae319c66d929380de0f32935cab90a322aca913c6e102c60d228e3c1e103be0942745c4b1077939ce0748651021e489c1794e6da68a12a492d4e67865209da72ec0650405393e06e80a89c47161c23b4797851e388a033c0670f2d390e05383f108b214b271ec60b01120a141fa88090f7a1e0c3d4826101520b240f64e39851e07c2719c16d23f138a636a850a9c4705b48f881f09c3b022c0544e1382b2144a705cd451039381635693489bff010c0f8454986de15226fac26b02be0d0a6f4c21f03d937563d387eb10df010c2da83b6873b0e7443786b89b6b123c0874dab8b6619440f782f10f8a1e7a6d3c65d0d8a1a3a6d2c0f10cae11da6d0c307064935f65bd81f09acf1c146b0c5bf0d2121be3f0886e9ab304443c587e9076d354e2d880411a9e1fb41db4d4f81d235163c7810e9a4716743444d1589fa11da3c6c0e900821e32687c5d7271d33c63b187869907089c6414ce38f56080a66ec78b0fd247ea63ec04318f9335e910847499a32dec0f64cb18b6e17e2650c49b01d648f2644c05d00fd320e154839705cd31f65bd81ee98ef06dc100824e98c71ad433c4beb89320eda5bdd3870f4d0c2e04584fd07e906de63e842318fa32240db830b272e1cf40dd8393071a1054205844b18c6335c6718cdd273619242158beb059a2dea631c1bb18fa1054205841f196232846318c890b5e0c2c9cb83910726471c0f081b118ee4d74036804b043a086c0f685950f3e1e9c3f78781190602840168cd101124e949bd80dd1c66393c691860b01f20fd473383f299a3322418593971b4a0f6c6d54c8398fa105420f8cb119420c2c1c7839327260a6413c8087015202b406e8cd098ef31f420a840b196232846318c890b5e0c2c9cb838f0726320c11e80d703da1e9c3c093a5015231dc04393ca99a339b40b98df498ef322418593971b4a0f7c63b4cb198fa0ed46ea8c6298fb318c1858cb118fa09ec9c98cd104fa32f2668c28b18c531f6644830b272e31f403e8de9277d31f66508cf1196232846318c890b5e0c2c9cb839107261e9c3f58c7d076e4f0c1f083d700da38cc10d8597091e0c2c9cb87330362101c20c85111c7a124424f8e3924d6345263ec7a70f02334463e8e0b015202b406e8e13083238740b781411a1d32c6644830b272e35146588e049a8b3224185939707c20f5c20e8e3299e3318c64485af03e132861858c8918c600ec0219397194238146688cb1883a0f6c7094ca186163224631803b272e108c20a8cd707b6338a647c4f708cd32266448c63036e010c01d8e23084633c2644cc8f061632249ae821d036e4e5c7218c6303d232846788423083a388c1ea8e72994306dc6508db50112318c01d8c8f03ce1e7c3d387ef0f021fac05480ad01ba39cc20a840708324ee47118e5d1d160edc305851f07e93286647830b07220e4c644806d043616540db935d043a318c1c79393053209e414d8dff010e33c401d81e90f4e1e0405480ad01ba05cc73984191d15323e0db830b18c609ec13e8cb0991306dc185939719423224211841d27ae388a644c1b71942323c0db8cf11a8a328464486051a9e36d43058e5d081637a47114d4f9a8a318c01a838f072609e404382351a93035c6be81ec9a8b318c0db830b04f60a14658d3931b69323e0db830b272e390c63181e7277210541ee8e72991306dc6788c63194200d40f881b706164e5c721879f0fde37a47118415081639cc72e842b01160fca631cc8f036e0c2c9cb8c631ace353c64483d71a8932266478c6306164e5c6a781b71ace1cf40dd8cb1007a4a4c6a44c6386164eec6a98c8918c600dc0188cd098c731f401e8c6299130c2c9dd81b7272e10542058c891942320c6314c89836e0c2c9cb80311911354e211830b277606dc6a98037278a32826a9c30b277606dc9cb8c7d1c0a0f7c7114c8f836e))) (q (q (ReplayFast.packedGroup 6 0x4b641458d4c8c1b12443bc87810fde1e9c185857f0c16368c6b58d4d273e08ec6ec44ffa75613fa297d3ab09fa13fe70d846d87ca0f160a08c96801f031404593ab001e13f470d85ad007a0edc3f68783078a02b40b381730a4237ec3838ab8878b09ec96c83c488631854317400f818a022c9d5800f1c3616b401e83b70fca1fb43f7878307ea182c2188daf015a35ac1e2c28b1abd003e05180c5035606cc2af846d001e063c6f681731565003e2af8561184e26542b18c090b7e022c1d4937b0e0e3534348803b0b2e197c6df8dff01e22074007805b078a488c704446d8ac6157c604855d185a028c2df80c5011619b40d581b30aa616b401e83b70fca1fb43f487ef10261e0c419830b1bfe161c304847701da03bc2188ab30a5e029c0c786e30e8e030c0e3834d0dd61a4443d865f18b60682218c55d0abe30b40b381731a1a149c55c827b0e0e4b641458d46818b4eac0518e571cb6383c2d6803d09220edc3f288130b7e109c0628da51b86197c34887071c0205cc6f940c5889e396c9d58e57092200f42d683b70fca0eac2ae85610ac613fc7138c291816266c236846f018a323471885cd078a16243b18637011210c4408860c991b15842b183cd00de0f946464e279cb6146428d8bbd1c03028c0d581b30c5a1c1c96c818f1be6355c1478a789bcb17149b24d0d8aba157c6828c2d1696149c3168c309a0b15742af85250a522d543168c4c96b34eac05181ab0366157c6978d1f031634ac27e8d0516b22aca682cd1f1a5e4eac69584fd0aba157c0b98d0d1a0a30b42938707186134169d58d2b16b312446898a7b8b8a0ef4938482d8146031c0d581b3091e13046978d1f0316022c7008a7b0962344c2d6803d076e1f943f687830f5202b40b98d0d1bca0a6414f8d05105a33f253dcd2f014606ac0d9818b0abe34ac27e8a7b1c6633f42d78e2700760a6471e8d0494f715742af8a7b16aa05cc9a58d0d0e0e2d62719c55f053e389e6868173152107c62d7803b03e138062608d1f1c4e1f9469780a3035606cc0c58e330e0e09ec2df848f070212a46958e011a0e0cd41408d049c0313f413d8da5102e200c185857f1c0247540178057076e344a713ce271c670a346864e2784f6028c0d581b30316347c6f28d2e9c030a2c67e4dff89fa36926f2c70710261fbc2478381095234ac27e830b1b4a182c68383351a09373e32f8d9781ee0c026b5c29525b1353e2da8dfe9a6701248ea4cf58c9e2ac48fc4cdd8abe158c21584fd155501860308762994b12ac9d74bd3853a4f0a547c06f2445236e243926710c700542c791d68f1312c49d542ef8ac2158c94940c7818e33d443182ef0f12123c0638cf5098234cc02088db076e16d454748db8f120bbc2548e85250a398425c8e8f09fa1304699804101d613d424787e50fda204c3c78477021619340b892371c010bbe0638cf511b6145474c8789091e031c67a84231c4e16c45e98d771ad6010c1db87e50fda1fa43e287a910a6031c67a87891aee35ac08e848f250a39842ae855f03e207bc13d82ef1b9e4f04742864f09fa19ec548852717850bbe32886790cf61b8c3738e0107020ca4177831d1bc92f4e7138e99091e15842af8d33099201048fd83b324361fb46a78dce948f03a40874789818e33d42b0855f0f123a142439267003a165c9118e470846107471383d51ced236e2128e8e8f13031c67a84251d1e031c67a92851cc213f43c4849110c7108c7134789818e33d42ae855f0ac630b4604841d277d031e9428e610372158439b855f0ac6218c3c48e8f1c66389c06393ab1d0a13f466e84911a6605046f28ca507b2391c1e98d97062a47245e983071b9d031e06384a91d09031e3c48e3309823a3c9428e6109fa028c0d992a1091e389c01e808b0752291c2b0855f0ac634cc0b780eb11b62aac085878707821d8c0638e469c6712f43c48e8f0b7e4a1473093ab1d0a33749b28d3299bb028c0d581b30abe041c0b7818b09fa12545594789a3ee33746998705097200e49428e61011615742af8551260a10640b38e7702261e1c3c4878b0fde1df43f480a7076e15fc22a83f299bb107c71384191cee05041f18ca490c73a644318e8f19ba38cc9d78e85083e389c24b93d51ad616cc01d83b7007616cc9d78e850c9e15742af87ed0fd21ea442981f10cf60a3c37193931c014f569d78e850c9e4a14730808b0aba157c2e1841f1c4e00f42d88497076e1fb43f4878310a619ec371855102ce4b5c13d80aca7931b2493b4e338976337674c8cdd1a664f5c01c841f1c4e47ec3f6878f27a93376699803919ba3a14719878b0fd24f22719c0eb27ae00e42ae855f021638cc0b38e010e16154266ed3d70ac2157c24380e5083e043c66e8e26a7af128c8fb53d5894a31b474253c9a3f647de20f8e2690c73a649428e61011647dc43193d51a6605bc056877f0f164f229ead1f710c64a147308e9901164f4c71385b1093a0edc3f687830f5202b40b98e0126f607c46b551f7807200f469993d31c4d218e13d8e990ac2157c43193d327aa3a1407c848d0b1e4b5c8fb53d59d32389c24e85b1076e1f9440987ef250a39840458a470c9e13f41f884771b4a03946e793d50782391a9eac1b90ac21cdc2b183d307960c542cb82fea7a717048ecc05523b14f3e25993ae90c709ec69988631c4e) (ReplayFast.packedGroup 6 0x4eaa017c0eb01d21e642f486690b99003e177802f1aa216bc5478e370bce107420c8415080e33047208e09001e00e46b9849f16f500be177802e951f19242ae8563176611445e341098f4e48ec08447998ac2157c07280eb091a17a205fc183260d00be6c2802f0b16091c94d402f8e521cdc2f38a8f1b0a333c0178d511b8638f2017cccf151e1ca439b85e7005e38247198e3c805f333c11d85af008607bc3d387eb008616bc01785cd278217a41db849902821e62033c49b0cf100be5478d8500da01f462c802f0e7606f40dc85530e6e07741768ccf0626086410d821d048e354415c85af278a38c41d48e470c6e393c074803f03de1e7c3d387c524761e046da85e90cae0bc41798e4906123304145808b0ec602b4054814b02d602fc0334e49a78a38c41d482ed03ba025472482970f8a07742c482f30c0a399a727cd85048e35442d7821d05da077401785e7078a2fe46608c4f012a17a432b8e4903060a5c9954e49812a4f1471883a90e6206cc6f78347051207ac3cf85890c0a0a6c13b4e47999e1ca439b85e70cda4ed26dacdb52755370e123935e9aeb007417f45cd8ac2158c2e64c6181d6126c0874c598ac2158c63083d318b11f363e681ee956700fc08745cd9b820f4c6ba402f805e266c2e645e98ac2158c6c783d31c75173672385cf0b9a333c0178c75048a370c2be85e714be2fe455991c9006a0c140f787a50fa617a41924e478b9e173466787290e6e179c71ed3b50c6d389e24b8e3a9337041c938446d847607ba017cdc3278217341778e3b028211b44cd802f01d6173c667857d0bce043c3c5923b0fd2219471e86371c4e38ce25e8e329c7b15f42c28c629c671ca439b92152791266e2e685cf091e126424d899b242a18da017c02f007e2aca017c02f0b9e17341778d851c0301b412380849b87173c2e685cb03721cdc1898dc308da38cc6c28e01007e00cc5598c87048e49a2719c5cb1af138066e18e009c4f0edc4cd4e0188da06e439b83130b9a173c2e587290bce49c41778d851b8249a410e824715660c6424792770d924eac90a8e3b0932266a6e1c5cf0b9a172c2f38107078a33040a08c751af20f941f38dc3133531d62b08563190e0f4c63a4dc3882e38da6bcc5610ac60f2a667c5610ac6376c1e98d78998315842b19386956715842b18ab2983b025413a4b6f878a2dbc6774c099812148c60e4c4f896a4eba5fcc3c5018e32bc3cc84231a25297e5fc842514bd2fe652f83c516df4d2420f8cd4959b313c5664a5f878a297c6bb934919aa10546734a5f878a297c6bb8cae94bf170c398872926f6297c30a82951ad61c343174a5fa6f6031c39d8731037a1ca42b081ab0366157c1a48dc31c024f3c7138d771982333c67582b9074219247198dcf098e331452f8bf906560b345b74e33999e1cc4394855d0ac61c3467c86e7184b31542288c249c4f108c6774e019aee33526e1cd7726910f16063800f078a101c2058dc30816101c0638e0116b2385a700c40b080e103c0638b59014606ac0d98d4d1c424dec6f6818f02e60374063864913bd37fe1438dfb82e602b26e1cd2707c2344a6d7c0dd274936a625693aa9b0f05046434d3d843a490a682c64f0cf11e663cc83d71a31313e627851b18a90f1601d80c7001e157c2b1828b1ae61e9c3c08613080e102c2008b59010e393c70b400f801e0f1425d841f018e12bc6828d3d1c3535ce01d85af051647fa6a3c4191c2d34f620c8e170c92037452fc5610abe297a686c3b725f202b2682c0c708322d6252fca5714c611ac52f4c8d8b5e480a62dc61504ed2d661f283d707c238dc1778c92895f12bc9d74ab38b9e173446dcd3d07a63542297c65f098a359a1e2c00f1a3e0f1420c8d270856349c06385631c910f1600783c51a321e6406343c5883e344a007c0c7001e0f14689852f1a321e6617783e518d514be1eb8d1288db15842b185cf0b9a340c1e98d18878b031c20a8d2707b6346417783e718d50e962b0855f094e236a02dc01523ad003e007805b097e13fa02dc05b001e031c6528799074a16b401e846d078a395c73284910c9e0edc3f28ab30b12075c0ed8d570a5e36a2559c5610ac6173c2e68d8707a638c21e2c0c70b5a2acc1f283c4956700f4248830b0ffe0eda1e2cca5078911b60078799018e3294236800f0f32031c55983e5028232aa559c587001e016c3cc8491007a031c2d683b70fd2214c0a086790d6a20b61f28c788f33031c716882d0d6a3762006c4fd07520c2c402876d0ed21e640068476933715842b185cf0b9a26566c083d31c1120b639487370d9228b231bc5610ac636741e98e4c818b3294740405b801e016c25f80c5018d18361778e4080b7016c017803d007638846b98d6480b73a5402d80c689ff1ca439b93c880b7016c71083ed80aa07c62e091d680b718349d78e810c9e13fc2d58e5b01160ea42af8497076e1f943f687a90b12182c02d8db30a5e35940f8828b169507c613d81f080b74ebc74083a90ac2158c02d83ed180d18360eb81db1aca36cc297c5c3052a4b5a27fc5610ac6173c2e6846f9b260f4c720400f818e20b45ac8de5001e0316710814107ca327a02dc46f0ec6016c720805f0282327a02dc05b0ac2158c1e6400f818a003c29784ff092218dc0a08d05190200c4248863701161834056463784f6)) (q (ReplayFast.packedGroup 6 0x279a3dbc4a31af90afe15f87b715ae282c1648b1695ab0b4c56a8ad726a2282aa02c3cf019a0ad29dfd3f700f24efaa01c2db05ba28e2a00c241044e41829ffc4a3060e19443c653fd93ea27b4508c45713e50b0616082db05ba0b1450853fba7f63c341158ee8a7f7090c11490b09fa708fc1138ed095f30aa47e942bf857e0b7416282d713c90b4e57c82d305b60b744f553f982c60d2a9fbc079042d4fd6768822b1dc94f9606493e4a7e71c9c7f953eb9dbe4fac84753f19e5e3d241eb8f2495bb058c0ac8380857f2b744fa82bf142d2b7616182d515b94fbe51582c316d54fb603b84dd07a134fe5d282d914550b0669f8a3f0582285a57ccaf905a627d2568d02d1e3641624f1cf6f01ae3b7a3dbc9e305960b8c4fd42038f6e080a4f1c9e305a22b429f5c3d921294afe95f856ea7d30cec13b53e79f9e035c7a453e5812a0ad29f1c3c109a54f861b48300a5a70724969520d93fa0b9458f50b7a16e48343f152d38ea64b4c3f153df89e2119a9eec2e514192c4e58982d113f92c5658a82d1059e280258acb1505ca27ea9ebc207062902be103887e815702bc00180aaa7ab01bc92b4af985b20b5457c4ad595aa280417089e295ab0b8c1728ad497fb2ff42b748579082215c32553cf859a2c5a9e4c2b10c8d33c66788110a787194407482f2a77f191490153b58872480a9cfc111001602b29c9c0e90f2d4d4616f8b409cdb0ac413947998f3239b23cdc3a90f3520969ac8824901f491c40748818b462202631c5ab18c5333e28b8cce9bff02246ff4beb80822faa116c22d19111c4e22a8712863300fc18c521b838a4d42742c5d32435399e7428e669c9f03fc7274d7d8b6a35f267ac51b19e94e1e01f81eea6db125431b534d807a0eda971c51b269946f606691bca5970dac965529788a64a5a92cc51f24b147de12592e2826704cc8fb4c8d806a3232745c5c51d150cbe1ac832ea5df12ac9bb52a3839e4bba5e6c1c51799217629d92a283b7076c42e47e38ea61f8a90bc049242d38ce2328e32a66b0a6c99a5367820e297a9afc4b526cd4d56144827d21954d3e144827d21914d2e1ed83e121194d261bd838302ae0d2a9a3c5b5093e35f24cac49b13294c1e9a7823304823b92982c0f302454be62d6804308d94b8e2dc86c524e94a862e985d50e7d36861108da0965b149c5965295839a4d52942c265244d49ae04a80910571485e1269216a46f48dc22f8455183548de5308451149148a62cc85910bf1488e03b83cc983f06b40d2818a949b2934911845508c2307a911ca4d1496114c53346178c2e100290dc60f0b6e169a526c45f08ba114452652038bb60f3a8ffc073037d47de10683149e4708fc9a74f1b893a128c82a4e779e363c8c74283df1ced3c8e78d8e671e3a0f6c7914f1b9e363a148fb8e769e37399c78d51f79d0a0f9c8a851f1a14a0f7484d4e779cee458a742c3e31d093cb61eb83e121293a6674c83d707aa46aa74cd18b07c245fa747c0e91a8d3a161f283d922f939de1f383dd22a9399e7338f3d07ae3c9a733c3e107aa3cb2730c24d2529393e0d981b11c93198c1804e4783c20ebc2f192129c7b20c440b4e378c7a169a719c53107f238c65e8857b0346069c288872f23bd388e061845b0c6610ca6bec0431af9370e04a82769a2b1d747f94cf5829a05e2667c87725c615a20bcc1c502f132963a69346932b00fc67a47978ca20bc231bc0eb1a29173607580e91b9100be2b0855f0cba1232007c00f0bce13fc31b802f17f20f7c0a08c80805f18dc27f85cd1a9a16bc3cc8e1b132a00bc075803f194a33543cb8ded0e0e333c6a34db58cbe1a2a6a3c03f23e207ba667c55d0abe059c0b78e2109721542652c4ff0c6e003c20e83db1c2d18de25e85c50bce18dc53dd36517f118de25e810714f517362f38a5f020e31d427f8637001e370c2e6499589fe18dc4ca8d3d1b86090c6404c4fa4d62ad24cac4ff189e265263ac4bd14f5313e11d82451a9a4dc46384b7b996a05bc6b2499b883a39aa4cac637048608dc63c8dc31a8521166068c3308b2295a31bc00f108a18da46dc01323a9218e27e8e230615211620a800f07b6362a31bc3d71b0117a60eb8845245221722e6c3df190100be00783d7091e17349d5802f001e386c24a8e2107b6351a2e6c02f09fe38b439487370bce1b249d98dd889ff0f5c007405b8b1e07f2017c5c1091e0ef4247800f0ac2157c0178107091e0f7c64b849b14f632aa017c05b090d003e00785e7005e13fc4cd8a5e89ff15842b188da805f00bc2e685e709fd00be0078c75006a08f42d785e7091e0f944ca84bf17f200bc9b645cd801e31d411e85e70b9a2fe45bd81e70982096457345cd8b9a17a40838637091e126453d89948c6f003c63a823d005e1caa2e6c00f18ea00d411e85610abe179c1d9921b0b9a218c31b93ab189e123c18c8bf890c715842af83b3243617346528ccf091e128c243926710c62652667c00f18ea08f401a8318994b179c6528bf899830dbc38649958ac2158c4ca4c5981ee048a5bdc00f18ea15842b18b7b07a631641f28e0898b3179c1e28cc117f2123c9d785e90ac615845bd83d318b201349624c598c6e124c24b8e41084238225bdc5e7091e13fc2f38bf9078a3304026800f18ea2dec1f28d8096f7123c9624a8f879a00448eb47998952) (ReplayFast.packedGroup 6 0x538451c54e394da0b645b054e194ae0b6c50254df8172500e1d1947296772ceca018bf2a97352e48b84b4396864b0460153e38d2e4f8aa39d4df28e351cca388ba4a9bf2c7c4fe82e51655537644a88972579536e2cb9474a9b3162c2ca862ea9af27f459582e315a52ed65d58b8b176a2eec51294d58c665132a69c51d0ce642faa68c3d100e6477aa67c06f01092c1e58385eb16095336308862ea9970dcc5d354c981720642007c00f018d531e2da8499240b03ac6c1411381ae0a2c902807e821b044c002810ca98b2eec5ce82e51449530e2eb85fca73b4e740f453c78ba64f1aa4ed02707ae40caa45c3af29852a7654e948aa793312462a8521158d4a96952949d220a0f5488749958b662652116c033045920a628b88288c3318649e4474f8e961d3a736c6191cd914fe36a853ea82b1ab4a0a53f78bc64fda998c36f26613e3e7cd8f9107ae3e3a9dfc5dd277d335e32780eb19ad530e2ed85a6a98316ec2fe54bf935e26e423589a297e301bc9014bef97e22a8428d8beea97b0f541f09138a97714ac3f3c8310fcd432614290c8a97346c424c9058a96f125c2518fe0a96b05bc088800b014d52ce02080431fbd52c614285e8842b177410a53c98bba4f22a57cea307ca3e3aa1fcea907ae3aca8c5c3e507b2462a9d0c08f2741481690281e8a7eb4014809849720194186830943f27e952b62ee82169e873d0c251849922493d0e883849b22013c7e78f8ec11d92125c7674f1f9e3e128c24c8f429e3f3c9424d8f1e8cf7193c33d54ab8ba652a62db85fca94f13e4a52c12f09c5528e81683e31d995286a508f191e1e0f8478954a1a9420f9c1f2912aa94344c41f19142996f19a465b549f81120a149be549da54a0f841ed90fca09f413c24b902a90af117442b4fb387b23ecaa4dd0c51dde0f8c864549987f2111aa04c28528112f9634b84ce953b2f941a9835f15392f965f2835115951f763ee87d6a92f03e433547d9979a1f6419854958b7e36d2652c74d17fa3292a49c1ad036a02848e84b879e8e035c7e64b79970e0b945bc54918ce6148c900548f80ca0812a46cb71291a2fca5c3cb79059a2e1aa46c2cd16f9284e51c8a57059e284aa0ec1c90add290e52187271fe62d92521c7271fe62dca50dca1b148518a631485a6a8370964128808104352da65b482d1178d274616789d0996f040c2454c05a2ca45fc1ec8f3e970b4aa43464a1d944228b418d8a1c95070b445414b79980a0b445bc4b8380ca506a5bbc8b9059e22825b9cb73141d2d9665b82e505a22d925b9ca2b059e288250dca1b059e29ba50aca1516ee0b945b94a15942a299a5bbcbff059a2e0a50cd41d1432300c1668b84943328645bb541da83a29b25b9c2d116e5285650a82cf1479507650c8a40a5eb0aa44e8480d8e5e1cd440652bf8a4e4bd239ec73d0e7603eca0e43e9a57e0fa2a45caa317b20d6460054898cbe0bfa3a7c74d0e9e2ffaa43c5bb28b152162ed83ca910304cc44054838b6e51627f6c2a91fd952068b791b307ae4622a3fc5eb1e8a51f68c383d922d951ee32f9240a8f3024c04881bea8ef03fc19b82faa8eb01cc1e744838906143a906c09d037d34fe9068d3f28e70b6416d8a2a9a7f48343938ff31a7e51c616e8a209a7f48343938ff31a7d4d3e9a7908304fe4192a37c1af069551b629b850aa8d70ecc98989ba8c7f006c066863ea8d31cbc39384250e190c5e0f181e103ca0c5a58bcad705ae2c5aa33c7070d2150ae2e985fc9d333a64a15546588a2159aa31c2511a66095aa30c5970b3a191aa2fd20309c505de294817688fb11f41fc850aa8bb183c31752598a9a0642188c1e103ca0c42426c55924b21b2c415884ca8b7403c2b8900aa8b3174c2fc4e378c8238daa2bc7430ce61ae2a2ac4550f2948369068b2aa8a710548025451841201ea906d3f324194c260f283b30cd2169a42dd309040e216aa27c811252d513622a80c30f294c1e384868c9e473c8c983544b82b2062aa24c0d3037d511e29d8510a88b113c2b35443813209d2a16d42d285e09f486c480d8a2606b42714795824e20320bbc6ed0f2a05daa20c67315cd4bd697a9230901b0f0434d880ca87f08dc10f8eeaa54b447488583d721fd351e0758d469d333a648b883db22ad42ee95290a5043e42ea952c2370456417a830c243045208d4830453f8a7e4a92a1ec74d0add50ee09384d0a8734f9431f42c5858a0b7450742d594ce0b545ad4b17962e2b5aa1bcfc10d6a3f0aa1acead1f820f947d6543380de111aa18c3d521214f3e22e93ce901b2034219542f9e5a429258ac2c1162950b6796827d21a7434c1eb90cea8573a648b24f2d9e5a423a79ecf3d048608dc76f54298a22142c0ae925a9e7b429411a8f3c90af17ac0e48856a84f170c2db8258a84b1d442b754238ea2159a9e7c5eb10ad2d061608b1514164f3c5a054219dbe423c1f290a4a83f010c1db433f867e06fa42bc75110ae15baa0ec0ff037d506e2e883c6a8330aa40ed541782c6056c2455415826a0c52a09c80b0fed504622e8a08a81f010c0f74ce399c61e7a5d9ca2b08aa2eca72ec5d11cb9503623084531405502e87f8f0707b2442a77bd0cf21a60f6477b540980764bc49d25407807602ac978d2f103d94d4668a860095bb2b742884ad795ae2bba58bcb2b05aa28aa56bcad305ba)))) (q (q (q (ReplayFast.packedGroup 6 0x12841f39520aa470f9c64e5517aa2616a42279517077a548c1f38c64aa470ef4a918d3707ce322aa91c3bd100a20cc1f38c9d077a155c2aa852d02de54869b28c68aa2f155c2aa84bf094e545c40b951519d239fc72a8d291a6e547e0b788052a3b20cc29655178ab6155c2ac8555100620c4a8b8ced19be32b429683f1186a05c40438cbf199a0a649998c5b08924a7460d84e51821545e41888030aae155469b8e592a223472a86c05123ad36f630886130a1535fe30985a69037206c4324c358ab6155c047860b07ed213e2d586491bae1ad4120951d186a17cc42787c52a1a38649c784d50b2e178c244925b1afe36f40729516aa1b126ca864c3580de172c1e8938f186954766eb951d1c32193ca8a881310c2318aa8ec55909aa30aaa8dc48f0c9e5454409886118c6375aa89c5c12a2534de2ad85571a6d544ea8985a8aa3305046985517860e1e5aa8ac5570ab2193c23855138b1616dca8983e307c20f546518e45271a135474185590c9e155c24b8471103a1e3c0a08d31008231b2a89c5b70b1638941ed83e71c0e31fc9c684d5186b38642aa814109de13a42768d111bae126c35a8c34aa1b0504688550784764e1a69bc08b07e116a6a838d372a1a38ac02083e307c20f546548e971c96175c9c684d51d0e1264a8787690fd20edc2d485b51ada093427785feaa1b541c69b951319520f9c1ee8e971c96175ca86801107a2135474395152a1e125420f8e92aa2b541c69b85bb2a1a015c6b6805119ee207440b87a9100617f410e9387083e102c2bf8e930616398aa89d5071a6e012ca864e3d82de543c71e852caa2305bc296550f8aae15640758472aa1b156c2ab85550b82108c8eb8cf7083e102c2478e931cc605bc045852d2a170fc4417c7ef105d542607c802caa0f541c0a08ca8aa0f0f9c1f18e9726fe38aa178c65705e1541614a93329bd316d46f4550381125024154857f04c1477602b91dca7c30dcc9f08d3f0cc538060248e00a64f0e44351873ea37701e499350d18d421b22866d1bb04353bc686690d107be3bc2993c5e3079d0cf619e9326aa03198c17e4b638b662d8aa7fc93f125e53f63398a2c8f471994330873e85d30a2c6b982370f461f0c17454f98bb20862a6fc7430d9a0cc48e6d1cd0dd9196632d86590e7d53762e3869088fb1b6423e54d38dae0d2aa46c6cb0a3a1ba2a28c69f0d3a169a314c6230c5150ae10392fd052a094299bc6a3015d4a8e3a881c708c615ba94ac4e100ee0f4293ec0511b31284ea468a12a3eb0f2ca4291c58bbe1cfa830d2a10bf12ed62fc91c696e753943004b658bb2093a585c61308012b6e3af929493d7012c0f841538746054c49549e584b2093c2ec8cb092ef07c4213492b96ca2dca167caef12560b9416789e492572b6c16889ea82a7151c27b94df28a2045408d892b02a6471406489770a9249f20a9d4510272073c27b892b0726157499f81bf02aa316c31684ed02a6084697d82bb0c8a52120a9d451039e151c27b8a2d023a1a342ae81391256078ca6f815307464cfc1c981bf02aa316c83094f704d213b408a8159090e4f9c588807b080218048fa821129ea2c2c3398bb4a0c305540108b0729b925de0f191c525060a64a75492b82a6073ca6f94d328a2046c08a83930aba04e449582a502fa18ac0df89772452096479188ec92ef0334941882503c24cdca15906111d524aea2894d3023624ac31581fc9257077ca6981f5125648a42fc82490b2e21e2495d4510236534c0fa933b25fa077c09c83a302a613b40e794df0a8e492408e855d04ae4bec10494f70b461a3c14f92a329f22ed449d8977076617aca3f892b29f7124424e91b0925744141cb892aa9f30ecc78a94bf12ee17ac78c913907b244c2a7bc11b022a0e4c94194f6a9a7514408d811502a60e4c0e7855d027213dca6981df25ae07dc2c885bd04ae4a0c10494f7837e055495e54d3a8a20e8c08d811502a634fc9ac82b9250648a412c8ad4a8a3073c2a394df02a6307c0a253e788ca4ce293ec3770c4209da8faca2d0be253e2585d4f327ce289a0a9c4f30282054a4bbc97705ca22f2583c92b05ca24ea4d2d359005a4a0c03682ba82a7537c2a381cf0322062c0d7815902aa054ca2891f508ca13dc27694f706ee269414c82b8934b483c9498487035e185c20a829f0532520c15a81e100da2c1c3468487010600b458589a5145a17ac4e694d3137126964d185eb13492c2e611892e960f1a345838b0b24fa308e61194b8a4fb28941718bba984749f45684b0b8d1a2c2c5164b078d1a308c5838afb95f627dc1728b0e984708dc2f88241184641baa7cc5eb15dd2c2e5789441161542c610f8233216153de0aa8157035e316c69f82b8a8a3537c0e78547031606bc0aa815703221c9c15c829918b5311e0f082bc97672ecc230845314452c460409450961746c482c94f3236612545804b078bd62c1c58894d31615308e2f78c470782308aa7acbcf145e0b945d454f3a33e46cc27e91b0a9e311ac1e09180a9df04b40a24f15a25a451c1f28f14a93b52748254109807e04240f754eda2da12548b4533783c2166c2c981df266d36562dc85f90b2e3652691c5bf1a4618baa75c59f0b2218baa74d4d10889539e32e8484a9cb093c2ec85f8a9c3165c2fc4b4f8bae17e259dd4e116760b9416c8b4ea9c3) (ReplayFast.packedGroup 6 0x6ea3f3c5d707951d6e0b08c168e3b1b145a741bb8376293237ec7e70a590cbe6fe8deb093e342a0ddc1a90b7e113c0dd952d065e06a45e886fd0a6e1a4236ecc3308c2295231ecac708c227721cec5bf0d110cbe0dd863d0eae1d6c0d4866d0cbe0cbc3af839d09ca1a321cec7250e3a155c0cb87150ab231045fb8c3f0dba0e742ac855717ee0c6c95c8bd48dbb155c2ac834d06be0d4c55d897517c118f62aa832f0aae549a197c1a90cba06ec3938723089e0fe41974443853e352a197c445109e477a0ddc1a90aaa113c0dd832f088618f436e858f0cb6197440684490a72217442791df097230cc9e38db690bb155c2aa8ab4901b110c19781bb0aae15541fc8ab48dbb18f4221832f037606a42aa844f0dba203425c899d256e38dc1fc9536901b0ecc1d883af10191b7631e832f037606a42ab8555097230b231ec32f0c7a155c0dd8555185a13a4221463d8886113c1fc8bdf09aa384a2d4c3f92619110e22181bb065e15542ac8c290aae15542ac8c3b07f2155c2aa8559187606a422784a917bd154e40f803f01d248f2221c32f0ab215540dd8c290aae14dc61d432f865e150427681bb0aae15647198c26865f113c95641bb889e06ec956832f0a8a06ea197c1a9091e0cbc357868c83770cbc357848f03521a342ab85550ab206ec61d81a9089e14ec2ab85550ab230ec36a848f07f250a432e8bde865f06ec2ac8555065e2f02220c65d1ac10cbe719832e887b175c9c6432f8376155c2ac85a8837754a419781bb0aa606a421e8659035e155422783f91c66217422283af07921104350873f0dba16fc71885a68883123c34681a8887b13bc39a832f036a110c27181a90cba113c2208e13091e4eda197c32f089e270c197863d09aa06a422784ef087a2f7c29d92348c7b113ca4c432f889e2f5c19791df088e13b431e4c5d8b8a475c00b85a68c7b18f40d485570aaa26cc2df948a865f0ec45eb844f1b9a123c0d4832f18ba122c26a8029089638dc2dc8c5e98bb13b462e4dcd8c820f242254c5faa560f84a924c5d83522f5c2aa85571366113c097951b08960f246bf4bd79b9a06a432e865f0aae154c2aa84ed025e546c32c8391036e31745eb830718bd373622784491486477a6dbc1a90cba197c32686490aae156472f8dcd1d0603c423c8817100630d469b8db7266a33ca197c3b10b8a475c00b832e9aff0ec42df8d7ea56f16fc0d44c1782ba00b24e1c3f923bd213e0d7843f0a2516a627b8c3e865f0fec2d341a98aae15540d4832f178514e622284470e6a06d4271432f8a7206a4a9895130ab2155419785a907664adc4278c451386305a427c5392a62113c427853b1c25213e0d485a90ab2155426a884ea56f15642aa844f23be11140d784d510ba31122d4d531089e14e40d4832f17be15542d484610a7629aa2d4d5310a7206a4197844f17be155429d8c54865f06a42ac8555178206a419785a90ce64c0423092b6a60315542778c52a56f15542778a689c6322d423089bc9c271114223872f26012f7e285850d0e5e4c2a52dc163256d14e60d485552a5d0cbe0d495310ab615642aa832f17be296c6098c0b184211ec29c8e2894b7296c5ef832f035254c4a89855509d2113c4ce899f186e54dc36a8e37090230f629d850a97bf06a42ab85590aaa30ec55ac4e918590cbe0d485570aaa2f0c0d4855b0aaa2ec422795132a6206a452d8555065e477c22281af075e1354a9b850d0a6e2672197d53114b61cbc197847b28d90cbe39787352a2654c40d48a5b0e321c542aa899d133e38dc240850b1c26144c3358515156a058c1768bdf065e0d643ea88750ddd305e2408e3694b715642aa81a9109f29742308c42835313dc27685a9035214c42ab8559187e15042a28c270ce631020d4c4ed14b654c42278e31089e13b442795130b52156c2ac95350ab6156460b8553091e30f433981a9183154de22291df09aa0f240d795330a2520364068444aa671b6436e85a6aa63103c42795130b52156c2ac85552a5a0fe4a988c132a6e54cc60b84f1187a301aa99d52d07f21564a98855b089e155460995330b5154de2ad85592a6254b41fc9537182e113c2aa8c132a2616a42a981a9183219cca9a55378ab215542ad84f7182554cea99953589e6301aa99c5590aaa156c609867325523062a98d52d0aaa156c1fc84ed176154be2ad8bb0835349443ab86d503524182a96ca5b2a5313b4a94552b9c8a0f5471255298aae1554a93cc4908c2298261ece8d093a128471293651a61296e2ab8559187a155c2ac846114b5548ea2c85f90bae112aa8dc735087a138aa8bc0e51b05213ea8b85a90aae15642aa844f2a46104c1f083db07ce381c63f83af008a01bca8d8e1909aa213c9c792930b36176c8ef8091005a13cc23f8c3aaa370f9c63f83db1c0e546c4275523aa2e16a4a9183e1091e0f9ca938c7eaa47113ca8b9523084e16a41f08cd31c1a34dc40287692a2a0f9c70c8c7f094a549e427952587b6381aa91c3e10b52545ca918cd307b6381ca9283e718fd54962078e1f0aae1554a928e192a2a207440b87a9106214b40b9816f1bd634449bd8d731a9554962ab85590aaa135494983f9184e13cc61d5523881e0f8470f84a10926344470c83db07ce381c63f9521a5de165c9c755178846107c20595132a2e123c1de85a92a46)) (q (ReplayFast.packedGroup 6 0x27dc1c982ef00de1c448dd93bf239e492435680850026005409a816525662b540e8830d257105968dd83f9086a1ab497d839305de4c3c276862d25723924277876102864d5c40c837102c904d64fb806f010a005400992fb239e1ab48dd9249277e178c38881e107260bbc1d78449026a07449ab881925720cdc180859d053209da1b9c37315d904d60238045002a004c1c98ad5256604d420c82991d2a06440b28481262104d609a8143037d0dce4f38aef145a071c1f44333a62e480c15d432d8092533a176c7010dee1cfa16bc5bf067d0b564fb822b2376492412d92fb239e04d4356871103c20e4c177806f00fa0efc1d7814109de13b40a184d509d24ae40df82ed061a051c07f809d005a012c16a8a410e9e0cb416b86dc865b051c17082e30bda28c451e8dcb1b6e07143fb89d50faa056419986cf14750b5e3a78bff05ae28fc18f85f12022441424c912285af071c51942d585da13a427684ef00fa3fcc9ab8f430e820d343ee82d70bde0cb462982d518aa19cc1b985f129710cb651a832d0fae210c9a94a35838e2f9c519c45f241917be5338a6d146a29bc19686cd0ce6148c8e642d785da0b5c1718a33141229a453583730bde19cca5c4a33869a11746db87f70ff61f54420832d2846148c51b47dd8dba0b8c52a8a331b6e1f7419646dd8dba30cc52b8c39038e48324fbc06f27ee021402489f7058e3454900822a93ef27dc68a82ce93ef48f44fb8b0ea47b0afc91e82cea5630dac945523d80de02140248047008a004c0e8923d06e24ac40c4523da47a4adc56c82d115dd4b0609686ad06294ade1d189f2a47b01f41df92b7247a27d622e89f4a56f01f41df81c708be0fa4577523d939e48f44fa52b182ae4f32356c5df0d5a4e32947c137031548f60e283e98ea217ac1f45235a09a12648d2523189da4a4a906c5f107d148062eb927a9c63149c0e292b0845738c4a00822aa1df13bc9c650b18c1e184439f5079a8f251225bacb7507413d0e3ac93e1250d2bee7a18afa9fff19743484afb974a2bec5154f439e8628841718ae49e870b8417289e69d2b18ac31285a69d071c949074e8185c228e25ffca6705be2ffa19fd2470b4e185415c430d861a0cfa738c58d27612bfe57f845916192a164ef82cd1509396e33f86850b4d39061b8924a9b5f069c15c4c03a4d64caa5f9c3fb23bd2bee16f8aee94832bec5f982e305c229025f9ca6d05be300a5a1cb4329c64b049ee4b0594ae2c1416f8bf295bf0b8c1728af493ef2b7c16889f69ae350648674a17850200f46d742738c2a09ca438c59d1ae10b1e43882c7142d2dd60d382ba858f0b241638a3e942f285c16f8b749c731944179422b9c62416c11590789c6308dc858427398b609cc04c82ba9c4310940c64dfb81ba0a2c01d808b26f937367ba816f1fc92e2630a829b1b850c7618e8b889b97117496694249b6f11749a14db3838e50f26c9c1d129dd35c613488789acb165c2c785f89a9348ec0864d2fa29a128c8974d0b8eba4a1a67fc29f23b933be0458dfa99c712749a64c9f8082351262fd2df17911a962b086a498bb0d64918447f8c9e03ac67f415d82ba11fc2864c4781e6048c09c928e988316cc71c4c3f8b6a4d32613c0472a111b7636e845f08ba295a2a4d2ab083a152260bc58b0b2e1a42138c271013248325fbc50709092f867a193f497bf2f54a5e914297af510457842f181e20bc25ead13122560f6c894479588a618cc3ca4bd18bea17dc2d34b859616109a55dc59b0b2617ea2cac5950b1a17e255ac1e3188d270e351831292eb1a8c43f4877a5ba0622306c16d1511131e14c8d7088df175ca5440c5898e39c420a8e21018a031c55a846f193d07de14a81f6818b105471080c51aca398430647898d8a13e2130c5610ac61f9a062c2611c42108c062460d956a327a237c3d70c1909862ae856308ce270a062ccef04c2327c2378e21018a25d46be446f88de131e2ae8563149911be20a8e70818b157439b8563091e031474a93ab1d0212641e293d507a71b14a5340c58946125c0628d2e84c333bc1308e950b660f4c72d82350f124f146d984032812036473843d384c23a542d98cef046a022c01d89751a910986677803b12ea075c11a80d704c239041d383df018e16e41e98e5b01162ad471080a908de1de43b1887726d634ba1e9d3c51b6650242da840b1c41098611a846f007625d42b0856307a6364c2638e5b278a36cc1548260898f131c3c4cab51c41131e04583a90ac615841e98d93075e035c11a846f007625d40eb87891d0202a43bc87b50ec6540c43b80f11b6634bc1e28dcb0c2a131c2eb865f18b911be2b0856300ba017c2374ab58ac2158c1f283d9018e1f9c72049c38ac639c45ac83d507c6031c72093d5193d25d64ba827d1b6525d639d81bd0ac2158c1458cef266a0aec211841d07a6388473883d51c811f362d987cd0cf521de07580e91b964f04740485d81d6126c427c64f08ed15f62be9001092e3ffa2bec4a3093243ba130c089109e15fc2be820384060982427c1ed10421e7c415c5830f6a0982410cce303d920363c3810a8e234fdc06891ba86e70dcc274868c8e1f149c0e292008d0f147443b44d18e221c3c23584d10a061a0641588208c871a1c34085a683770e4c321873e8353113c0dd880d035213dc5c2480d89e6) (ReplayFast.packedGroup 6 0xebc1d985ec8f373eb43cd8fbc9127126c7d24793824a1e4c3a7c3ad076215143a784268f270b0c4dc819d133204942a284652452260c2f58751078213b44d44125927624d409289368e9711aca1d41258e9604943c945ed8d2e1a642f647938d9e155c1c382c3033a0ebc1d883b3115620a428b88af0f261a644488849107615b422784570a72229a448c6330c6a229c5188892824b05443678557070e0b0c0ce81c708c64a8c41d81250d2e333c4484125824a0b0a448c8490c6618d4537897a824b155c56d92a3108e20ec0e383af0766224447688490d2a138c09287710182030c45e48ed8c6618d445ec94714622442448d2a310761a644248635121e0b940a348898c6618ec49048238056006409147e1875a0ecc8af84a323491e6e24b8fc28e9f009c00c92ab0e9318b405d46b9875a0ebc1d9948113ee0504919874f07ca0f643a8468b9e423cac1eb8f44858722f449189c8833b06742798027075a00641d8868b04f6225c2a586b90176109c2338a310586243a3a0c2dd11c91ae60ce88970d1648b416c88a28d170674345862d11211a2e0ce86718c5a23f2329c45108ba262a31cc81310c219ea0cec19d127d05362d1802b029910be1d883b310924d6c3658b06829b053490e9356833b53ac2d185910d1600ac516874309d213cc49989370d72243c5188147125a0724228856f107e208c5e48927033a0c7c3a088ec833b28c449683c1028e07243a184510ade20ec405883f10464f8c0ce842f148215645cc8a67109218e45f288470fc221ac444827b075e1d24652865306a619c4494879b04ca430a35cc4e9126615642798937173229043a18a670d72231429381c50ad620ec5cb884897330ec41d986cd0d9624a452d8934972f18d449d4a41875e0ecc34b869914811ae608e83ad07661ae23ebc3af07661a5c34c87d6961f15642ab89a8928f0ebc1d989471c0a25fa3c9c3af07661e4a35cc54d0991194e329866f0d71246e2f5895492230ebc1d989111c0a246a131c65704c50e2ea6588a2870b0e141c58147123d2c1e4da8a5b12c5248e17282d1028e228c68a892295b70b941688147123529be518891894db18d44c54a6992ba296c4d44a67870a0e2c0a3890e9483249c70289328f9316d4a07426381e20cac17987c904c502360ab834280c302340304a3d83ae00ec04592ce866716d460a430d86660c3251dcd151145242e68a837c91fb242c17282d1028e23f24e0c77b0ee601fa47fc34d072e342c45148c991ee0f0447948c38b6a07b243ec5d1291d1d0610392fd061e09941804533852a093a289c3d91f6105e62998a68828f228c0bc81470a26231444b893b039a14549169211127e28b434c874105ba23fa3a0c745146224b4319855b152e2b6c494893726b620ec9154513828e228c44b8a3b0e82168c01588c90a262a5c3eec3010299144e47282dd1185051e45181790fba225c5188147018624b20a3d4eb152e225c28a81470b4600ac1808927029b07440968e830625051e51888f9152e0ec41d9887d028e05340a589610a261c8c7f948f98aaa15642ad898709da25fa43eca9711f23454494893f10fa28b43a18c5c91f30e240e08771024a049c1d783b31fe61c94271893291e323c452d88f88fbb28ec45147d792a238144d5479391363814457456d8e9a159a0bcc8a302f228c42b688bd24521e4c45584f3117617ac4538453075e119c8be83c109d222ba3c9c8bb0bd6229c22983ad07661d441e088af09da119c8d191630922469a3a8c3ad075e0ecc8c391550922460a2b6ca310ada13dc45588bb114e114c45b84670ea2149428b888b0fae22ca3a8c3ad075e0ecc8b091a122f60f5c24b91a723521afc3ee456d917628c44538453075e0ec41d984e7115e0f042b6888b27be07548bd917322f222dc27e8527116638a4460456d839a48420bcc8a30ada05e23a5c74b13821d444e4474b8e961d344df4741839a0e7c2c8859f06e218ba2b6ce41245a53aa0bcc8a3147a009c00c80bb118a0e8c54b80a3146229b449b81790ada532c4b5456d979a20f43c9856d243633d45334179946229b452081790a3624fc534893482f305e42b6c34d26ad05e60a581c102f21e4c41e856d0e823fca536ca6d137e116c4c34a6d88b2118c4c54a6987620ecc7144a6792c2051c98c4a578d9a38c2520cb97179928f651883ad0762109c1d1846694771d647f948e391c614a4293899e91c7235429188e2946f168c0158591075a00641d981230d1e308a451cb07114514d629a87d6946b0ec41d986d5187928c63228a3094670f043898bc894630ebc1d880d1089927de1d683b31206459c24d902a92070ebc1d987f707ae460424c90368fef46b424c90548fbb0ebc1d983d28faf056498c474f875a0ebc8b68f210e230f7c8a946dd875e0ec43188633089a25ea356c9a305ba240a240c3af0762030406184808be302e4a7545ef81a247822f6c94b1c0a264a240c97b23c224621b9d019203e13f480e433783964cfa199c35f150d0c365cc8a8685ab072ca2541bb86a652420b2d2fb262e4a4a09ac1350c02175c877413593ee0cb416a806f077e04d498b9203056e059457d807d1a2a06ec3af8a4d06e506ee14c928682cb0bbc03789f706664c5c90182b7079e177c0648ad502ca06ec19e928682cb2b543ac94d8826b))) (q (q (ReplayFast.packedGroup 6 0x6540bc819d08ca25ec4768982837706540bc819d03761514a5f922902a60e2c16185eb033a28da0ddc195024a0b0c0ce8027003206ec1e089930c7625743168545120e22bc2a49229135e236405d85eb0a3e02947e541bb87660ebc2b89181032a05e4161819d02a648a48c185eb134626e428f88e4832b049416183af07620ecc1c08505032a25ac52d89bb037626c423589cd245217ac1e091828377065418184ed138906561c08125037607242948535032a06ec0e483810a52054c46f41c9832a06ec1c082c30ce607242d18591033a1a242f684ed0ca5065616185050ab61d0c36585a30b22067434481c9070219cc0dd851d0c6a523443a85ed032a10b442486990d2e15b42b584ed129906ee1c082c30ce61d0c18185050ab607242d18591033a1a2409283af07620ecc4b183850fae296c4da851d291a159c43a842f085a06ec20c91928a6b0ec41d98a5b0a6a23322f8c3b1076622cc52d889e8adb168c2c8819d0d1207241c082c30ce615b42f684ed0ca61b2c2f846538a0a04941e0863b87620ecc53445f18ada168c2c8819d0d1207241c082c30ce618d40ca85050bda10b43a1855b0dda21d42f888488c6b3a442b88e788be3290416145ed875e46242b8917e8adb0c0c49b456b8dba0d342b5922f114515ae1af81531189159e8c4841922fd0c0e16181c9070224fc291856d107a2154181874d17321ba2282c3810586141433985ed131d14162828567146215ac48f88b705a226fa2b5c5670a0a0e040e482c30e9a17b4291856d107e20f443588550de20d342b545ed9462249446082d113991666092896712260b4444f456b858606741d783b10766529c27c86950e4a1cd470286b728ae113448d831b034e0e8445145678a0a0e040e4812505860ec41d9898f12b2261c3a18a5b0a4615b44c1883d10aa5232282c505070207242d18591033a1a241d683af245239dc74c81410d5a5272282c3810b4616440ce8689024a0b0c1d883b308ca262c914898f12b217ac3398a5b130615c4a7944e3923222ac16889a28703067449741c9833a07244d18461115507262d18591033a1a240e4850509c60f5424c83af0701138e0e483af0a0a168c2c8819d0d12138a282c1c9075e0ecc24b84a307aa0f8c81a81411e51138e1d983d523090e061f1903b02823cba0e4c1c9070214f40ce94ff0b4616440ce8689075a0ecc8b581c907020ec422783af24aa14142358547033a138c329898689c7113c1d783b1076614e445784e313551416227819d075e0ec41d989830a8e14e44da88b309c7118ca5f43818392113c1d683b10be2109a0e4c1c9089e168c2c8819d0d120b0c1d683af07620ecc1c084e30a0a159c33988e928d6147c8b3915308d610ac4d88539131d159e1d683b322de45ac27e88df0a5251aa282c5a30b220674344812505860eb44b589610ce614748b744e38b4616440ce8689024a0b0c1d683af07620ecc52d8e1312d6256433992548703168c2c8819d0d120b0c1d683b3070245ac33988c108c227321c0c19d024a0ec41d983810aa2296c4b1889f08c6259a1c0c19d0a6213b4271846b070222ca271c8af07031184a5f41c98b4616440ce8689075a0ec40e494ff22b90c0e0ce94fe83930ebc1d883b30392125c1ea91748393168c2c8819d0d120ebc1d883d522ed06ee1d683b10766456c8ca8497233906561d891930ae246720a8c5a300560bfc998414d84ea4b6a092c14d02a604920a6c14d118904960a688c5126e05440ce892f05860e043a186cd0b4616440ce81250d120ca401580270b3e0eb41d883b30ce6148c0dd90bf0dba051c181827921e2436c195914d0dda060c43d8427108651120a8c51505860e043a186cd070e067436e81510bda267c4a58555032a18d40a3897b123218ec425884328c9054628a853d02a20b0c1c083af076624dc0e486952949072628a81c90aaa19cc3a186cd070e212443a86e8839306ec45181470ce614543a186cd075e0ec41d98631039214e4226844f036a159c271883d0e4a2154376834d251107264448a6d122d06ee36681c9037506561a9831b216d054636e8381058605440ca89ab0fae26d44a884818e961a0434341958dba05442cc893282a32c3c16183810e861b341c3819d0bda267c4cc8993129618d40a8897b032a1f7c425863b1232051c1a98480832b210c41387fd0ad6159c28281950856134a31aca31123222ac4d192a30c6a46d236ec3af076638140ce84f88b330b0c414893489030c6c3f1414d829a0e06092893e829b059c1c382c3033a0ebc1d883b30d9a1d0c0a6851511c6148429489990bda22ac4d193190a1638cc0d681af0e5a25ec24086dd09c6156c425944f132505360ce892f033a168c2c881250d121b3416183590ce6537c3878167065200841d6859907661d447d2837d07020e540a3814d0746086c7f6891e8ea306740b38822824b28d409246ad89361f82092c19d024a0e2e45589a30d5a0b941c54125824a1e4c3a885450d73147c914819d0b46164434786b88ea322f409282c3033a151491488fd02a6235447288d90bd60f043a848fd89da049245ec8bd024a23f423288d182a6234247ec793024a0b0c0ce83ad075e23f44bd851f0a8a262c91485eb28fe45b40a0890291fb22f4232812491db11ac4bf48bd8e9e04922f6c2c3033a) (ReplayFast.packedGroup 6 0x649094131803204c236ec01923a100b600c802c8b4f00642d346cf8d9e09f496146cfa0ca0a047b746bd8cca141c2464505a3e23b920e2c1c50a090c361ca830c88db16bc23646b9808637a2356c0cd16211a7e2dc93c6899b1694266469b8086230a34bc75328391a563328bf68d0f1b54a23468180763102338c5b119c5194e2d7950688fb14dc23e463ba37231d2161c095058518d60d48d248c6306a470a461d835232422f8c1a91ce917b60d48e6e8b4706a46c445a1835237122cfc1a91bbd16660d48dac8b2306a46ad456f835233922b6c1a91ca115ae0d48e688acf06a473d4549835238d229cc019054e007c9414535807252d2282c747257d134601d949e899b1a9c440448184f62c5a1c4d34b1e590e1e13f8c82862f19743cc42cd803e0c5c16682d112e50c5e5bb801e8343068400f82cd112906869ab801f12e60b44450414b835237da014c0b9054900960d3920e803f2434012801f08ce24341c3802902960e2422c88b8805322540d088eb121a00a49ac8735062e1c9c2408ff3128512064868029070e133424093590e5e1cec39383930b26471c8308a3309de25ba266d3f326b112069ac8727004a3fcc4b64029870e243424082e506520e541c484cd06a600a431689ca899b4d6439a831712a64b4c18d89c709de28cc4d64481921a0b940f281e103c64d6415a872f28de25921c4c02513110e1e00f890d137a4d6445a872705ca3fcc4b841a1921a00940d08387029622e422c8988870f164c2cd821d03be07842fe90ba8343007c4de82e31169052e00f890d004a06840a588b48343007c486802508c6116c4c2414b88ae2292093c1271366238428f899c824f049c46e851711a5049e28d8525132d00a64848973069e2592012c0d10c8a2ad200fc153121a4d640f181e1056a06bc39793170b4a00a401285a109e6007c20085310a1e13b492d401f921a4d640f0931703c60ad405e8735062e13cc0da81af0e5e1694014801f070e14442458505024e229445c88990f2a22b2093c90d26b21c9c0f181e1056a069c1c3857b003e4c5c39781af276a144405e8735062e13cc0f2834b0c6206842ac8481038213344a2897912ae26041c4869b024e052c28f86cf09a2221a266c5a50052122ca2a894f1292147ca784481919e515446341a1921a4d640f0931703c60ad405e8735062e13cc1c3872f035e007c0da85a500521444245850503ca0d2c318897d1322235c4d689a70a3e068431682dd12090e1e486935903c24c5c0f182b5017a069c39a831709e607940d7872f069606d431885a50052007c28a857124a214c42458505070e068445f8899113a22c4454848111590e1e4c6894512f225f44ab84811301068649881a1118e232c46e88d30902239a0d0c1a112be25044ad896512d20e2434d8745109906860d08953136e272c24089a0834324f40a583870382156c366874518ba21ec43a8811034221242668e2289031a6c24045058e6a517a271d0c91f45134e7b3828120c5133e13e828b1ef910ce55d822a885f17641259268885b135497d43b3868e0d0c30e8c1c87631af4361873e875f4bec96043ad893e1264890439b8d3e17921ccc04b01090e2e28f85290a4a31321c2c35917510e067d1914102de406a167c2c7059d0cf65de835f15190c0e58282df95be3a044f7417982f23c3c1ef913082f30f641eb8f18803305e400c82e5112d00ae1ef90fc8033006451d8395005600644aa88bb09de13dc4d789bf14662454518898a85870a5c19e41bb9e0a0f5c786419587b20f94887402b83760ebc1d98e05005606520e4c24b0bf906560ca8019075a0ebc1d984f50282268ca5f8be1221a440436283d7224500ae00c92810b4600ac1d883b3039106ee00c9281075e0ecc70285a300560ec427a81bb297e072652d8300837706541d683af0766443488083d91e11067620d8188833311342334195803228ec0ca8199111e0b8445d4199832a46fc51888f907360e6400c88ff07620ecc16f88f309de13dc27a84550186232447b88fb11ea1c4c519856f11de20ec351880b08661c6c38b84d3099e0664235930311e106560ca84f7003106568df8a3107360e6400c86af149a0654491898b09de4cdc0ce41959462293400c88a7116e22ec2779337284a22bc0ca889a833b25544df8c5f135d06569728bc882f328ec00c41518fa21e820a6c72f0e19051e1f290d4824b193c24b8b62804f1a8c18a40218eba0d94943401982f206741d783b30376006427c8e05032a049431681511201006613d8179032a04941618019113e22dc96d802711764cd44488857028d006613d8195024a00841d68019075e48a4013854f083a39dc042814d05ba259a0a6c195033a164436b836f25b64cc40a89335015e4cbc392870c804f05e40ca80270b3e0eb41d8854f084e119c518814d0b3106ee0dd888b032a19c43a0888a837705e40ce84f90376106491481bb02f20654161819d0b46009c1d68019075e0ec41d98539149a072405d93b70e1639dc74c8141254a5274a1b86b502da2f7a0e4c62d032906ee0ca81bb004e0eb400c83b10e92109a0ddc195146a05e40ce8467146206ec35c84e28377049448e85f105a226e20bcc4ed032a1d3c0dd81c9032a05e4161819d076611942a2897b11a2260c4c592290a3e17ac8d641c98376)) (q (ReplayFast.packedGroup 6 0x214c43e87970cf2087407286af26c61232087c5271835023e0dc8737024e145412e84c927820c4c45a83a7091e157c2b18d131c5a36fc0ee80e9116e0814640805f1ce6043c19487870ec6021c5858e0f0116023c66a8b891b4508160748dd9116a10bc6c085d100ca0c1c3cb87c70f5a089c102425d84ba22e446088b79a2600fc45b48c18082010c45dce6119f922e645c8041006e31aa45ccd130066320212ec8b904ba22de45b8d4c84bb22e468981270952386c0758dd9116a0e9c24781d724e22acc8fb87870f1636043d587a500ca088472e881f0ec60a9c12e827b010e4ccc6d148b9824e22d424788b7117216d4a0f8c7d0fda1e3c10e86c50b72049c254848f03721cdc93a9363062a22ec45fcab301ca0bfc2e648b9824e12a42478d5f19fa03ac087878b0fd20f5445c48bd8e0e36d245dcd090442340a45cc127091e15742b183b70b6a119c6ae48b7837206ac7308144916b098409388b51aa222dc26086c524e2093430048b784c222d46a88e09024e123c28a8e4d116e132468c93c11aa6370245bc5b104c2049c24784ab1c7622dc1db87e910a64dec33d86e71bdd22de13080371b0d22d61308e09024e123c2da8c7d04c2376c09385150372158439b855f044208e46c28c8723ee10bc1898141177d22ce18382f08bf709342fd48b18bb217f2457c73b037a1ca40d581f707420ae416748ad87b23532455cc7b07b237ba451c8a31c2e0f6464948a98c2a1c1c14c862e914f00ec5b148a387aa0f7464048a18016213a44cce0f278a368a416c64f0ca220b46af488f824e123c9dc8d82905b4f046a0460387ca38b21bbc9e113b614644ee437581ae335216dc5ad00820eda118cc9f23f5049e16d88a1001e0804063882d045e08c409393670c05049e16d88a1001e080439b83770aba157c1ba81270e76158493882ef0bca13e43108824905b22646ec88a1018e20b445080c71132376417783d71bb51e266ea87c8846308c41ba855d0abe1e2243cc87918151e265398b030a362c02118c2db0aba15843c482db04621714447849514f508c64478491092a0b6c0dc87371a2637640a08c811142031c0078a5f0462080418a8255239236fc1838ae09143224416d488f85b64eac44c8e1b093e34ac0a08c97111e227e1f280c6913318ec16d446b96f633f21bbc37506ee227c55c43778aba157c1c583770a2e147456543778abe15741c58ac50a462afa16dc3750aba157c16d8377113211ac45088a30a4a3122451c55d0abe114455f48a18a2e147c563446b88d6147c2ae855f0ac62aac2928c1a91330b6c1bb855d0abe158c44c851f0a4a114c60d489985b60ddc1ba845308d715742af8563155a145c555437791420ddc9d7846b09422262235cd391cfa127c23548a18926124473e846b882a38b21bbce891cd6127420a8e1a85b70dd4394855d0abe227c55c862d06ee2adc16d8a7886ef1ca41ba889f157218b42ae855f06ee146c5a58c2f05b70b6c7f98bee86ef0dd444f8ab90aba30cc3168b4d05ba29521bac55d0abe22841ba852311190dd61bb846b0aba228c4538bcb0aba0dd45d148a78aba0b6451448a5a732378a451c8a10abe145c513837705b2145c235855f178a0dd45d048a1913e0ddc23588a1173a0dd45de48a185b2289244fc55d1772157c44ec519176d226e2d890b9283d226669c8493093a34ac1d28d12912f1934327865124ce372244ac55d0ac6119a448c6c524ed223e9d792770d8a4dfc744849d1c35223628e8bc291171b143464889967e0b945ad4377911611ac2ae888906ee2ca2444c889111a1474445855d17952236447888b911211ac2af85230a2e2f141bb8b269113157c5db8889177a11ac1bb8b229113157428c8bb888d72224235888b0a46145c2af8bc491172224235888b0a322ef2445c55f176d11ae444888b08d61574447851d1771222e4458515035606cc0c693af1336063a445c8890aba222c447888d1771223e2ae855f178522362ae85630a3a308422a8a6a88d715742b0855f188a31342358c369117158c44585170a32303c22c8a589117157c2b1888b08b23022445ca530a462992444c515035606cc0c693af031e02e439887290aba158c386841d0826108c96c8a4d0abe37e47298e171cd6357427e849105122d2a440c64f0ca2386c9e08dbe90f71884313879290f3116422d8c328e37032c067871a88eb03ac24c84748b272a4c2908bc2859b007c16682d1127110ce1e88e76859b0b342c9859b176a077c0f0843311190b3668a82cc80f706e40de807a90ef16fca3348718b6e18ba03bc07723fd21b63cc818a813f027c30f827490d7033c0164857889246ea426c06f0731212622d8a10908703ac23b483d8e6a1c9c364482983ae4e72413c65d0962496a0e4c5d903911fce2ed91c4867f174403282a9078e1fcc72e401980320cfa16bc01905ad209600c8e5a9047006474a481180324c6a407c01910e11f8e00c8c268fc300645e846438032190a314c0190c511f7e00c95328eb700643ad47d7803221da3e8c01913491e6600c92dc8f270064a284753803253da3a8c01925691d3e00c94928e97006471b474980323a123a2c01910491d0e00c880e8e83006495e471b80324cb2389c019248d01ae00c806a8e1f006443c46f1803221b2376c0192449064e00c81928dd3) (q (ReplayFast.packedGroup 6 0x35c4fd4127805e10940624117995638b41ec8e4c821700bc06284b90b8e1cdc0dc831503be1cec39881b30cbe537417f82fd0e1200541a491d503fa09b4412825705de0e6a03dc02f018a12e4448402f80f6045c093802f09822fe2017c737037201ec08b800f04020c54063810b044a16bc093848f270e360c3d380e5247600bc2e6865f117d045e03d80c70216045c11d81dd0e6e1ca436485af024e123c63e84fe822f01ec08b8c7904ba05045fc425d80f6031c08585af024e123c0ee8dd9283e1fb43c780430a2a041c1dc84c9278236e20eec1dd05de17ec03d825d17f2049c063810b0b5e123c11d86530f4e48ec086816f0846223a12ec4bf024d077603d87370e521b2408b80c718f24ecc655410b80f606e40d5846b26ce051403d810b001e031c1ba846b14be0e840b793711bb208bc093848f0e6e06e41008315007209743c387ab05de0db470481dd1b7d0e86085937100f6042c2358a5f26ce0dd428a8729035606cc6ec8cd517a60e840c68ded02e20e5c544410b80f611ac1ba80c70e521cdc364810b1bb213fe9d98e2c8217042c301807b0e6e1ca436484ff084633e227fc07b09fd042e301810b05de049c03d87370e521b2452f9367018e123c28a855d035606cc2af80a302de062c20a85e50b561ad45618ac90a3219f22f2ce4d0bca39f2301c2ef0bf7376c2f284151bc1179603d83db018d042e177807b14be031c432923b0bf617946ed810b1992105c1ed8de08217049c24785610abe05bc01c810b077203ac4528db88bf7219491d807b14be049c24785610abe17ec67c816f0072042c1dc80eb1ba64e6474445fb85de393403d80c7082e0f6c73e45e580f6164e39b87290d9213fe9d980c688d70dd408b807b018e049c2478c711a8635349b88d6f084620b465a83c502de318c6a4886486eb045c03d80c706ea010452f846a86eb01ec063811706ea11ae63882ef07ae35421bac07b018e13fc03d8a5f26ce031c2d68127091e0edc3f6878f076a1454100837509924f0493882ef07720f5c6e043b9824e123c52343758e6e06e418a807b14be031c2d68127091e0edc3f6878f04ba05bc0b8836d148e36ec5e98cc486db171c39b81b9062a077c03d81270e7615840d985630cbe0bfc17e8015003a07fc1e685e50b4e09b41b684f51b69097608580e501d203ac01794891b910776183887c822f01ec08b8bf9018e049c25f81dd040b0f946ec41dd824e01ec08b8bf903ba12fc102825c858f0f946a6425d80f6031c51686b50c050816260812683bb01ec09387290e6e13043644117835606e403e810f820e051203dc127037206ac03d84bf028a049c03d84a7021e045c7308d5e821f049c03d83b903ba129c25f84bd04c2123c1028ddb1c9a346471d8d85007e043c11087cc840b081401f812700f60ee40ee84a7097e12f428a855d035606cc2b184230816105408b818b1bc63a246c78ceb1cae39ac2d9822102de022c21581ef155a1e9c22f8781014d0816093807b094e12fc1028d2a83bb092c27a9274822f043c093807b097e12f428a873b0e6206f439481ab0366108c205818b022e081412e81dd1aae0d340b89217049a0e843868295058d09760878117040a097428a81b3024e01ec25f81ab0846062c20a873b037a1ca46ae8ce7242e09340b7862d052a483c163ca7505720b1a12ec4fd0aba157c2b19236840b043c08b807b024e12fc1dd825d19f9045e03d84150816108c09384bf097a098424781171a3234e46578d271a3e16cc21584fd011619ec42883f0822f14540d9812700f612fc0d584230316105420584bd04c2045c0b789951c9a399466e8e7c822f049c2478cf919c2193c2d9863926d9043e03d8423022e1b9c087812700f612fc1dd82610a2a06ac0d9818b040a077420a825d1aa211ac66e8d5c84bb485c126829f115d0816205807a83bb355c6f9829f242d045e087812700f612f42fd410f824e01ec25f84bd091e14540d581b303ba062c08b85b3021e33e4075803f02de102c0888e65011e1e1a0eec42300f5045e093807b097e12f41dc848f09ea045c6f38d3901d6360c10e822124ea367208bc5150366049c03d84bf0356062c1dc848f021e03ac08b8d831992087411092751975043e093807b097e09842ae855f0ac6346420584151a3e349c27e842b021e337208bc28b10d1023e3f7881310c501ee047814103ba3204093808f098238b42558e1b1bb2123c2ae855f023a01ec6a6803504721f342c985270a322a4203dc127011e045c08f84f503ba32046ec826103721ca40d5873703be16f424692d7062a01ec016920f01660dd450e41dd811e0504093808f098222d412e8205116a07741ec8c7083bb0774093808f09821454398872903561e5c1a686e707421c341cb8ba88f2f0984455937b011d12362de8249243d0816093848f0b6a081463e425d87b232aa102c23303bb023c0ee814118f107761ec88b4811f22d4093851504ba1324047927103ba01049e08127091e08146e9848d076e16d42fdce611add12360748d44840b4f04093848f0ac2157c2d891fb0fd2214c6a9820501ca12342cb864d0b1e19e435785ff0bf6087463e8d40840b049c247823083bb06e439b93c1062610bc093848f1a1234e46838d030b620c1c0ee941f1175077632885610abe1f943f487ab0f8a) (ReplayFast.packedGroup 6 0x3f52155c73f043a16cc076800d26fe05862118f4e81df0a2c07740c5882a102c84e400da6d212fc20a873f049a08749b484bd094e003420580c520a63f8481f85b301da108c7ad40ed85162062062d3d526d21cfc10e824d049612dc253800d0ff6102c166804b018a3f8c7ed8fd11fba10ac27e842329063d2c06e808b14921db40ae850d253a36f43d9881102c209e457c8e5c818b4f549b4848f0e7e087412584bd096e129c00687fb081618d42119483018a09ec145827d1eaa3d747ab8f4d085613f41399313175d03160eb83ab01da031481890451fde346c7ab85b30c9e01942e880dd0076229c0f584d110421f3435986b10f3e0ab437287210f3a1622062c4fd018a40ec7b0842b01df20642bf880c818b16cc40c81eb1eaa1e7c21580c481db415c7ae90410b662062062c7ef102622841f8400d8e7e092c126821d27aa40cc7f88fdf074e01942e8800d081640f2006d369094e411c25e904d0c9e16cc25b90491a4218d424784231eb200ec1458a3d001a2d8c41080c501de03b430386090d661ac415580db110d206606e803b25e21fca406c0dd0116494c3f947fb89e22932062c03b091e12f425b84a7209a412482385b30f9a501c0f685210f3e1e9c4098781018a213a3b6c42b0eda0fc427e84a71fc11fce01d8e1c8f8f13cc52647ada0e6087c85747a38c0234541674797844e08cc82f478d93da0f044f841fd83fa0bfa2ffc87f12ea17542ff461b8c3610023c3c7df0a211dae075816f0072023c4064753910a4a749cc473fa6d213d4300415f82be00b239dd0a302de3dba39bcf6520ee05bc7ea42219ef608847ca473182be1ca60ad802c8cdf161433785f28e1300c49bc46f1834e4aea376c391025a031a34bc393025e072c1cd8819028a020c3cc468984de057c96482b88cc7170400c407580ea01c406346598c9e11d231dc03902de47e231cc4bd1af50c3e18794150911180e0bd80c68bfb17f43019053093a40a2301c491092640ba2fed04f20ad17ee36b83690e1917968fe939486770cec04e8c5a8b9b027406345938d461b222b1c1cd02ae0d9c0c445618b6600fc6398d3b10ce1ea49c3455f8b6e1bc4a66455d896a110227fd4e10d1101de5708a2d06362b92007c00f00ed12be00787f28763003c1d8446b801e5402228c00f20f11086007928e87a7003c8584337801e0cda176c00f05d90f160078c468773003c8f14271801e09c21d2c00f1c910e8600790608737003c3a94375801e51e21b6c00f0f450bbe0078658858f003c8fa426d801e4332130c00f24c508c60079326845f003c9824137801e04da102c00f254107f60078662837f003c99f41b9801e4d12035c00f00d506ae007926482d3003c3764127801e47aa087c00f23c903ce00780f281cf003c39f40c7801e06fa062c00b000a02a203dc00f03c21bcc37d862124ca169a017c0e702d20442007c563021e01ec01783c527aa003c06281ab07aa3462017c12700f60314007810f005e158c5b793d507aa336a03dc00f0082031408785610abe158c1ea83e12526031c03d8e4d094647ec6a987ed1b821e3c9cc8c6d1c7503160dc81ab0ac615840879293001e00bc06287290e6e2fe4063804107ae07f493b86c91b5238ec24c80eb1a8a07720fec00f018e158c2b0810f25260f5c0d58bf9005e031424784b9094a39341b68e3a837322540d58d27005e03140dc84a51cd603ac03d8e7d001e128c11841b9801e06ac693810f00f639f425185b1008237840dc873724ee1abc23f8e6b2782371c18988970f1a10bc1838d8a837b01b412592ae801f00bc062841f001d06ae0a0810e822f118c57e400f821e0bbc704826d001e38b403e87290356158c6ec85930bce045c1e081bd07d61fec4208697241e2e6a0dec10f05de382408b83c104da158c22f8a22822f003c7168dd90b26043c1778e0904da158c2b08bad08a2043c03e87290356179c1f587fb10821a5c9078b9e8217165c2c785fc801f18ec007812719a9003e01780c5097218ec0858891078a00e4007410b8116022444c400f805e03146d4863b1c3603ac08782ef1c12224400780651bb2031c11781d904020eac3b1876b0f3e1ecc329887d1a9a0c1c2e38dbf0cbe042c347410f822e00bc062855d0ac2043c25c84f90c7649c43628c81020e031c1e28b590736319a087c02f018a1ca42ae8737021e07f425b83a5294e1b249bf9270821f045c655810f005e03142ae8561190249c425784bb192e0dd427c864f0d5e226a08bc02f018a06e40d581170976051208bc1bd040a043c11c8035005e0314394855d0ac21cdc27c86af0d9249c413084af26fe045c2d981ef0f4a214c16386790742382420c88a287430f6471342c79102193c1ec8e3a837b049c93881bd005e031426281071b52157439b82c7113e0f1466a42c784c20f4a0dec02f018a13146f2410f837206ac08781bd18e233f416380c704c24dfc4568d50858f06f463885e7005e031408383c5196a1084163439b805e106c0624205837206ac0878c791a120814130937f1bb60f646ec4205805e031406383c51992108410241bd8e7606f439481ab24e24d9c246920f057624aa1baccab192e125c640436d81d608c2136c55d0ac2158c5d883c11781097625b8d7a83fb00bc06285610ac635e425b858b151d07762d68bea8367)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x226431741dd87a6169a0b2c01d0fa101a60b282c104f60774034841d03f501a69f282d7113e01a415a41fb851216dc0ee816503f60b0413d84cf056e517434f9468899f16dc98b8423086222840d380cd24a2495c52693ea8513059421181fb051107760b2841d03b911d60d781a7031907760ee806d02ca0b0413d8d3f24d60b5a1d5c72d0e461b2216bc045034202ec0e5874110c507760ee85d90b6e0b041c9827b1a7e157c0874289a8420a2476c83e721210a261f083e31dc907760b284230582104c22491bb1ced05960fd84d30c2a0b041c981a104f605942db81dd0c5e0a2498b84670eae16dc30a84190c5e0b5c13986d7040a043a16bc72f0d3e1c320eec1fb03ba0a34160816505ae3da41d585b709a618540d0827b051222921d5c00d07564c5a16bc1fb03ba0a347b782d707c63a7216bc1fb03ba0a347b7816509a60b0413d81a105124c5c9ea83d51ed505960ee828d03f63dd416b816511290b4e1c982d282cb0b5c0fd81dd051a3dd416084151ed20f5c7b58165028213547a58f71093203ac020841905b64e6c7b942d783f607741468f7505823dbc1f083db07ce3da47b58e9d0b820ef4274816485a716fc16b84cf0c5d07760fd84d30c2a0b0413d81dd262e417423a85b7111e18bc233841508320b4c3ab907d210e0874448907f27aa093a448c1fb0b6e134c30a827b0c5e3d9c1608393054e39743d987eb0ce2422c36286f30741223e0fd84750b6e0b040ee931709a618540d0827b2106223c76b83e307ba41f483f8a4d0c5e107c92b85d70eae00443748c9b0e19223e9ea800d20fe0f5483e447583f6223c23a888f03f6422420a907d07ae41fc03782c103ba4c5c1e681fb111e101c84090891ece16b40a084d51fae4214075849917d61f940478419210d223e0fd90890582077498b908311220f841ed907d20fe17041de888180de13a41e641dd83f6134c16081a104f60774144c5b70c2a0a220eec1fb2112229c0ee907f07ae22020eec1fb2112229c2f192fb0996077423ac88f110107760fd888103f6134c30a81a11156169c3268141271e3f5c84281dd244211d2455c1fb0b7e1704845907d02824e3c7eb9085296e335c8fd48a783f6420c44883e107b641f483f85c1077a13a497d428ba2720f9478842898c5e09f61c982b10bb2226a0fdc27d0c2a0a24160827b03f6108c145841d113e52842db88a58c5e093c16948a3a26a3c4c1ec912a913f02545c4932b02ae109444f88a19a7e0aea44fc045034e14e408a818c851709f430a82c10726068413d82b1051616dc2ec862f113717e444cc79302d10a2e13d81fb04fa2e2404a82c1055e0a2421181a104a61074a504253808a4cac36e833683f709f430a828b05120b0413d81fb262e094c2db862f05a622647cf800d049d2266144828b1ef2087c1609317054e093c9ea8fa11cba1eac3cf87c885a752ac169875916e9094e16081fb262e09f430a828b051209ec7d488991f3e170431784151f462934917925115aa069c1ed825305762fc47d0489985120a2c7d481fb04a222620fdc27d05160a24160839304f60ac40fd8fa90b6e157c2ec810e83f70a2c14482c103f63e7c20a840b1f4611248dd83db1f4107ee160889904160ed42d7823705160a241eb83e51f423a940a0938f03f631f244cc28b05120f5c1f28fa1026a3a92267c6fb05dd09f6144827d099e108c86282c1249210749a783e126aa0f8c1ea8eef27aa431a44bc4dd0799134e269827f051a3d8a44ace9d07ca10547b44891a1060f9c76b488f9dae0f948444881882a41f2160d3570581218e3cc8e2090a3050c420c13b018d20b67ba86b51eed20663cc80c68f3b03dc016473780d250ca372c5c509623ffa30dc7df0c350b7658d8b1f05570c6c51640c5940227fc18d8a0c801b1e744068cb1001a0e343ac8ba70df20812006d36909e620342dd83ab05561b9439f821d0e6e485c0068a4d018a287416cc2d905ba2e92406c4f526d11e7639b83ab0b761e74a2e862f0c2a1fee15b8b408f3b16eca6c8d150bf11e2e3ef850a8eff08cc40f41298252041239dc03924761e049cf46e5825a1b9239bc27b001a1cfc10e824d0e6e031620f8423082a4da425e84a70efe031439d816f235221a48d0477f9ede3f0c4348fbc818b00e420a9369091e1dfc9cf80ad0f16022c3d281e901891dfe3bf87810f161e9c08881e901d642823b6d38503d11cde3e393688dcb009c18a85d50bf118de399851085570aac156c21d0e7d0aae2058e61083e0aac0068637055a105483942ad807e1c843d38781055a1054211911b1f2a022c0b7828b015918de20f82ab075600349b4848f27aa1b9431b9071222a1c843d3923b0f02108c7c980dd0a6918de21186368e4316cc9c3463788560e9c083863720b63d9439b81d900ca174401c808b01ba029c3bc87650fde1d8c1e383f101d603a426584fb20ea4e6483346378b6600fc0f7879f1bf6204c2478f99094e3e5c32786368dcb44248378dfb08463e42155ce6108160aaa1d5c5d904965302155c04b0556326c20a911e8557012c1558c9b222d0aae9ea804b0846326c888907b07563e72006d3690096003415584bf1936404a1d5c42b01dd0aae00693690556105425f900a855b105488942ab801a4da415584bf08164022155c00d0e7e09349b482ab097e) (ReplayFast.packedGroup 6 0xbb63168d3f05d90d86316837c86b70d841ad8ba882d31a140b442cb91de41ca164c2c915de279c1688ad885930b2c16482e316d50b2e51582cb141d241e38288b491ff010c47f490595a23c6c24f91b291431d543c9439187222282481d1411f7e05b482441e99a9e23fc0f449018946354a44bc03d112d23fe01d803f1ea523f62c7862e909335fc2134459955e277c22c8ac6822f4ff457f93fd1092045a47dd0f721f60f5c87a48c3a2e212848b643118abe0c423ddc1db0f764e2a2b2c5651185198e16686628cdf16ac337407b8c4e01ea162c49b058901861d3806080330b3400c47d783421f5a1cdc1cb0735044e11a8112805f00e40174811a6b22042407c58d101d1d0e16687428e1f0b3438742e780d20b9a175c06905d5016e029805a8673199c19c4289852a0a22344c0c90d1117ee3ac85fa91f3116c94c46b980d21ae2356c12b0d590cee14c833a835708040d5447f893611fa089c03502250fa622e83e891ef489c9cc48f5a28a44ac251901a91cb197c47243c195ee0f04579405b80b6365a479c495112a45aa478cf07046a41ca477c23722391d46334941711090c46188875081ff03fc0634385870a2e42476c36d0f15027604e827891d742fc449927f0bf923a611a90aa8e7b094497482568d531aa4073435f965e0d7c58f41c586b2071217dc73d05f5239e3d68ed50452416a472c65d02091eb610f823504663ba219cc33905f91e5e3cb87ac842f01d410b435f86be29da11ec23d11ca422411c8f1891cb08ec1228ed6847b43ec836823d1e01238e1ee908c91c34c4c24486e0835706dc0d548df87be3b7a31bc75b0a1906c60d88636826312543b540a1835a0284098435d95120d7454c47478e8e482246dc2ff2691225e0208f4a86af145c5624355897a1a321a7c3e71db50c7e1ed83dd1dc90b16019847e83fb07f41628a9b06ae2a9a18ec00f112e031a03bc077145a0c7c18e42c5869e0d7454f41fd86b60d841aa8bda80d307f4034827b058a236c68a947091bb1bc415a48db8726231a1b4c431258e0da45a048d98abe4ae246bc09d27d123562538d7a91a71bc415d48d182ae0dea465c8cb049d233e2db88b68deb16e437a83a0869718441a548cd8b7a4b5a465c5d904d9232624e9004918f16dc65894d90e061be41d048c58562093a461cacd0a4e146456046df8db61b7c3f048c18db60d2a45fd0ff0d6a459245dd1bb04a122e620a86ce916f0f4c31746e18dc24fe20fec1fd05890e261c4942f2862426a45ac5bf1ce218ba457c2ef265122b6939834a915747f497d48a986da496a162c2c527dd164e3ae8592914f003c1e840d38046034a451cd75079d22862af80e686271cb419c831282cb006c0b2489f913e50fc1f28fb28903165c92d42318eaa08c20fec1fd0901227e7d58faf07be3a9a44ac49f0bf9224e2fe84a3217d184630886db0b4d059600881648d531a9435485a69123209441e488f948a115c52a48418372496a146c28d093e1284883428da206128c8934253893a403a0fec25300d209ec97481fd051a34fc15c81a7241e1c0c420428d8b86236c146484184f601a42e191d500260a349bd945d0de20ae2146c28906d2316a0fec27b04a64ba4034937b0b860e4c92291dd23aa005414692491a7e095c97e82b9237606bc0d38e7703fa10640c5428d84a609ec2e191dd00d24ba49bd828911521c2c69f825704160a3414584c910822d0a42bcf07223a0f7c88548419af62cec5f08c230bfa3c7c42086b507ca12548b541fd86f20e0c38181fd29a521065f08c230d6a42fa2afc6ab0d4e169a169c1a72641094e1c9806904f60964a3882511a7e0e8c12982d306760abc0e8884084a709ec211841304a6107442b855e8843072c2104253855e0a9c00f926b04a62e222afd24904f6300c20e8153149a50b2269c41d1ced09ce13982b685af18542d342d3a492293423386ce851b0a9c00f83930c2a0ac40fd428b854e007c1c987030c42189c1b685a685031be438180e684ff228c13f8f1107aa3c3a13fc3dd07c644a2034c27b00d207e4145889f04f601a48ee81a10b864754008801300925414169827f112a224c16b83d90502134c447427f913e0a2c034827b0b864754009950505a6012400891dd034209fc1468cbd1d3e3dfc1f183d91f063e04269c5d7276a0b66658810f0c2207ea169c28b00d209ec2e191d500265414024889f23ba0b4c44982d707ca2242169c28b00d209ec2e191d500265414024889f23ba09fc1468e9f1efe0f947c3428b89a601a413d85c323aa012412b820b00224d7416c839323ba068469f828b02f210b41e792fb1e2a492406884db0c2a0a2417682d30abd0b6616c84d380d209ec2e191d5049201249ae86f111410b66034827b0b864754024828d113e477469f828b05b2134c452c39714410a2e5d3828a913f35dc034428185ae224ca4d83e305023e8a44acccb0502367a449cf9f05024312448cfa90502432a447cfa10502431a431cbd5297a450c1eb913482232ac408847d1a1a643620a3cef10fa2051c77947d187ae0f6477e47938f261b223abc139027e031a145c39f051236ba0bcc179051644a234fd4371f29157e2648b3b112617f2269d4af1f35133e1cf9287034e4b52160c2c11f450b5e77782811d490b0606e80d71e250a262e1843083f7)) (q (ReplayFast.packedGroup 6 0x8bc44a452994fe14a2395c0eb0e5504160da810510d50d764788a0c86b70d6c1ae49038c421aa2478c06916322d82475c3d31295125624a91008ce7284c4cb8673143123a62aa85590ab6304a44ec92f11e10b2e48482ca912b23a47a2489393962e8a446d381041e4c22394c3431bea1ca2091c9d70245199678b80d71f4d14664ac889c88af115c28c45178cca145c4468bca90f345ec79d83df234d06ee0dd93ea908b21e428a884487fb02c41fe480f898a4c1a3cec2cd101d1bfe0f2879c85af078c16b427d83c209f237ac6ff0de9223e3ae879286d30a641b444ff8b7213fa43cc3b5112521161da889486af313c1ab89548ccb19945dc452996be2d542908a7c899b133410788228a33211443c888e88c74b1c2fd843088b74a7436a83ff18b50c564818ac9159e146456140a181420c5222cc14d28b9115e22b852911d5115e22c845b08c6115a4efc9d902e605c47a7445788b2115c22d4933857609cc0d7925c90f3118c43c476d80761db2090d4d911fa006208cc121023200b2481c9330a4e146c62843818702240a4edc06916262caa4ecd00321f205bc7c649d781c203747584889a386441a3fdcd3f0ff5138e4448a088507275c14184e2851f081ca0a4283851e0a0c7c149d79ede41941439082939f14e44e6c713057119ee24b867a8e731c9439c49cb838e28824e4c611069122fe45f9162938f1fbc1f848eda72a09520d8c597036223b24e2d1df088e19041e846778cee22124d7c9af0942124c82349bf85ca2a0a4dec06d073108568e785ef042926ee4e98a9505ca2a224bcc44927ee25e24dcc86b0e96477a4dbc0d709a126d62d7816f1a8d262e4c58039007e3dba4c5cfdf00763d621c0c98b0701126e7ef90a10936429a4d8c9af2342126c82445e9a31e428c86b91a90bd241224d7d04d234a12548d449ad89fa298a3a2c2090e8926ae38782b5035e23024d4c5770ec125c62508970934f44dc8a583d7225d26968fd949d11df0f84477496b856e0aec14d896a934721ac225445d88ba15924d0c9a11456117c5e349a188c21174514499f81de41124cec2671301254e392895325e5266e5f8931714851a0e37d8682933300d403f496192e64e521c2c961070a0f841f18f48932f2de450d4753899213943a94973a49225ca108c211019a03441e649958e1e0be44c04993a04e412c1f28ec693235254264497392e646ec2c59404931f28a451789d3038a287a4c6c5b7074a17e24c5c17102e63d624c4c6f30df60e824c3c01123d10bee9d3846b05660bea4c2ca7115da2bc452b8ae2930705bc0b990208a47149429149818a720ad2499c93318ad08be12182371dc5048e7df80d71e75034e441822f01a6048a2a3c547032102760c7924f013925fe0f1820b056222624becba305ca2f1a4bdc0cf04352446488868e92f3111c22280cf295925ce92491bb0e1e536c15a4971893a40524b7d02312db127c899496b835e25a60d3818892cf0adc38782b50e6a1cbc29c80f7292d249e1008213036e249c44149658a720ae21c2cf2507ce45c210ad3f704260854038844c861b0c341c28a8692c7117c4fa46478c8e039a435c0cb10d525868d5916507ca3cfa0a6c7270299115e22b89d68c8f06ac323495f8b9e20821a0d31d0d26199c99e40fb818e0d0407d495d956e2a8417289d892b705b47e54959a9f645a42499170913b46cc8b684972359199644e8bbc8a472ee454685270c5a2ef228bc5170a462f121a2d227196e0d12292c6650a4a148c3168a988ccb2a4c294862d17950d161a283430cca505a4abcd2f203d2556565851d157d0666203819892a71cb439a86a892a3119c5c2494f996e4a1444246838d061bcc2578628929b00f47b7445b88b2277422d8aac8e731cb439a87390d51252e25785a692931d04930435195c629c41a88ae4928f4fc48c5915707be45c23a6cbd714591ade3a68bfd0e9a1ada4a2ca2d173a0c6c5c5494381321d5a4a0cb3f16ba0c6c59a42c1858203740708ea4927f157c43f48e3871e22a452d471b8e361bc22e6c0990b9906ee0dd88e31db106ee1ea83e31db502d605a80b10db9065635a85ab058900ae0158195037524f649e84971e720f54794493d92723cfa49dc3d51d8506760ce818c92730f54797493793e6273c4fc81c513d1094e146900504a6404a015d10500563c0a050c1b5014124d62c791d492671484625493195da2bc453887d915c524be119823f1dbd016605b8058925b53443f34151864e05440f745dfa376177a494c8fd1ac1239e2eb844c914f175c45347ada9f2239c3d68fd2862b157c18a45dfa82a0f2c91185df062919f632280d1057919de94e8cb68b5319f42c086768a6f14dc2d4492782fa01d2492c52114c1248e2dd94c281f703ec18049218e9611121abc38b0a460d5a19ec33d1739247e87290e107ae43aa47ec59d11f924760b7873a91e7125489648eb984a23ac535845b184123ae22b8463149d0e962c5928c81ff0c04a3083a481f703ec07f45fd91d617f425088f292371b5c10247c38f860b9a487cae3121e2bb248cc3710321245e03494d6922b16fc1e986f30c5d1d463a88e048d931d5436449058e0e2e9a461cad1120a230a489c65f0d212446a3082ee921f2bc40e28a70921b41cc87f911f0f6e402a484c24104664292477c3d52071) (ReplayFast.packedGroup 6 0x67408d8157071e1d5c08a8539059a21ac04d81cb267a0234391834112ea10bc10b86df0a5e0eaa0afc13903961734999409f89de13d40ce811b02ae0e3c3ab81150a720b34435809b0272072c927932308a20ecc038897506821a4c2ce815e81370dac0c1818712ee026c04f88e108022e142c69364833b055c1c782cd191e0b740e58157033a0d9c204836b1681102664784f7081213bc280442f982e1782204c157071e072c1668409080a062c08a811b0eae0e1e435846685bb045408d89f085871d6c2454297a5c221ca033c64f00cd088e14c896a843f171425e950c81c3092445840bf8b6600d411c81ee814f1c1c45a4095820619a426a84a724b5000605f90ed014e43cc00083e71dfd00060008095014e43cc05f90ed07c20f6c87190e704a22132053c0e11dfe02fc876894b26fe029a070c141014f02fc87680e1091e029c77f936921c615f468783d521cd029e05f90ed1296029c20f90f0814f400420590e9012a42b402e800120d6088c070848f007e02fc876927d1f160364045816f014e1dec3b9899881c30254856800120d601a410f80e10666438a070c297200202fc87680e1087a13b44d040e1812a42b4000906b043e01a405f90ed1dfe038402e840b21d227e401f89c10fe50a5e05f90ed21ce0f54871829707ba3bfa14bc095215a0004835821f017e43b40068423081610a47c580ef21d109d62eb80f925de1354243858f0db21f9c21c810e817f0254856800120d6087c034841521c61ae419987a70f02107420384191f160a5c87880d7093e3bfc0a09000812b0254879800120d608dc05f90e300d21a6c1eb90e70bc61e9c3f5882b012a43cc05f90e307ca3bfa116c29b12e502fe20a80bf21da03744fc40bf800241ac04a90f3046e16bc05f90e3082a108c8768f8b081603b487440bf817e3bfc04a90f3000241ac11b80690d361e9c1eb87eb21ce178c41540bf812a43cc034800120d632343d3878107ca08b487190e908461fcc7c54095812a3e2c05f82751dfd0a5e7c58001070e41aa05fc5d9049610bc93d40958efa1efc87380790bb20f448dd860d00d2374486e91fd272a258406886450586025414b82dd017e400216ed1fd00fa041c939812f0772031c0e882dc8c1b1764034800120d6437c30690010eea3bfc11a881f0f4a1f4c86e8397064e1abc65847bf87b20f74871841721d91df677f87758496187e036804501091836026860d1dfe092c03680848c1b108c87183e3143110be940842e845b0f941f3822c88071a8c3644275800241ac034823501ae09d4871869b07c61e9c8768781080e0e1e3f990e884eb035c000906b046a01a413a937f200109d6000906b083e43c40b780ab0f021e9c40f422da1c6100c876400180020a7c1c391dd21c6437401e860d242e16f48f388cd04923bfc8ea9001215a004c0348d3f01ae08b43ba877d01524e9404590c121d2187c46982748c1b43cc30692e91dfd18368ee8a1080034d5c00090df21ba01a49ed400180020e1e6bb8f8a85cf259c46e400180020b9c77f90df01ba43b486e83971cc243cc02480a3082a438c1eb90e700de0504800935702861832000c2e71dfe398487990dd04820b9c77f8e6121e6437c86e8001070e091c85683970b9e1f0c3df438785ce3bfc92190e31cc243cc024808500de0f5c873400185ce3bfc73090f304f6437c003800101521dec3c187c10fda0e1c921929b21c6162c415c141141d0e1e86e8247215a0e1c3dfc295218118363eb860c85d70e5c11f805d070e0aa43e1882b0f7d0b9e14a803104f6437c86080d7274a1dec3e082e721c6490c10e90dd072e0e1c17590ad049243cc32489f685cf09ec860803101ae4e943bd87c121be43741f290f3047e0e5c1c382e7215a0a9c1248987255d286620e90ec94230f948714a0fa0020b6c2be83d7271e439a506d1ef021927e62118f8a93ef105487649f58d5225620c9c0e707624bb40c948c98cfe1f82449cba31722224c5d08ccf173d0af615e85ee851b0a34a2d88c9202527c6435875693df00ec9c887988ceb16cc33a81ee93db0afc09a85ee93d34c5c233420180920934a6741b7a4164c4c9924169840206dc0f081688ca3092c98b41118ca203a4088489791fe225a191c7d30645278614c843083f734fc0fd4953a0ee0ccc88149438ba201943e142038ba2080a44dc5b71135240e248886e8f3300ec0f64337823604540f1802d0f32250a0afc139023604540e581e3066e006c04c839b02bd0cde13b82750a720cda263c2991a7e0a64263843103c6240c14085010c2a078c99994430036254c2264501842217ba1fbc6090a02210c8ed83f69237169c48d8dc293af153c0c849b1802a00740424105835e04123e1d3bd05521f0c3d749038e061be448149af935e26c24e5c3df1f611a1e34394d90f0d21062b885fc89b3136442042038552019410149c98d8a36524acc4af07a1255620c85fc92970f8c87148cb9196096249ac015126924be70591f291e7127c479491583c201e4016490983422722138d103075a403a0afc13903c603cc3ab815f04e11d4618d8b388a3317ac28c4147828e05e2143c75123f9051e0a38287113d0a0e14188f1870229da33ec25725f605e21afc3d920650aae1558b8c86b70d6c1af42bda5f60af433e9484912b1cb43918914845f))) (q (q (ReplayFast.packedGroup 6 0x8744268fd68347407c03481a320362934288841307f23d440c880dd0f7a18b422e863d085e29aa3ded411141514460d1901b149a10a480a80692032109c22493351ff24e8440487bd0f52076c1548feb12f2087434d8fd7049217920d1d015203e01a420e840708ce3d440c890190852022c0d18a770a220fc428d851f14122d6c06b8ebf05c601a419992e91fad144680c808b00d220243f787830f521f9438486711d7e05944f685bf043a1a6c6998fd6834740640459015007a10a480f80690c5a400c46e8fd705123fe446993a1250e0e7c404872303461ef43c1851103b602a4168845091bb022c03485b5046627bc34d83330f3e147c4e348d3811610a40348ff924924e8450a89971012149c3c192d08fcf0f941ec9021202e175c3f384eb19610b661c682d8919f40547eb816512e21e22453c0810289225e132899488ab13cc45382a7119e13b42308455112d233e2798a24914f13cc1d18a12912f2df4606821127cd0d0e3a4883c852f09941a181af052d1a2604080830e610d260d082650d120d24152815b03e600b4104898091131ad40b243938f4a214c033410d82de04321c6c393071a24aa439c65d25dd21b626a8ca6909b405480f901d09220cca422c4cb0cb120ae415817102de3ea2415c95b2295207e075892e8f833eb40b6912a8c1b264ca51899307ce18321afc7c107c60d7a3e0c93b1d8d1cce27b89a08c07093439f4483a796162c9c744118e5e1044241861688b7127c16d42bd81a20af21c7c62d08b503ee39980fa84330ed444b42138432165c0f0858b139a084a0c0c04d017606041c786028ccf0ed44d2453b872625fa22dc53b08b5141616689ce85f74ea417d40fb8cce03ea1a7c5d712590c7e28287c1063e0d3a3e0c8df21291efe3df910f07ba3c323dfc3db07ce3c123becb89249a316c00989768eeb186412b475b852a4ba2374c4db04211b6e26a821085ff539412c420fa382169c10782fe8db3277c4ec8f9902da403a012c75900491ae625b81d48d4b072c436460d9d9a0f8476045e5a02a0f8481045e38bc642942d6908e8bc716bc2da91628bc3071c1f442ed89e60ef215fc641088a175c2f1844905da0afc128858b1a66095c15f42ed88920bb41644369853e0e7a176c641088a11242f185d712560944175c29f26ad03862de80e082cb1794817806902ca3f9c176836920b20bac82683e507ae3b3c81d813504a210b44aa833286d3179481786b906d23b3c2f282ed02ca3f9c034902f07b240ec237824f085a10644228332821f1ba408742ed82ca3f9c11a82370c190bae2f286a5205d05960b28ecf0b8601a480986db1aee3d8406b82ed0bc20a5414f8ffb2046022417586d885db07e469f8d771ec21b6c0b281df00d234d4124875b1ff61854144889b0baa0a04176902313ae415c0b98a768eb73fd469f8ecf1ec2035c034825b05520adc4fd46db8bca40bc0b28ecf07ca41622f2c4150bca0da48268ecf1a6a1bc493986db03a613b445383dd20751b6e82685e50db600442dd8a4d2a4613bc20589c48db716ec8eb933b09ea548c52646d991623fd22f2c5e50db23b3c20a904d0816411482c81651fce16bc07686d91d9e05947f39059043a08944de8ff48db3416420a83e720991ae682686a587c60f84306cecf06d241622f2c4231ec10596974804906d24164700816503ea404c14f82a120464d5c7b083970c1a41342f2892a8c1b192406e8a3e8bcb4c5c23384ed042240ec1eb933b205d05961b49059026a40ec1eb85e5205d02160b280848bcb172494d43698bca1a94306902f06d2413409a86b88d4b18348178369209a1a949ea86b987aa40ea352c60d205e092c7fa86b90f3e1ed403493170d4a3d8499a8ffb0552076c20990448d4b092c214860d205e3fd435c87a70fd608741b4904d01de41141ea886f2076343c20788448c1b0da4826800d0e7e10a410e824d1fce108c205899f1ec10da61b48415205d0da6306824d1fce092c7fa86b90f4a1f4c3cf87ab00d2404c10e81430d4a16dc65885cb0bae40ec0328e5d277a0a9c7fd8369073e24aa352c6af09ea13bc6d080010666122420c88448c1b180408589b10f4604d468a84ef09ea13dc92d830308ce211420285ee8bcb39847f345e184f60a8414a8249053e3d847fd8ff52046035c04482ea8b1b3ab44e58fc08afb09440d5941a8acb37348554563835e069c0c543cf8b7e01e42f183d109b60f3c9cb81e10d860f4c2d3865b0cbe1a9432285e48a030c34132892a88a315949e4442f8a4e2492204d45911ce17e2200c4011112449a200c4012242125c8814401a386124c88042dd86920b7436d869287672a944df89d4871f0e3c1c9838d05422d021c7c393071a0b3c0a08c768683268c5c24337945a2e3c18d8ba885bb0d0c97b82f50b4e083c49f4217807a34320dfc0411ab106762df8988813f16dca6c809f0bf1062659089fd16362caca6a8b2482bf055c1a08342811b084499c407180e20b340e5808d037e02d4958856328e5026e6bd8258811b072c0388157013606341b3808d28e5026e038808d01360d9ca39409f8d8e1afc467409b80e2055c0e58425031102361b5931e80e3067427a84ef02ae0e3c0e582cd0282045408d87570a7221ac04d8d0b011a0cdc0af807112ea0a5446582ce811b027c2a784ef09ea) (ReplayFast.packedGroup 6 0x10642038ced19be1b9c61a882f10ad078e0f181e1003e32fc1548cb880b7159c056805b0c6210642b380ad00b6334c70f84a10d0234421b1c27b0f521f6c4468d4b053e37ac1cb8362911b16cc11987988d0318c413d84071c1a022c69b88090f061c24044c14118fd016e13d849d00b621342f68ced080e39640448d371b62202414a82990f52358c3408dfc8113156c04493a110121e0c38488518282327202dc05b100f10642b7405b80b6214440384190b320a542c886810f3e1fbc69b840f0ad9214614c84190b31016e25181a900b6201c14f84190b2218d40a0889d136e1872403c4190295016e12d849709460d3415285c3069a096c247827b0ab6155c20c86350ad60d14312840f0ada201c3dd832b055216842d1888d00b509164288c6f048a35a2428c23b0472328a2b3c0ad0ace214242bc5570aaa14aa428c5570aaa10742098425084616642b686310bda30d424e88050fde20cc3f2852b23f621bc37386350b224dec0a5484d893a128c696456780d2107499a829b0ab6155c2098449168a2e24212929c815b159c20a8e2b015a159c4268ca9082a38ac2038e63083a33dc69b87ef0fca0f9474b83d91c9610647498c3f1206123c13c82751d0d21362b384151c5621344288d6d10ae398c20c841d1d2633dc69b87ef0fca30fc48182792a423a1a42bc4070acd02b60568d6c90a3159c20a8e2b015b01a42b38419083a101c7498cf71cc6022c01e8d3710121e0c0568cef02de380c9bd8164909b392c2b384151c56156c2ac841d080e33dc7318d3710020f5c3f88e970b6e07245c18d9a904b2e745c9835317792046166853904ce204240cc2cd010602042e348118dba031a3f3c00f0799191e44884208c3334fc15c8b408723105495441118b6604421a5c28503b50bd61c886470bba186438982f50695070e53b81c3038228021c6c43f095d07761c681dc813f0e3404f410f871a043a0cec38d033909d61c682748b9b0e342e64193871a064a3dfc38d13e907ee1c681fa8eaf0e3444d4745871a246a398c38d12b11bd61c6891089b30e3426c46c9871a232a35dc38d11d51a0e1c686828c8f0e3432340d3871a034a354c38d11511a8e1c688b68d0b0e3444a4281871a0a0231ec38d0d510c761c6831c8b270e3437a4527871a22ba27fc38d0ead12be1c6885088d70e344634421871a226203ac38d00e9003e1c6800e88070e3425743b1871a0ec21e9c38d08d50f161c6842087730e341e943a1871a0f121bdc38d07710de61c683a086eb0e341ba436d871a0db2177c38d05dd0b1e1c682c684db0e341364261871a098209bc38d026d08161c6820483730e340dc406b871a01aa093c38d024d03ce1c680f281cf0e3407340c7871a031a1abc7bf10ad0d0e2db85d7071a17e43ef83b8862b1b1425484fe85ef0d5c971838b1862149c6164279893e0c52118c4bd258904ce1c685cd04f101ee03d86c881ff258c4f98461161901ee342807b0456518c56b407b8cfe0e3403d40fb81f6342c31e40fb9a2a1aec1c68d1501f604b44ba92810d460b343aa87070502100c1a194ab05ee0bd499b813304960de407f83fd129103ee096897525020cd48e58e6d0b2633441bd81cb01f608c22c9d2810eba074472786ec8807100c2c986bb870601c41bd463d95aa4cdc5a0462388ce0b2a308c23f044e3ae2011c013004517d62d7895e84ff25cc13f45e58ae2269a2e3c38d03962062011c023133914468dd80e11ced13963a2881088bb0e3410281ab04ad0d6e95c8944862f0e3426a831684271bb41094297861a0a5c1ad422b8456087491f845d04824fea22ec45d1dd6089c9fd445d847e4fea16ec349112e082c308420d871a16dc36086bb0bea0f4c41288b680374a4496c80530b8e077c32f91c905ba006c099820d06221a8c311924085bb197c6cb929125b2014c2e381df0e620b721b9d35717490c5624e8164834710640d142038346080c20c901a8407080c80a831507c63afa18ac1a3084a3d441019015081e40641f0902107aa405c9ea820108ba04d2101c41f0347068c27281a308463d4418a90210a223afc06b820300d2113c52684290816406415f808b0e121de43f793a11ff21ef4a548295043a0dca288c4231ea21054205873f001a180c80d901908bb0874214837381de3f5a18ac1a308ba080c288840b00de012c2e083bd0846064480f806903424dc49e584f502ca18dc1b990030d6a0c543168b568a233afc1f384e5882a406a22ed017082a0f6c80d42038346170410182ed1d7d080e0d1840b2032105480d84231ea217041f383dd2042405c10191d71af600447eb9257046a0d3e21480ee840713c42729483069d068e80a81a3245e080c69f85110bca3f5c22e901b08ca2d043f382b71c023afa2f2c5111ff2080c0d190150bca117480d45e5a45e407c034841d080e064480c8ad5168229dc10e82a70666147c3dd4511871a080c69f81a3245e405480f80690342185456a821d08ba406c20384650fce3afc9748fd7109a0ccc247897102ca15dc2df88950c5e1aa41c794e68407068c80a901f00d218b4801845d20361074203846520321f9c75f8203052a3f5c119884d0666233c247844084073d44045900300d23fe4152860b1c023fac11382032462405a22ed01500d20f8c2f283d51d7e405c23782011a1e)) (q (ReplayFast.packedGroup 6 0x1fa46ff886f03c716646b58590836312d432e8876800f17b402084910ad6049c31a80030cba4bbc2a483d9000d049e0f185f1000616fc0d8856b024e0674254938283c706c42b580410012155c2aa85ad03ba17b424f816f0dfa4d320eec041000616fc38284ad27060f5c1f285490c3a1b0c03784d50d2a1cc20d8c00900821264a878817100620c42ab85551a6e15b420795110bd9038e2ab85551cb2347471e8e548083010420580e2824f1b1400140e38082002407184150ad9038e00191b901c6105431a40e3882a000c03480e3242a089a071c003091e130c02d85ec815b1d24093408981ae01fa020c6310012010463f84071c1a01a40f140418112387c00481411a2200e40b78631080e383403480408113106431840878e0a12e41d8839c808334dc8f693888013000c0208cad001246e46694009808232b400185bf0012022438286f30e0e1bec67681a1092233a49d6865d25de135c66c81dd040a021a044c0090006010465684c10ade222c679841919da1244674865d25de0f5c66c408787ae33ca004c009008232b400193ad09aa33640a083d918c9002600185bf008232b4260855b0aae156467480870fca1d943f7881308e2369423985870b0a1934661800907de07949978dcf078e337c6bf86910d861b5c2018cd8810f000c0208cad0ade21bc65992d926f635ac13d8ccd197e006c2038cc304c6337a020c56f0006156c2ab8089091e021c6698041080e337c2548ce92a1e205c3b488030fd20fbc2bf83b68113000c04489c919e502260448cd9010e0f5c6694089811231942b783e5082a334a044c56f100e33b400185590aaa4854669849f05b61f94409950f19d2135494984651851021e20a856e80f7156c2ac8b8280b7022c2ad85572a1605c2001c343000618c4056805b067e038c2b38cd3010e344420c8e1f1a6e201440087690fe20b3403d8e190926545203dc63100f6381c0fd863100f6381c0d8808904e907ee2db81fa84eb18c403d8e070b4e183c16c81fb828238941ef8c7e8113156c2ac85cb078e017c04441b18112163c2ce859707be38940fd8d6480f703e425592ef09aa09dc2cb859d0b1e16941e58487087206c4210857709f1000e071805b015a16c4001819f091e125c24e83290bda213473f83351c7e4bbc26a82770b2e19841e5846504ea01ec27c433587b22142194c0870652106431a432981c6000c20c806903c6001e0a0861c8007038c043805b0ace02b42b78cad0006127420c8cec800715bc2aa800319da15c425d80691699000e2ad85570ab2155400187e50fd21d943f7881310660fc41f795150a56001c2c18ce90dc60f1c13b8cd8800716c42ad855710de0edc659800326f60fc466688050dce20cc42b40e3810e0d0c19f805b0ace02b466f856d1c1a347407184191cb1038e0718e2f07b2050464540e381c6127433887e51026545472a86e304ef23f4977408786860cfc02d8567015a155c2aa8443010e09dc70684a3096509de056856700b60cfc1a180870d0216ac22183630f0a1a042d5808706c6139c22141718aae1554a8840878886156c2ab855519a6337c251841923f633b43f287e90f8a1fbc4198c3507e20fbc2968cbf010e18140b88277199a0ca419a93c319851a0622187db0d02334c66f8cf30b6e10648fd8ced0fca1fa43f78833186a215c65f86e308611a063ed85570aaa1a0470684b3883247ec72c84b30fd11f6e25187858942106470f468189ce16c40cf44e78aae155420c8d372a3e387a259c16f2a39110e2b7856d0c6216c41b1c4a3033d0d0e19f8567015a10542e0856f0ada0d0c20f85ec8687155c2aa8d37100a1da441983430c6a1284a884343a6ca12cc24795150ad50cfe02d8567015a101c2b7833f081618c219fc3430be20cfc2ab85550ce2127407187ed0fd21b9c3d48833029614b40b7863526f635cc2c843438c2621c437180e3067f103c2f640e38aae1554338849d2975016e2b380ad00b6105413d856f081615b407182278c3a078e0458d3723da1c22071c5c10aae15541de841f091e34dc2f688050ed220cca8a852d0ad605bc259863480b7159c056805b01c615bc318859f0b6200f40cf856d067e17c42db81e3043a089c45885a2867f038c02d85670ade18c405685b1033e15b401e859f0482078e2d8827b0aae15541db8333081e1fa42c885ed10660a7c29586e70295067e69b87ff2699038e07180ad033e375c13d8419080e387c7068d3710121ea40f1888d088637aa0cfc0e300b609ec05685570aaa067a0f1c6e702e60d8a0cfc5b1007a106420383b70fca1fa43f788331a6e377472c819f0a5a0a7c0b98df0833f00f42d88407076e1f943f687ef0f5234dc4468d5481c7159c02d868103c6038c2eb8cb1033e175c65885570ab215541a184e718760cfc47443438ab6155c2aa8c2d18160cfe21c8342833f0e8c19f40e38ace016c3408cd319b2038c1d1819f067f156427884eb17da30ac1728a50833f16dc13d855b0ab218042fc821d0b96176465c8065067e0f1c65f87f5052a1ea434d8cb281c733642f381a90e3e065c0cf87150ab215543ed84e91886192c1ec885f0f0a038c52e47db8bce06a438f8197033e1c542aa8c3307b2192c42f878501c62952340c0ad0ace09ec02d8cd3198e33cc120833319660a5414f8cbf199a) (ReplayFast.packedGroup 6 0xb3430a8b8900b64d0446b818b026e1be4381935d04b211744628756815f072c2a7807b059a04b497e80af25fe1a9c35585cd024e18a462d41278dae3302078c5c30031038e3de845f08c22d6a052c487126a1212049c11b0b8d01ee916862d15a9016e04c8c5a80a325c44b7404180d229da004c0690e11001e2dc82ef0b4d000e0038009000616e438e4009808200242a4400780b600242f8800707ca18c2003c051000d016e003805b083a167a02dc07b0126010400180a5190a1874637824500b632743e487a70fd621bc481848f093e3254634865d26ed0296071807b0126010400180090a9216440a086350ca61e7c40980a50ad612a49c784d510da4a4c080838d057d038e03d80930082001c72285f1194635a402d806f008a16d4a678e8d02820b34048821d1a6200b424f951680f7000c071937100f5038e0038003043e31fa056c8ab12c1024e6bb80068083002402040918122024c2574041815a000c31880410b720f5c2f84041800601042b584a9015a18c41eb8da70be102b602080030b8a001ca868417096215aa020c00700820146028823100050106020807b801218c202dc41b000d0106020849109320f6403d80070282016a03dc0070c3a106c64e405b8c6a106c696404180821f943b288132a1e016a020c5570ab201042398471000a16041db405b87ae01ec001805b2a3247dc0a08d0080b70f6402d404187b2010402dc0090c3901061eb88150fe201ec00180090b4647dc2f84009883a001e0788177015a002402080030aae15540038e591a3a05bc24f80e30a5a20cc3f482db1cbe1b140ce8314800f05dc00480031a6e2014419800700b6043e362819d1319016e0208009033e16b40568e8d02e234c2003c00700b615e40bb80ad0082000c24781271a5a124469481471a620f9463483d7021e345a0a3c9c90005049e24781770082000c24f84991cfe049c4e48e8c824f001c02d857902ee010400183e5193a0f5c71f810f89aa4a4c21d8316814b1264a87405b800e10640b685550aae049c0878abf0012010402d8a61014a2d5462480ad076a051c197862d05320e2c6d88e5905a21eea0b6c1270aae1554020805b091e043c55f855b1836001c0048003086e10d4202816d02de065c71f865d09160f6408084af193905b602d81270aae15540208007080a02b41da810f157e051c197855b18360fec21a8a6118920b8c584848f1366000c68b8d2d07ae0bdc69888c90b25016e00384070082049c2ab8555021e2afc004800714c2029462482e306662d54056816d19f6106414f814700b505b62ab8555021e049c55f800902da05bc616800700061c6438a819b083206a46fe88590e0e21543778c4c8353155c2aa812703521c7c38a864b1891066e0208009000616b40cf84b91cb1049e0038419024d065e020800902de126473f4127821e000c093827b032e4a7c1fc82cd0b7e1a1434383ff0a1606bc62d865d0e9611340cd81b108f6137c69186a30eba07f41bf805a836315642aa8a5d18860af41688b7e833716fc37d86210806169a0cbc127021e00242ad8555155a02945254127821e001c00185590aaa049c23383f90b7e065c53b8b530d0a051c285805b0cba11ec383839d0c5e1a843ae83b8832f001c233812707f218b4001819708fa345499441979ac2110432d850a80b702b40038041076a00246f881a3065e016c6fe4147815a00240b681731a59049e2aa84e3000e049c1fc8466824f043c00380030cda1c6438a8555253a16fc3168467153a049c0cb8c55028e2f8a0cbd29d059a000c2ac8555032e0b941708a1514ba27cc2f780d107921d0c32e878a832f000c33687190e2a15545ec8c01028f1bac43a87d50662096c0a341278aaa277456382e51545043e05680070006155408785bf080e10640c884c7024e05640c581cd028f492450a4127815a001c20c85570aaa312453082e517f624640348b54821f043c2ab85550ab6306c0568007080a0b52087c5570aaa156c60d815911d2000c29f853d0a1a11ec22040ad815a000c2ae8196815b000c0cb865d024e497c08780ad01e201041da855b0aaa1b542df81b10df618b4310838f03421ce42d3863d0d7608143a58141028e2d1a0cbc0f1021e049c00181771c52142c32d8d6082ef106400341278982000a087c0ad0aae15642aa8c3b09d202b42ab85550ab6306c2ac8c3b000626cc00484ef14c2312c0a08c4905c617ac58482d101ae2e046518645262e082c2dc810f111502b62ad85570ab2049c05684ed1821052e279868c815b000c27980ad0cba13b492f40ad81e213cc09381070a62296c0a98e2909da02b2093c465000d02b6001866d0e32156c0cd81970e2a15646038aa9183202b45ee40f1880e001a056c35902ed001e00380f10ad5001e093800703ca068400187050b7e18d4262865d26be07749c18507015a17c2078c127000e07940a580030c6a14bc2d084c50082155c2ac80f10cae11e440e87cf0f52363400186c50be2167c17992f90656078a0f2c0030e0a18d4262866d0e32066c0cb87150ab215541a6880f030e13bc27b8c45157a05dc6144007824e18d402080030aae156400381e502961c1c9bd81b10b2215ac43787e5102611c432684c11ac1079600385ed0082049c31a8009007a000c2ab855502e614b441b88330f06)))) (q (q (q (ReplayFast.packedGroup 6 0x44023831515f6014c16094cb074639049ab8365121d0b063d68f22856713b42334163862a014c0238299284e09640b18b72836f0b3c12c824f0bb2086a0b8c31500a601341528171062a013402982a504b6047c08d80471342148c194850129ea06dc5148a1f0fb2274a0dbc2c1083219920b1c4f70022011c0298259049e176410d9249062a013415285f70652015400b801308ce058c0db84270c360dea0dbc015081e061c2a884ef06fa1b1c4714163856606dc0c3855106fa058c27f41b780aa01340098b85036e1b8408d837c865318b418a431784d214ea18ad473122e014c0238d1513c90c46034835c85e70bcc021803b1f590bce4a6908e81cf1d5443d80e685df033c21f82ed857e0f4201cc8ff1ed200e47ec42e180d20b844ff41cd80d2138a0b4c75525f607340b490d085c32cc41728b36811f1054205808f0892290c170408f93d60bb424784150846102c20f827b097e129c3e3820322823e8c89d8381227e00e404742ed883e108c20a85c113d612fc177804105da2932177d371083e170422c82e193d6102c20a844509d20afc9c6404183220e0402041059242111c32e865f02090b6e1c9872085b3197ca334073894a13549d1850926ea01cc27f42d784b21b142dc8b7285ab175c9f642bd8b7a2d3a145c199089504960218124840b1c2c310862d03421c0437b828b040a0ab669f8756851718b438581a10e02188431386f70a8a152c38288a109f234fc31e422380d2038a0d1c5432641021648b89b1051604d498b82ad010a0adc025804704ca0a6411184cf034613d427b830308ce29343cb835110c61b1447a41a3922e0adc14c84cf0446099498b860104560af427684f306060d4443181a30aee179435488f2857b1804233835110c50ab63938ff315f50a2e024829513622602137c26f196109c613883ad092909de9089472803f007c15c415b82b60c320cdc19b180907165e781c5172909d62449415270109ce60f926084df2d9430042639f323e5c7ce81811ec9094e391857a846b3cdc2158f2e803b007492d422987be0f74825421fa72a093a0fbc5bb290e4a9c2fc4161a5f6093a06cc4f509de496a047c0eb011d01ee01c816f011d00c60b0807b200a07dc75e83e52022038406c8f4f00d207dc75e90050062402c203900901161c243bd877301ae00f4114407b80f640440b0900507ca094a0b0c031082a402a03dc031201610540fb807b1d790366018841d201500c610f900502c2094c10f900508164024034808b0e121dec3b982351faa0f9c80880d9006201f407082299fd208a4644423587ce404403e821f200a079c11a840b201203bc214842b200e46ec127892280f701ec7ea425383ee3af210fc1f707c63af20fbc253043e01a4137821d04c607da137c21f200a16dc09a900707aa402c30081c90f4613dc4f4421f855a087a129d01104a6401c1ed83d728a6402a129c135043a087c802901107c207de8058419083a101c80481f71faa01a413741f7a00a170c024825304e6404412680e1021607dc38787a284e701a402485c3083a3d3c2039009011610642d6821726c21b62129c0690b861064807841d200a123c2488253201a4dbc80181910db229dc316829527060d14685830c84df3d3c80790050b6a1a6c19989ef0f3e094c36c851f0fde16fc383938b13c23fda131d00507c20f5480890070bae080468793d11faa2f84199421f882a108c205900b1e9e402410f8603001a0d3c7ea421f843e3af4808900b0c92107c211840b1e9e0374804900f059a012c1ed9007090601bc80686371359087e80883e72015029e14f80a680f701a4802823506660f8c1ec900b200e175c9e885d7091e2f8412984d50ae201ec10f424580d22caa118c4ef042108a63088ebd04523fa2113c6b91499066e0cd83e31271087e9ba84d5003a1aa436384f883fb541400981f683f71224a0a920a83cb189c310864683c7124c68241dd8c8a25cc5f88774839b1cb4350873083631e7418841a981ae26620cfc4e90421066e8b2915707ba3c920cbceab01ba3cc20c0c03f0301064e40d936c811f023c3bc9388831b0ddc2178a650a3629aa0c0c7210f4e48ec3cf88130f9a217429091f882ef26fc4e8417192560994a39416d87120424a4e407b88720f2a00fc2a7003e1c4a02dc07b0c5a016c382870702da4b646bb819082db05b4166805b0e0a1bec37987070b7e06440b88735023a064a0b8c05b0de61bec3168d3f01cd05b60b6805b0b7e1c1c37986fb0e0a18b416681710cfe03ec10681970afa045408d850482e3016c3838705039605b42df86fb0c5a0b340b8812d25fa065c1ba811d022a046c0c0886b0de905c602d87070e0a05b496d862d059a05dc0b88209031a065e937926d08ea20620c6c0b5073505de02d85bf0de61bec1bc857c82e350e431f81b5073611d20b6c05b0b7e1bec31682cd266a2e2430a93310cbe0b5c3a2820b04a1000e0018886828f000c3b7413780061dc2094c0031095049e0a0825880b718b402d922d168102be0a98a4c80b718b402d81cb0a9e0b340ab92db06de09bc093818d237a1d0202dc07b00b634fc139820b015d03260e5818b183e06bc40c9272815f02bc0e5854f00f60b3413982b9041206bc0da80c9073625240c680830e0625941e9828b0251016e0e5854f00f6) (ReplayFast.packedGroup 6 0x2c740a080c9038e1b3428a8746816701a41d1821d254a046c1ca8e77028202ec516812f02660e241a187a50fa602cc190824514ee27f459486990bd607043db86b6826704e49ab411da81a091208dc3a31341024673b83150166024205dc11d2939024608d8e770122011405d806902a6038a08dc917043a39dc0a08091008a02ec0b382cd010200b4072813302350476477811c827304cc1488e771c02012405989b113020b22099d2e91ced04be8b18e77028252740978e77008a024409680ba825f3eb4097862d00d229dc0b7820522c104be7d68069025a245c69f8a770f8205bc1c19161048a276c2f5933910b628b404380b5031104b673b80b306290476a4e902507b640b205cc177150902ce05c81f5016618b473b8081010605040a182cd053e0da443187d7023a0b7418640b9816618b410e8e77254a050413d838903d202e43d387a5072a0e8c68a87eb0fa60c9c19089a1060a178c096848f0d1a3a6433388be825b39dc0a0949d0666545c2a988bf2912247a095c4f505b102e605980b9054a39dc128862d010608740a0813b059a24ac99c820b1766208c2f1812b06fa059c40c816d01ca14e2095c0830d120be429c84ae817302cc3168e770102020c0a081430532218c9ab87d70a0102ce31680b91cee020c0598e0103ea0a744319357023a225c18640b3859a39dc0418081016600b405c825102560a6c31582a310c60474186815b04162422095c2a326ad04769ab892a8237178c0b64115802603ee0078c58818f4dc416b40b58eba4342058cb691451027697e82670361024e06381b9058501d66d582f1234900761e583cd0b2e0072038c5d7196101ae2ea8cb08053170c351400f8162390403581150236003c29c82ce801f046c08e81f1013a024c05880b9001e04540a981cb00e200a44088267056205641a04029813a02c405c8029054a01ac0e5817d00ea084a038c0b1013a02e4007802900d604740e58071054a05f4376892680e30a64038409d80d6046c04e811513020b3a04ec00f0162045408e811b02a6072c04e881104ce05ec0ac931703e2254204ec09d053202c204ec1cb0162003c038c29b0c2a0272007c029001e02c403581150236072c0bf826100e218544088133025604b40db4071816204740c38115030a0a94014c06b2775003e0388157016201ac08e811b03960b3402d868d277607c413086011e461d34014826b0e82003c4a3402981620dac01440b1922e01ae0358115023602c472080b50a724d5c0c3818302fa0f149738258816b02c49ab80b5022a02c4720836700d6049c96b858f0fb902d605881cb1c8205f40a0806b01f64b5c2c580b481f701ac09340b584da095a058c0b509de04e449582110161024e97d812f012502d60a0811d00b61a34035811b02a6072c12c82571af604e427c8093005639dc4a380b509fe0e841438179128a0e5ca7e8ba8816b045408d8153059a0e1a049c11502360b3403c91bb10d6024a058c2cd0d5a0e6a035c0b1022a046c29c806b1c8224aa058c34709fd01ae02d806b030e21c42ca8d0b28e501ae466805b068e046c08a81cb059a063c05a80b1018e01ac29c80fb0b2a21c207dc0fb0d91063e02d8347022a072c0c785b711fa5334235843101f6345446d434780b60d1c0a9817d023a056408d817f022a4d5c4d085172282119ca39892b0c8a13921a3c15902ae05f40bd817f023a054c4e4814126ae20944d0851729ea0d1c4498a2109de53f45c3434786a62e541728a1e86830b340cc8340868b3dcc7e68f5d1f8a08ec16d4137826e211a01bc037076d08a635a90a68303124c0c042198256229a07ec0fd045100e610c80388347073c0d1434380d21dfa0d2c1b503490cfe32a83f6844b08942fa433583421ca20d2c1a509b10cc625f89ea862b0c5448b432f9fbe08ec825432988d652ac04f86bf05010c5ea589190862b050c57d862b241e1d7c9088601299639041cf929b05320d944d082c9121e49243114283810e0a0a160c6fb255906360c6846108a10a0e47e94d91091096e12d9055205a1244828425ba9da127c3fb40878e0a23f4342808682bb0fe40ae847d0e9626e429b83bb0fbe109c05b94d8845313842409294842b085498b420f83220a0a0ddc229206506b61b2935682e347f44b0411fa16a21f48a8404d89de10ca023c2ab1749005e12d89308027011c029804d1e46005c18a94cb1c82004c08f8a970591058e14c9356823f0e8c487404d802e004c9a8401795f6004e18a8625062a013402980110026005400b811f008e093c12c94270bb232c40b882a502361f840b18d1506c1058e1038017002a00441078163118105c610382990c2a4f3436f820f068e058e0d689c2823f047c27b8162823f047c0b1c2c1008e014c4f2411f8582011c02982590022093c2ec821b062a013400b81710dbe2a5c1a4811f02c505c64d082c1008e014c12c811b0022093c2ec821b054e087418a806900aa01340b8825b249225cc23381bb13c60ca406b831686533ab478e869b0f3e1ed41a58f31081e0ccc2928f3a8377119c0dd832909a23ab2194c4d1062f144c7d64171808e014c16082590022093c2ec821b00aa05c4924897308ce3bda0b8c2c1008e014c12c8011049e176410d83171a1605c218bc04700a609642fb8315049e0c5c08d890a8583)) (q (ReplayFast.packedGroup 6 0x3600780c88007107c20584150b82000c19883bd2796123c030800d00c6022c04a803b015616cc067803103de1e7c3f780e920a2412c82a84fd07e210ac017903881d316cc0f787a10ece1e94429879f0fde318c35a85870b0a193c2f983f308a6411a067c003012a02ac19885c127960ef42478061082a102c00680630116107c390879f0f4e1e943d087ef2476214c3b38d91021a16cc8d691a12242318c35a85870b0a17cc22983f281570cc42e093cb077a123c030841508160034031841f02ca02ac8d48131234902ae19885c127960ef42478061082a102c0068063012a107c05594f30b5e03b2055c33102ca00ec0458415081617041de800d091e4f2c20f80ab235e44948d8816f0ca61e7c3d387ef0f0220d472140ab866205940458415081617041de800d091e107c05591b3224e194c3cf87ef10260fd42c3884281570cc40b285c1077a123c3b5409580c20cc42e093cb077a123c20a840b001a018c20a840b0b820ef40068331012a3f7c7f2802f07b63f6a04ac415081617041de800d083e025485590a307b600bc84c4095826217049e5841508160ef400690a921420f6c017909680c7107c21180631eea3d947a5882d1ee63ddc7b885ab00ce193c0c940638846018c0b28fc90e563f3a031c41f084616cc0318f5f00623d747ad86b50c9e13f40f1886110ce204c3d48477000a20e2031c5b3083e108c13180631f961ad41a240638e421e843b387a510a61e7c3f78423082a17040c08fbd1f8e1ad463185a90dc61b9c337808f08a627849d08f84801b003427a81f680c317049e58331083e102c21180611f763ee47b68fb703023d5a030c5c1077a123c9e58331083e102c20a8061059a018c00684f5025d018e0318095015640c481e83db208502ae2d987210f4a214c0559195222a466c35a8066815706040c7917507b6463204ac165233a467c4da919880c7427484983db213d01862e083bd08161054017c06f110213a41764003883e102c2118415019e4f4c8db80e9000600bc2d981ef0f4e018404a8ef5050a018a04ad1b70b6607bc3d387810f3e1fbc07780ab050a3bec0b784a102623a3c77c80951dd903be7658ebb2742182c214830b02da3b22055c9ef0fe6048c0b781b080c73cd476284a11239018621193d3236e03a4067802f0b6607bc3d38781083e102c20a806104f60a648a489ef032e02aa030c00300c246ec127891680c3107c20584150b821124231892a805f107c2058f4702ca068479b400381d2033c205841501de03a49e980cf083e102c20a8003005e3cd42508ec4805f16cc01784a101da3cea017c5b30361000e21193d3236e03a42d981ef0f3e1fbc067841f0816105409481b70116000c7658ec91d8e3b0c27e811c8007022c1d485b303de1e9c91d879f0fde075c01781b91e1632647958f3b1e8210ac07591f905b60cfc1f9876300c205ac35886b30c0e018c00141b982de01a439d41b79e6a3b140c08f328253108c9e991b701d216cc0f787a70f0248ec067841f081610540948f351d8a065c29a41298b6604a40768f268253022c23491b70b6607bc3d288530f4e48ec3cf87ef036e3c2c64c8ecb1e7600bc21583f307e2161c30386090a0619e43fe86b10d6604a20dbc5b3034206c60768ec68343022c0b780690ed903a621193d3236e033c20f840b1dba3adc7738ee3011605bc09884a11dc2129c0d08ee51b3200449ba8edb01d217646588d15298903a676e83a91da207640328cf101d23b4c65b929d04e90686253841f1dc63adc25084150bce0c7c216825515cd03be79f823501de3cda067c5c123b2108c20f8eb1019e129c0f884231d6a3a742d98ea3236e07bc3d288530f3e1fbc20f8eb1019e129c74d84a108163aac20a8ead002200540d08eb326ea3aa421581b10d5e520c2228baa836316cc2b086791d42161c65b84fb07dd06862d981ef0f4a214c631864d24b60f6c26a8ea8833b0464825418fa33e410c0c091968313062401640f781ee1bfc0c4c5cd1301061e0d781a704a6143a0c2c271006101ee075807a8307128c1af417f910608620bec00f24c105ee8ac8d712169046685291ab234606048d340cf9d363abc75a81811d39032e0678563019604620bbc20b262d041602585bf077a46e41668737057e041427483d082db129c00ec4d50039059e1018fa322764504098913e82c306047de415b81ae3cc479c81311d8d05660c888f082731b4c36887e10755001e00386c127b104ce2a6818b11a24962097cd6500e22482096c40b082a07dc006411d88560fc2062c0c50d8a263208dc43d02c103160ce862d0e0e068410640c3a4162214a0a88f6818328944a282e51472031406080c316ce046c5f440c59472115403e80c517d22dc408dd3e709da0eba062cbf50bd60b8c57a8b71051e2fb494b941324f102f634e866a817302e41d940b3816604b4a39403980721d6c73b4039816639dc09680391c021fea01cc0691cee05049528389012200e409682a7023608740598245023a07a43e885e30f3e1e943da87d303b6031435784ef02a20c9430c82e5017a280c3ca8a06818b091497e80c5025e18cc47c880b10764a8c4a084ed05c20b94a268b3c825f2ccc3a88b4882370c5473b40b39cee0c5468a8ff30eb20e8c0488e77016639049258367069a01a44fe8b29165e) (ReplayFast.packedGroup 6 0x37c4d0802d069a108c00f83711a2a0d9417f8984803f1bc4939892b15f6007c06488c106f9037e0ea84f302a64ab41de837d0e4622b206cc423082a107c2e08431299a0ed406c80df03aa268401680ed01de108c2e08431117103be0648ad281db107c20585c1299a108c20a843101b2037c0ea89a1041e2b741a680ed048a2cbc59389fd165229dc3658b2c81db07544d086ce81bf4d245d9820e81b31054205844913b5010625e80410b820ef416b870708161054166841f084621dc3728c170f16042c79189e715e22b9c575851d024501062058415083e108c0c880410c5a1b943468d0b054a0364280816681b31ccc3464041882a107c21189290722268402040d581fe063411740cfa09246a485191a10b660b6a05ed371000502de132836b02ae4b2c0af896881570c647c44099853e006204bc183033502561c284a30c19024e4d880d88113001c248849d04f24694977819a810b45e424b917e80ff0d34412928b067901d61be830d04050196033881b109d017e16387e702021af202ec55f05e901665d39472809f4f4c0034045817a1f8201ac32f006100b610e80071a7a227439f82ca80430e540a840198baa174c14094d8800f00b4003846f0041001e0228019009e492413380d1005a00d402c8915000e03d427f4007806a011400c804f249200b40108249211e175c166864504d2001c8b28069204e21a4216915e80b300b40108045003200d4124804d00260162027c02d237600d60168021008a013401a824e809b19449ea404592560b2400c90ff004201140de935706ca00b401a811b282a42d4847823300d201340f587a50fa60e541908d15060e359402f4045806a423c87f823300d2008402681eb0f4a1f4c1ca802d049e4e541828320806b00b401082011e3a0064150829f21fe01c47d6912b1a16035c4524021a2c600b400c8021008a00d487f897305320a54895908f0bc60bcc1cb82410bd6054201ac021005a458c0228fad12e6084401a82a721fe0774147804f211e096412882e900de082c1578395072e44ac02e8019005a25cc037826504220b3434b837c80bb05a4155404f80320a4487f912b072e0dca022c021005a08b400c4035805a04d457782431e390086010892b05d60062010d0ff0032008410e9163005a423c128939525f60c148fe892b072a4d5c15180351f5a35cc19187a4806b1abc98a88be8043458c016801900d204d49fb82cf1e3a42d4115839500ba173c57794cb1c820e8c022908f006a089416885eb126e0084516404580ba013c0fe8fad219e035c3e1402d8166011401687a2808b0114016892a808b43fc00c8045043a00b403493571fe634541b2872500ca423c05981bd1aca013485a887f05fa07ac870879f060e1eac08f4065853e006202fc2fd21c1011605991511e3a017c10e82cd0032509c0629165008a423c1278b73006a176435786c70d7e0ee42d3864d0cea01947d682a3084a44ac373916080cb044c78e4045a1fe006407082a1052a0a7c85a8fad219e44ac06b8397128500b601690ff008a35dc7d680651e3a08fc06b89e680cb011491f802c808b00b499c82a722a20064034821d03e607d40598249049a42d40118f1d00ba39743d987af0eee1ee4022829313020ad438782b702f606bc20840459f5a4864044402d816643fc84780850d5a024c051933922a200640228f1d01321e7c3da8095016e3c748478035043a017c04c87a70eee01fc06f80d5021e45943cf87c5009a01a412781d7074e0b3470886dd005a01940be80e5020e04fc37f80f9105203cc870915f00ea0abc32b83091c72433c12f814f065616240a383c30f2205d45454095854e00640348267012e0252032c06922ca423c813886922be3c7401a821d01321e9c3bb807f01be03543cf87c5009a0b3470886dd005a0514072810303a2074c4148d83021243844be814909424e4c18481370ad10116847804d043a0a9c166801900d2011412590b50046174403286dd104202ac01f813d204d025686781db22b1021604980950c3e021204ac09322a2006478e83df22c652ac14d85b711620ada049c093012a033630080b2812b423c87f82f31f5a45440598233054e01a404a4093a11e43fc11982f31f5a0a9c8a880690166024c04ac04d03da1e7c3d387ab0eee397485a824b1e3a017c0d44093a672345484790ff046645442778aef07820b943c6404d8b66025200cc0cd0032245c04980cf048e03b45a0820b04120132076cd15003303348b18245003217ac5a14019922e024c0678247019a170c9ab8ff326f6029c38186f1117e23f4a6c80190621033e06780cd024e245a074c4ef25f5033e066891704b2050c066916321fe423c81386530f4a1f4c13b8245019a43fc8b185eb122e08745a18395064d033604985d903c2027c69f86210ead026605f8095818a4592049c9171a7e025404989db056e0aec0d381b5019a0264055d317054e0b3484790b5043a43fc12793d522a239743d887ab0f961e7c1a19027002603dc3f190e11166457a04ac73d122d024e034824d0b7a024c9758fad0c2a18bc02d820514ee45840b7935d204d024e78e85bd216a34fc86782b7055248e403481b31f5901860308cff0b9247648ee825d2992023c70080570c5a018e18688971255018617591dc8077166c2cb80fd0125))) (q (q (ReplayFast.packedGroup 6 0x4d44021cf95004e3dbc7e0869f008500ee016806f069a00ec9ab82ce8077018413d8073002a009c01d8f6e80df018413d8073002a009c7b78093007708741998141091e00541da8f5909323ef408780b300de4e3c26a8083028600ec177929281273e8c0498fbf00c209ec039802d002a009c7b785b5076a0bcc167839501560ccc24793070d5e05447ca40ab804e3dbc0558fc1037a0882055c027046e3dba049c06104f6009c7b780c9004e3dbc00a83b50666127c2488f591f7a043c43980b280c309140168015076a0b3469f8b15120a0a0a01bc1411eb100b601686af006e018409a8ead002a009c7b785b51f2a024c7e180bf0f4a214c36d8032812704d4039c015076a043ca1a4061806e00b435780271ede00541da8fb1016601a40878fc302160f640928ead01263ef201bc2a7006e3ec410e8015004e3dbc2da83b505e601a40304037846200b61538015004e3dbc2da83b505e601a40168fb1006e0874030c1ed0f3e1eac72e8f7b1f6200541da83d9240e02ca01bc015076a0332016c02d026a00541da8601286900b60348015004e3dbc2da83b505e608740f6879f10261ba410884cb09ba13547de93d7005a50d40a094c71eb100b67de8015076a043c6b28fc30f3619649b98f590d263e22013c037004e00b201bc061006e009c123873c80c300540138fc1076a02cc01b824725823dec7ca81f500c24ecc7e18a2d0bd601cc7c48307171901ce0ef865f28f61a0c3474061802a009c1da80b31a2a13bc108892a806f009c00a83b5286a0cb40594027804e38040878fc3004e005475680611f7a0f647d8807926e9009e013810f1f85009e2de8015006e01cc75683d91f62175c16a80270bf101ce2de824d0bfd00de7bd80371cc23ab201bc0151f2a00dc7ac93ff1f1201849058fbc80c300dc7ac80150b620b143578060806f00541da8e611d5a043c7e180370f3612747df80730a2500de2468015021e3f0c2d88e611d5a00dc3f4885307b23ec416a82bd004e1abc6398f89241600ca01bce61002a043c7e185b1006e3ab2030c2bd0a25012e00a83b510fa3ec46b292ef0f361e22021c0151f8616c4021846d07ae1e9c3d28fb10fd6214c019938f0b2e4bbc8fd8f5880673f0c00a83b51f7a1e6c682402d802a0ed4a1a4015809e3d6400a810f1f8200cc7b785af1f5a12f42e2802d00320b640658109083e0e02019cfad1eb218e400acfad1f8600547b780331f82018475688d51f7a06547ca403380ae00cc6cc825d11aa123c7df8fbd103e13f42058fb4802b3f0c0168fad03ce00547de80ab26fe3d644c58ca10e4100567e18015009502ae7e1804b81563f0200acfad094e079c9bf8d99002a006420f840b196e19a402540ab805a013c7ac87211f5a00cc06c87a7247631847de85e701aa02ac26a80450b1902ae24480aa81ab013c7ac8fad0942035206cc02d1f5a12dc25381611f7d035620f8fbe81973eb407580cb1f7a035408784d50b1903567458fac8197039407588271f7903260878fc104763e52019c107131600cc0308eac808b018402240bd8d1651f41f28710815f399c02781bb1d8d02860b784a1141a1c8202ac6f30355011618a821d00fa02f2020c29f25d100be269889e802300441c8862d0445004601784f3002100be008840b059a113c2e08a4d005e018402084e925f613d40978257045603fa020c44f149a0b3438d8446805f2934205844f005e01f4082873707320874001402f8022170420f802f149a0b34227815d09ea0282008c02f0816113c2e0841f1af60fb48eb83bd003e00440208a4d008a189402a872f0c824c2428580a109de1bc44e240a184de0bfc06a4055889e293437891de808b01046bd804501c5012e94e8300808317048eb801107da0ef4205844f09da1bc44e28bb2805f108c2e0802f083e0fb41de8272805f107c007804b084601040c8829f005d012e020842308160b3422785c10d72073c0d191d90af6062c0c8862507761c9c0aa833b053e259400f94770142133416740418846102c166844f0b82517420f80410096293411381cf23b204ca025c0cb23bd010620f85c128ba108c205844f07da158c8ef80ae805f113c2058a4d08920b342e080cb23be111ca2e83bb0082003c0c8891913c20dac01782cf07fa093c26693a6808b102c166844f0b8209eca2e88fd083e108c022804b077629344dc82d323bd012e20585c104f6107c022842328ba113c52691df0ac6015407d8040808b09ec04f85c1081609eca6c945d089e011452684e929d1011613d841f0b825334a2e840b089e011417b930d08ad01160f8841f009608bc12c80fe8083006406c83ec8033007c00c84230dc601042e082cd083e10541c886210c5a2684450898b145a1a7c12285eb214a469c8d590eb209612840b781108033032400f8041059a10541c889a10c5a188420f8423008a083c00c82ac808b107c2fd82cd0c5a188420a85c108c609f43be84a701be11ac19486f90089037e3ac814d16e9032600f862d28e5007e20f8415084617041da801f0322032406f89a1070200b453889bb1a160bfa06fc423003e06440ea80df070226ea06fc1d508162ecc224892a819317041de80c901b313cc4d040c980fa01041da802d0005007e02085c1076a278406f89a1005a007c03e8002803f0ed406c85c113c2) (ReplayFast.packedGroup 6 0xe40228141001226840038a2d004e0ccc04e40398062007c17f829512e60ae405991d90de100c600f8cb1290617640bb82b7149a0a5401f82fe803f00c468a8039018a007c14a800903e603842db82e71255007e02180390d7e1b1c1dc8049018a18b427a892b00362934233803f298a003c026841f003e19a44d7404d812e001a007c013001e013c8e9808507b224f2021cd1501d200e44958973009a14ca01cc62500ca00e441e85dd079e010c03380351a2a24aa01cc62b0c4a01940498d0b2422018414f81a7079e066401c409389ea019c04980351255024e0748064806b006c01a406793d6026a032c2510012095a01fc141000100e612880c7079e02ca00dc64501a2006a00bc0ff0072245c1648265002d00e61649249022e00e457782a7006218044b9846715d202cc85290d9076a013c8258423004252542058317235500e692182c9249200c4300897308ce00e201ac467016500c668a8afa801709944d54001821e024c0038031062a0874125800b0f121f2424780270f3e1e9468787ab0fa600d4187803f0002397201fd17f094640ca000c2a7004e482c495839500020c1c1904035a17a128c7f840018002128c7fe400b862a092c10e8093000e0024a5990a71fbe417c8fd89010fca1fb483487ab0f1e00d484a887d060a482c00540358126001c8fd87e51026343c21e8845214100c6004809300d22432002c009000a067404e80a9014500164d78009000a00c485190a7214242942d5806701d62194032923b09fa18ec84e8413004100c6004800500620b2c08c40318012001401f85af006208ec88c847f223d00c62d78009000a26bc06780a7007e20e43d387eb0062028401040318846116c0034005935e00c40b290492096411c7ef80350b56078c430886710261ea441c92f9000a262c003884f081a13f481e409d813a4292054c9af001206742d780a70d6a44640c0911a814f48148d240a3911200c204ec22920e5024e406812c811f0b3409c408b859a039a043c2cd03c90176166805c81070b341064081859a1efa03dc2cd114101d6166868680e70b343c3406f859a2362030c2cd111d014e166879280970b344114049859a1f82021c2cd0c850106166874e807b171445e80a7003100ee01881851f1e254c0b7895c8013002420c803b12563804004825d1cc202cc4cd875b056d0026974813b0092050c700923f059a020402181890f3a07d404e93170082050401e86a500763984022875b053e0ad415b870f12e606bc393872f11ca02cc386879308ce018c279800911f617944a293b312d901060228041007639840a080491c02012c5a08245262e119c27984f716762d0c2f581ff1185012e02482cd028248fc040803d0d4a00ec70081f50086225c3168074808700ec4954041828200ec73080bb0eb625cc495403d85424ba201dc04126ad00de0e28a9480670acc1e6402d80a603ea00dd3e70515002e24d8c6d214100260048203006644c40058419080e10748a58fa91056064424f801b08ce4d5c89e8069017201ec98b85ef085a451a00dc00b08320024101841d1056064401991312296127c91784f312b9002601d803702823c640058257005a35dc7d4800b082a44c4203913d011600243c187ed07b219c489c914f25f635ac00d81708077049c01bc141277608f4005841d2112002c20a91310b6a3c647d480690f321e9c3c08407227a022c004402d8832452a005c00b04f600dc0479131005a4224059814104064d1c6be914b0932103c8a3938f09aa0afc949400b806e023c898803b0406002c8a78037011e44c4016908901660c5410e87890932127c8a3914b271e176c043403b828200de8a18011294100b68a18011007600dc89e9143226201a4051803d01ba022c21380a9040a1de414487ef21964e84215802d227100de8a185c30c26104c2078fa92296037401b82952196528405983150282091c4b9819113064bd4859403780b218ba005c3b5294243ec1018037011e44c4005803b9aee3ea201bc203011e44c48fd87ed0f520d0c844400b894600dc005914301ba47ec3f6878f0f0614d450b914b21960814144400b8086002c03480a30076085a021c0a3037e00ee20c882a806f16c48988033882a00448a1402d8fde1ed403481db27420aa421491bb2165009e91a84970946411a010cf95006600540138f6f0b6a0ed41798021043a00ec0f787a50fa600b47e0869f07ae0c947d88305008623b2019c015004e3dbc2da83b505e6008410e81ef0f4e1fac01980371d5900ce00a80271ede16d41da82f30042087401d81ef0f4a214c1ec8fb1009600cc26a811a809700540138f6f0b6a0ed41798021043a00ec7e181ef0f4e1fac1ec8fb100de01843d288530f3e1eac01686af063635940398f5925de012c7de8f7b0cf64bec37184e90ce501ce8fd801480df00540138f6f0b6a0ed41798021043a07bc3d387eb006e3ab40138f6f007600542da83b505e6008410e83d91f62054434f86af00e100de01d8fc3006e0052030c015004e3dbc2da83b505e6008410e803b1f8607bc3d387eb00c200de8fd803680c300540138f6f0b6a0ed41798021043a0e540f787a50fa60c84182802d1d5a0f6410f8fb0804300b400a80271ede16d41da82f300c23ab47ca8239286a180416786af0041018601d802d059e)) (q (ReplayFast.packedGroup 6 0xe8c20384150c5618b40038753298a19dc2fe400792264f7ca4a4001800e002c0008045062a002445d80b2800f002c003838103220024007810f1e7a0964538400f800a00644e98a95151a26bc4a782d11501001e00280070cbe12e46b34007800e15040014007883e001c005800f004e007404a400f800648bca62400b803204540024009800a007c001800b00220a5414f800f018618b420380030af2106420a922f001235dc2e18015122621045dd82df03e601040a24015a7be2642007c0e12376106420a8003053e48bc0048d77005e00ac0bc80bd072e05cc007801189e600b2007c5471511002e00f80030012170c002800b001e0044288400f8c5a000c14f922f052a35dc2e180c30022002400384270aea15040168913004e284c03f827e8017007c001829f245e002414a8005081e102c28880c312560adc15a8023030e185a002c0030746000c27b8003000a002c00784070af2105420c80090b8613b40a984f3002a07e49ae817f29de49cc0198075014a00ac4a2804715d2096a00ac0090b860a7c14a862d0c4a01bc00a807703e619f40bf833506190056004802b12e60052007c4070af213cc07080091aee170c27b860119623594a2c809902a6003c14a81f30e1e01040698144801f038404f893313b5002e00184f70032000c002800b021e038400b83a300120af4035940b06b6003c0124017874635dc2e1841f23b223548ee8d7b00ae33fc205839124b2018c0b3400b800a170c001800b0023015c99d400b8016001400485c3243e144412b400b800600140e9800900410016001800b002213b40a981d309e6001400b8021252602ca010c6f124e60c74059401791060f3405940058006002c01481d509e60044002802100e23594a6280250282022400b4029806200d4001857309e6074c276800b0022008401494c4806b000c279815309da0044002800b0282220c1e6826f016500c600185730aea483a00ec01d004900a6003802700be02cc012c0010099008600184f7000600840058003116a241c160400b80060e8ca398003001613dc010c62d0295002e00880030aee15e420c80190016007c315862d0c4a483c029802100de011c19b8a2d004a53142f594fd118605044a340258bbe007402385191289008600185770af2483c00c80110832008400e8401298900860088019000615e42bb920f001610640158141051a531200fd4030005002e00194030032000c2bb8579241e531400185790aee483c31685b70022107420c801f02820724495800b00420a641be8563056900860c8829700a2255a00fc003003713dc137401989e6000a00bcf3b22f600441ec800680230ed40088019082a013a00acb4105920a5400b400d8746000a002c4f700070054001809f0006005447e94d9001a001448b806523764bec1e780b51682034400d80f104b1006ea6c90ee802f02b40324005801a0014001801529b251d406889da800b003400b80652376000c00a8005284e006c00f4005800601a407182451a7e003400b8065085a46ec10e83bf002a01f40228141000a106445a85fd09922d3450285e116a1001600f91df0b7e103c002401f8c5e51745f9401b801a005c03292fb09b6000c00a8259284e0a2401492d712c2364c4d4400d803e000c20e84190036003448b401f8036000c48b80b30846107c006401b80d2006c20e84230121006e00180e3003e005447e94d90042006c01a866308ce0ed420f81a7009e48441c181588043000c4ed401f8006007c48b8065040e276a00fc00301c60054a6c89171a7e019400f846701660ed420585c1083e013c2188159007a00841538121035e01cc2948879001217a2010c003122e2d0410d81d10431007e00d897b0515005600a801f000611ac02c4015840a1884313801700b6000c03280691a7e29dc0718025002a008403c8e4701021d64a39401588ce46ec0598e67015e21e4211816f00290096001801700ca1884313801f00b600940108467008a02ca012c06d00fa01a41228d3f077e391c0408759168607340e183e88043000c69f801b051600945a0401f802e1d5400f80650c4e1884043805500f5007e00b80030106023c69f808a802f245c001c03105d6000c2df801f0062532c738949500de0e94087801728360b2200bc003003e00c4a65868d06aa043c0cf8034800700c4a658e410072000c23384070c4a18ac010803704b23c8c164801700de085201bc0210006105420e841908ce113c01c80312996390400f827b00fa05040218049006e28b2024c1ad006100de01b898e8087058c924403796d236cc41f87f9006e17ac02188c31afa0faa021c5eb05a215945404021800618ac20384670062532c720801f196218042048177034e0e7c1a68365016228b44c781c7006e4f3c168871716da2cb454040038072007c4d080030b6e010a001c0490546268401080311c820d94a65801f00720a644c780db01ae28b4165800301660efc4b98b6907d200da024d3570061010e01f8b7280730bac018c92b003e00c43168761082a10642338afb0036492498b864500e210b414a8527024e17f426494c480632bec00f862b0c5a1d84495803100ca50ac105804b0072077432280b3149a0ed4211804523b2107c2058067002a0d5c43c84a702b6287201cc031043a007c13d852706da) (q (ReplayFast.packedGroup 3 0x107c8ec89ae801f16fc09588bc800f0004002800f0b7e1c1c003400f80060004008800f09ee11aa007c0110b6e105420385770ae200040028299074618940098753001e21045dd82df14264bf419c84f706f1004e00480050282004c13793df01f5004600280110026054c2798c58802315dca01862b0c4a014c1d18001053209ec20a8407083a15e42b88009000a1d4c00788411776284c1818973043a094412c820701820bec05b803a801f0004002920b110a19a40fd9417034a0c4c02e40018002000c917947280030004211841d0536000c917800b800600244958973016600fc00d4001800a002c000841908ce) (ReplayFast.packedGroup 2 0x34001800108ca000449584ed011900065d98001000e002c002870b00060754a394005800a000414c80088017002c002c5c10b6e163c2c58007000a02cc2ef88a2801700044f08009801e001c00183a30012002c57d804505fd003e000800307460014007800709e213ac244800b298a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30868 : (runProg 6 (evenMask 217) (s30868,get4 s30868 0) p30868).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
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
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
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
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6137 := (m.poolC false [9, 36] [30] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6141 := (m.poolC false [9, 39] [30] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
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
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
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
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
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
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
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
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h26 h36 h72 h76 h88 h90 h92 h100 h102 h108 h118 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30868 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3663,Z7106,(R u1 Z3 1)⟩,⟨Z917,(R Z4788 u72 72),Z917,Z917⟩,⟨Z1923,Z5749,Z1923,Z1923⟩,⟨(R (R Z2698 u100 100) u120 120),Z6524,(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩⟩,⟨⟨(R u76 Z175 76),Z3881,Z7240,(R u76 Z175 76)⟩,⟨(R u24 Z1079 24),(R (R Z5088 u26 26) u90 90),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2121,Z5992,Z2121,Z2121⟩,⟨Z2994,Z6660,Z2994,Z2994⟩⟩,⟨⟨(R u65 Z450 65),Z4268,(R Z7646 u92 92),(R u65 Z450 65)⟩,⟨(R Z1286 u90 90),Z5293,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2312,Z6107,Z2312,Z2312⟩,⟨(R u118 Z3217 118),(R Z6818 u92 92),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨Z708,Z4630,Z7783,Z708⟩,⟨(R Z1551 u90 90),Z5499,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2511 49),Z6256,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3378,Z6937,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3718,Z7125,(R u65 Z27 65)⟩,⟨Z972,(R (R (R Z4815 u26 26) u72 72) u90 90),Z972,Z972⟩,⟨(R u102 Z1968 102),Z5834,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u118 (R u102 Z2787 102) 118),Z6556,(R u118 (R u102 Z2787 102) 118),(R u118 (R u102 Z2787 102) 118)⟩⟩,⟨⟨Z244,(R Z4006 u72 72),Z7272,Z244⟩,⟨(R u118 Z1121 118),Z5141,(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨Z2155,Z6018,Z2155,Z2155⟩,⟨(R u127 Z3050 127),Z6718,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z503,(R Z4360 u120 120),(R Z7674 u92 92),Z503⟩,⟨(R (R Z1415 u12 12) u26 26),(R (R Z5332 u26 26) u90 90),(R (R Z1415 u12 12) u26 26),(R (R Z1415 u12 12) u26 26)⟩,⟨Z2358,Z6141,Z2358,Z2358⟩,⟨(R u63 Z3247 63),Z6844,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4662 u120 120),Z7819,(R u15 Z741 15)⟩,⟨(R Z1656 u88 88),(R (R Z5537 u26 26) u90 90),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2536 113),Z6310,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3489,Z6983,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3761,Z7148,(R u1 Z44 1)⟩,⟨(R u24 Z988 24),(R Z4857 u72 72),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2019,Z5856,Z2019,Z2019⟩,⟨(R u127 Z2849 127),Z6588,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4048 u72 72),Z7422,(R u15 Z308 15)⟩,⟨(R u24 Z1184 24),(R Z5184 u120 120),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R u108 Z2178 108),Z6044,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3108,Z6738,Z3108,Z3108⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z4422,Z7714,(R u108 (R u76 Z606 76) 108)⟩,⟨Z1492,(R Z5370 u120 120),Z1492,Z1492⟩,⟨(R u102 Z2385 102),Z6184,(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨Z3264,Z6870,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z760 15),Z4716,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u36 Z1770 36),(R (R Z5573 u26 26) u90 90),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6416,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3546,Z7019,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3842,Z7185,(R u1 Z101 1)⟩,⟨Z1046,(R Z4894 u72 72),Z1046,Z1046⟩,⟨(R u36 Z2049 36),Z5918,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u113 Z2952 113),Z6620,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u24 Z372 24),Z4174,Z7590,(R u24 Z372 24)⟩,⟨(R u24 Z1200 24),(R (R Z5222 u26 26) u90 90),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2230,Z6072,Z2230,Z2230⟩,⟨(R u127 Z3166 127),Z6758,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4496,Z7750,(R u79 Z659 79)⟩,⟨Z1520,(R Z5415 u120 120),Z1520,Z1520⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6218,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3316 u120 120),Z6900,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4767 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1830 36),Z5693,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2635 113),(R Z6468 u92 92),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3619,Z7047,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3670,(R Z7110 u92 92),(R u1 Z9 1)⟩,⟨Z949,(R Z4795 u72 72),Z949,Z949⟩,⟨(R u102 Z1954 102),Z5818,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u49 Z2717 49),Z6536,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z3918 u26 26) u90 90),Z7245,(R u1 Z200 1)⟩,⟨(R u24 Z1087 24),(R (R Z5104 u26 26) u90 90),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2133,Z5998,Z2133,Z2133⟩,⟨Z3012,Z6672,Z3012,Z3012⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R Z4302 u120 120),(R Z7652 u92 92),(R (R Z480 u12 12) u26 26)⟩,⟨Z1344,Z5303,Z1344,Z1344⟩,⟨Z2328,(R Z6124 u92 92),Z2328,Z2328⟩,⟨Z3222,(R Z6823 u92 92),Z3222,Z3222⟩⟩,⟨⟨Z718,(R Z4638 u120 120),Z7793,Z718⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5510 u26 26) u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2524 49),Z6267,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3415,Z6964,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3733,Z7131,(R u65 Z31 65)⟩,⟨(R u24 Z976 24),(R (R (R Z4822 u26 26) u72 72) u90 90),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1977,Z5839,Z1977,Z1977⟩,⟨(R u118 Z2797 118),Z6566,(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4022 u72 72),Z7280,(R Z270 u38 38)⟩,⟨(R u24 Z1130 24),Z5166,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u108 Z2165 108),Z6027,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 Z3061 127),Z6722,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4376 u26 26) u90 90),Z7688,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1447,(R (R Z5336 u26 26) u90 90),Z1447,Z1447⟩,⟨Z2367,Z6147,Z2367,Z2367⟩,⟨(R u127 Z3251 127),Z6850,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4676,Z7829,(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5541 u26 26) u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2541,Z6320,Z2541,Z2541⟩,⟨Z3496,Z6989,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3765,Z7154,(R u65 Z64 65)⟩,⟨Z1000,(R Z4878 u72 72),Z1000,Z1000⟩,⟨Z2027,(R Z5863 u120 120),Z2027,Z2027⟩,⟨(R u24 Z2878 24),Z6598,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u79 Z340 79),Z4140,Z7437,(R u79 Z340 79)⟩,⟨(R u24 Z1188 24),Z5188,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2187,(R Z6056 u92 92),Z2187,Z2187⟩,⟨(R Z3119 u92 92),Z6742,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u15 Z620 15),Z4442,Z7722,(R u15 Z620 15)⟩,⟨Z1497,Z5395,Z1497,Z1497⟩,⟨Z2390,Z6194,Z2390,Z2390⟩,⟨(R u63 Z3268 63),Z6882,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4724 u120 120),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1808,(R (R Z5582 u26 26) u90 90),Z1808,Z1808⟩,⟨(R u113 Z2577 113),Z6428,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3557,Z7026,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3854,Z7220,(R u65 Z115 65)⟩,⟨Z1053,(R Z4899 u72 72),Z1053,Z1053⟩,⟨Z2083,Z5959,Z2083,Z2083⟩,⟨(R u113 Z2958 113),Z6631,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4188,Z7611,(R u1 Z414 1)⟩,⟨(R u24 Z1204 24),(R (R Z5229 u26 26) u90 90),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z6079,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R Z3198 u54 54),(R Z6767 u92 92),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z676,Z4510,Z7756,Z676⟩,⟨Z1530,(R (R Z5427 u26 26) u90 90),Z1530,Z1530⟩,⟨(R Z2476 u44 44),Z6223,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3324,Z6907,Z3324,Z3324⟩⟩,⟨⟨(R Z885 u26 26),(R Z4772 u72 72),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R (R u36 Z1843 36) u44 44),Z5725,(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R u36 Z2655 36),Z6494,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3637,(R Z7056 u92 92),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3686,(R Z7115 u92 92),(R u65 Z19 65)⟩,⟨Z960,(R Z4802 u72 72),Z960,Z960⟩,⟨(R u102 Z1959 102),Z5823,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6541,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u65 Z221 65),(R Z3988 u72 72),Z7254,(R u65 Z221 65)⟩,⟨Z1107,(R (R Z5110 u26 26) u90 90),Z1107,Z1107⟩,⟨Z2141,Z6003,Z2141,Z2141⟩,⟨(R Z3016 u90 90),Z6697,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R Z484 u26 26),Z4320,(R Z7659 u92 92),(R Z484 u26 26)⟩,⟨(R Z1389 u92 92),(R Z5311 u120 120),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2345,Z6131,Z2345,Z2345⟩,⟨(R u63 Z3233 63),Z6830,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z722,Z4650,Z7800,Z722⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5521 u26 26) u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2528 113),Z6278,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3451,(R Z6973 u92 92),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3745,Z7137,(R u1 Z36 1)⟩,⟨Z980,(R Z4838 u72 72),Z980,Z980⟩,⟨Z2001,Z5846,Z2001,Z2001⟩,⟨Z2806,Z6572,Z2806,Z2806⟩⟩,⟨⟨(R u102 Z282 102),(R Z4030 u72 72),(R Z7340 u92 92),(R u102 Z282 102)⟩,⟨Z1168,Z5172,Z1168,Z1168⟩,⟨Z2170,Z6034,Z2170,Z2170⟩,⟨Z3075,Z6727,Z3075,Z3075⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4398 u26 26) u90 90),Z7694,(R u79 Z550 79)⟩,⟨Z1471,Z5341,Z1471,Z1471⟩,⟨(R u102 Z2376 102),Z6159,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3255 127),Z6856,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4692,Z7841,(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5562 u26 26) u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2549 49),Z6335,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3503,Z7002,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3794,Z7160,(R u65 Z68 65)⟩,⟨(R (R Z1018 u88 88) u92 92),(R Z4883 u72 72),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨(R u36 Z2035 36),Z5868,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u49 Z2921 49),Z6603,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z346 79),Z4160,Z7450,(R u79 Z346 79)⟩,⟨(R u24 Z1192 24),Z5193,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R Z2212 u44 44),Z6062,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3151 127),Z6748,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4456,Z7734,(R u15 Z634 15)⟩,⟨Z1503,Z5401,Z1503,Z1503⟩,⟨Z2397,Z6200,Z2397,Z2397⟩,⟨(R u63 Z3272 63),Z6890,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4753 u72 72),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1815 u100 100),(R (R Z5586 u26 26) u90 90),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2610 49),Z6446,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3582,Z7037,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3866,(R Z7230 u92 92),(R u65 Z126 65)⟩,⟨Z1070,(R (R Z5059 u26 26) u90 90),Z1070,Z1070⟩,⟨Z2104,Z5964,Z2104,Z2104⟩,⟨Z2976,Z6640,Z2976,Z2976⟩⟩,⟨⟨(R u1 Z426 1),Z4208,Z7629,(R u1 Z426 1)⟩,⟨(R Z1259 u26 26),(R (R Z5234 u26 26) u90 90),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u108 Z2280 108),Z6090,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R Z3203 u54 54),Z6783,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z690,Z4538,Z7767,Z690⟩,⟨Z1540,Z5457,Z1540,Z1540⟩,⟨(R u108 Z2491 108),Z6234,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3345,Z6911,Z3345,Z3345⟩⟩,⟨⟨(R Z889 u26 26),(R Z4778 u72 72),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R Z1893 u38 38),Z5734,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u36 Z2667 36),Z6503,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3644,Z7061,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3703,Z7120,(R u65 Z23 65)⟩,⟨Z967,(R Z4811 u72 72),Z967,Z967⟩,⟨(R u118 (R u102 Z1964 102) 118),Z5827,(R u118 (R u102 Z1964 102) 118),(R u118 (R u102 Z1964 102) 118)⟩,⟨(R u113 Z2739 113),Z6547,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z3998 u72 72),Z7261,(R u65 Z232 65)⟩,⟨(R u118 Z1111 118),(R (R Z5114 u26 26) u90 90),(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨Z2145,Z6013,Z2145,Z2145⟩,⟨(R u63 Z3025 63),Z6708,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z492,Z4344,(R Z7667 u92 92),Z492⟩,⟨Z1399,Z5325,Z1399,Z1399⟩,⟨Z2351,Z6136,Z2351,Z2351⟩,⟨(R u63 Z3239 63),Z6836,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4656,Z7807,(R u15 Z731 15)⟩,⟨(R u24 Z1623 24),(R (R Z5531 u26 26) u90 90),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u113 Z2532 113),Z6290,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3464,(R Z6978 u92 92),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3756,Z7142,(R u1 Z40 1)⟩,⟨Z984,(R Z4852 u72 72),Z984,Z984⟩,⟨Z2009,(R Z5850 u120 120),Z2009,Z2009⟩,⟨(R u63 Z2823 63),Z6578,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z4038 u72 72) u120 120),Z7361,(R u102 Z293 102)⟩,⟨(R Z1179 u88 88),Z5177,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2174 108),Z6039,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R Z3094 u44 44),Z6732,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R (R (R Z4410 u26 26) u90 90) u120 120),Z7702,(R u108 (R u76 Z595 76) 108)⟩,⟨Z1480,Z5365,Z1480,Z1480⟩,⟨Z2380,Z6168,Z2380,Z2380⟩,⟨(R u127 Z3259 127),Z6863,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4700 u120 120),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1755 102),(R (R Z5568 u26 26) u90 90),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2569 113),(R Z6404 u92 92),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3521,Z7012,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z87,Z3827,Z7171,Z87⟩,⟨(R (R Z1022 u88 88) u92 92),(R Z4888 u72 72),(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨Z2039,Z5890,Z2039,Z2039⟩,⟨(R u113 Z2940 113),Z6615,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z366,Z4168,Z7471,Z366⟩,⟨(R u24 Z1196 24),(R (R Z5208 u26 26) u90 90),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R u108 Z2219 108),Z6067,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3162 127),Z6754,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4484,Z7741,(R u79 Z648 79)⟩,⟨Z1510,Z5411,Z1510,Z1510⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6206,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3294 127),Z6894,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4761 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1822 36),Z5659,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2624 113),(R Z6456 u92 92),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3596,Z7043,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3875,(R Z7235 u92 92),(R u65 Z130 65)⟩,⟨Z1075,Z5081,Z1075,Z1075⟩,⟨Z2109,(R Z5984 u92 92),Z2109,Z2109⟩,⟨(R Z2989 u26 26),Z6649,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z441 65),Z4236,(R Z7639 u92 92),(R u65 Z441 65)⟩,⟨Z1280,(R Z5265 u120 120),Z1280,Z1280⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6100,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u118 Z3212 118),Z6787,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨Z695,Z4622,Z7776,Z695⟩,⟨(R Z1547 u90 90),Z5463,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u108 Z2498 108),(R Z6248 u92 92),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3372,Z6921,Z3372,Z3372⟩⟩,⟨⟨(R Z912 u90 90),(R Z4783 u72 72),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨(R u102 Z1899 102),(R Z5740 u120 120),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R Z2694 u100 100) u120 120),Z6508,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,⟨Z3654,Z7071,Z3654,Z3654⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3665,(R Z7107 u92 92),(R u1 Z4 1)⟩,⟨Z940,(R Z4791 u72 72),Z940,Z940⟩,⟨(R u102 Z1951 102),(R Z5750 u120 120),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R (R Z2699 u100 100) u120 120),Z6531,(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩⟩,⟨⟨(R u76 Z181 76),Z3882,Z7241,(R u76 Z181 76)⟩,⟨Z1081,Z5091,Z1081,Z1081⟩,⟨Z2128,Z5994,Z2128,Z2128⟩,⟨Z2997,Z6663,Z2997,Z2997⟩⟩,⟨⟨(R u65 Z452 65),Z4288,(R Z7648 u92 92),(R u65 Z452 65)⟩,⟨Z1287,Z5294,Z1287,Z1287⟩,⟨Z2318,Z6108,Z2318,Z2318⟩,⟨(R u118 Z3218 118),(R Z6819 u92 92),(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨Z714,Z4632,Z7784,Z714⟩,⟨(R Z1552 u90 90),(R Z5503 u120 120),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u49 Z2514 49),Z6258,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3380,Z6939,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3719,Z7127,(R u65 Z28 65)⟩,⟨Z973,(R (R (R Z4818 u26 26) u72 72) u90 90),Z973,Z973⟩,⟨(R u118 (R u102 Z1969 102) 118),(R Z5835 u120 120),(R u118 (R u102 Z1969 102) 118),(R u118 (R u102 Z1969 102) 118)⟩,⟨(R u118 Z2788 118),Z6558,(R u118 Z2788 118),(R u118 Z2788 118)⟩⟩,⟨⟨Z247,(R Z4008 u72 72),Z7274,Z247⟩,⟨(R u118 Z1122 118),Z5144,(R u118 Z1122 118),(R u118 Z1122 118)⟩,⟨Z2156,Z6019,Z2156,Z2156⟩,⟨(R u127 Z3051 127),(R Z6719 u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z510 u90 90),Z4364,(R Z7675 u92 92),(R Z510 u90 90)⟩,⟨(R Z1416 u26 26),(R (R Z5333 u26 26) u90 90),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨Z2360,Z6142,Z2360,Z2360⟩,⟨(R u127 Z3248 127),Z6845,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4664 u120 120),Z7820,(R u79 Z742 79)⟩,⟨(R (R Z1657 u88 88) u92 92),(R (R Z5538 u26 26) u90 90),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u113 Z2537 113),Z6312,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3491,Z6985,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3762,Z7149,(R u1 Z45 1)⟩,⟨(R u24 Z989 24),(R Z4858 u72 72),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2022,(R Z5857 u120 120),Z2022,Z2022⟩,⟨(R u127 Z2850 127),Z6590,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4128,(R Z7425 u92 92),(R u15 Z309 15)⟩,⟨(R u24 Z1185 24),Z5185,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2179,Z6051,Z2179,Z2179⟩,⟨(R u108 Z3109 108),Z6739,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),Z4426,Z7715,(R u108 (R u76 Z609 76) 108)⟩,⟨Z1494,Z5371,Z1494,Z1494⟩,⟨Z2387,(R Z6188 u92 92),Z2387,Z2387⟩,⟨(R u63 Z3265 63),Z6873,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4718,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u36 Z1771 36),(R (R Z5577 u26 26) u90 90),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6420,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,⟨Z3547,Z7021,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3847,Z7191,(R u1 Z103 1)⟩,⟨Z1048,(R (R Z4895 u72 72) u120 120),Z1048,Z1048⟩,⟨Z2050,Z5954,Z2050,Z2050⟩,⟨(R u113 Z2953 113),Z6627,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z375,Z4176,Z7596,Z375⟩,⟨(R u24 Z1201 24),(R (R Z5223 u26 26) u90 90),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2241,Z6074,Z2241,Z2241⟩,⟨Z3177,Z6760,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z660 79),Z4500,Z7751,(R u79 Z660 79)⟩,⟨(R Z1526 u26 26),(R (R Z5418 u26 26) u90 90),(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6219,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3317,Z6902,Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4768 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1831 36),(R Z5702 u120 120),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2636 113),(R Z6472 u92 92),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3620,Z7049,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3680,(R Z7111 u92 92),(R u1 Z12 1)⟩,⟨Z950,(R (R Z4796 u72 72) u120 120),Z950,Z950⟩,⟨(R u118 (R u102 Z1956 102) 118),Z5819,(R u118 (R u102 Z1956 102) 118),(R u118 (R u102 Z1956 102) 118)⟩,⟨(R u49 Z2719 49),Z6538,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z201 1),(R Z3980 u72 72),Z7247,(R u1 Z201 1)⟩,⟨(R u24 Z1088 24),(R (R Z5107 u26 26) u90 90),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2134,Z5999,Z2134,Z2134⟩,⟨(R Z3013 u90 90),Z6690,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4304 u120 120),(R Z7653 u92 92),(R Z481 u12 12)⟩,⟨Z1345,(R Z5304 u120 120),Z1345,Z1345⟩,⟨Z2342,Z6127,Z2342,Z2342⟩,⟨(R u118 Z3223 118),(R Z6825 u92 92),(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨Z719,(R Z4640 u120 120),Z7795,Z719⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5514 u26 26) u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2525 113),Z6268,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3417,Z6970,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,Z7133,(R u65 Z32 65)⟩,⟨(R u24 Z977 24),(R (R (R (R Z4823 u26 26) u72 72) u90 90) u120 120),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z1978,(R Z5840 u120 120),Z1978,Z1978⟩,⟨(R u118 (R u102 Z2798 102) 118),Z6567,(R u118 (R u102 Z2798 102) 118),(R u118 (R u102 Z2798 102) 118)⟩⟩,⟨⟨(R Z271 u38 38),(R Z4024 u72 72),Z7287,(R Z271 u38 38)⟩,⟨(R u24 Z1135 24),Z5167,(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨(R u108 Z2166 108),Z6028,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3062 127),Z6723,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4380 u26 26) u90 90),Z7690,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1452,(R (R (R Z5337 u26 26) u90 90) u120 120),Z1452,Z1452⟩,⟨(R Z2369 u38 38),Z6148,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3252 127),Z6852,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4680,Z7831,(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5559 u26 26) u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2543 49),Z6322,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3498,Z6992,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3773,Z7155,(R u65 Z65 65)⟩,⟨Z1006,(R Z4879 u72 72),Z1006,Z1006⟩,⟨Z2028,Z5864,Z2028,Z2028⟩,⟨(R Z2880 u54 54),Z6599,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u79 Z341 79),Z4142,Z7441,(R u79 Z341 79)⟩,⟨(R u24 Z1189 24),Z5189,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2189,Z6058,Z2189,Z2189⟩,⟨(R u63 Z3127 63),Z6744,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4444,Z7727,(R u15 Z621 15)⟩,⟨Z1499,Z5398,Z1499,Z1499⟩,⟨(R u102 Z2391 102),Z6195,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u63 Z3269 63),Z6884,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4726 u120 120),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1812 u100 100),(R (R Z5583 u26 26) u90 90),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2594,Z6436,Z2594,Z2594⟩,⟨Z3559,Z7031,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3860,Z7226,(R u65 Z116 65)⟩,⟨Z1057,(R Z4900 u72 72),Z1057,Z1057⟩,⟨Z2084,Z5960,Z2084,Z2084⟩,⟨Z2961,Z6632,Z2961,Z2961⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4198 u26 26) u90 90),Z7615,(R u1 Z415 1)⟩,⟨(R u24 Z1208 24),(R (R Z5230 u26 26) u90 90),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u108 Z2274 108),Z6080,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R Z3199 u54 54),Z6776,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z682,Z4512,Z7758,Z682⟩,⟨Z1534,(R (R (R Z5428 u26 26) u90 90) u120 120),Z1534,Z1534⟩,⟨(R Z2477 u44 44),Z6224,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3325,Z6908,Z3325,Z3325⟩⟩,⟨⟨(R Z886 u26 26),(R Z4773 u72 72),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R (R u36 Z1844 36) u44 44),(R Z5729 u120 120),(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩,⟨(R u36 Z2664 36),Z6495,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3639,Z7057,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3697,(R Z7117 u92 92),(R u65 Z20 65)⟩,⟨Z964,(R Z4806 u72 72),Z964,Z964⟩,⟨(R u118 (R u102 Z1960 102) 118),Z5824,(R u118 (R u102 Z1960 102) 118),(R u118 (R u102 Z1960 102) 118)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6542,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u65 Z225 65),(R Z3992 u72 72),Z7257,(R u65 Z225 65)⟩,⟨Z1108,(R (R Z5111 u26 26) u90 90),Z1108,Z1108⟩,⟨Z2142,Z6004,Z2142,Z2142⟩,⟨(R Z3017 u90 90),Z6699,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z4324,(R Z7660 u92 92),(R (R Z485 u12 12) u26 26)⟩,⟨(R Z1390 u92 92),(R (R Z5313 u26 26) u90 90),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2347,Z6132,Z2347,Z2347⟩,⟨(R u63 Z3234 63),Z6832,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z723,Z4652,Z7802,Z723⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5525 u26 26) u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2529 113),Z6280,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3452,(R Z6974 u92 92),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3746,Z7138,(R u1 Z37 1)⟩,⟨(R u24 Z981 24),(R Z4842 u72 72),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2002,(R Z5847 u120 120),Z2002,Z2002⟩,⟨(R u63 Z2814 63),Z6574,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u102 Z283 102),(R Z4032 u72 72),Z7350,(R u102 Z283 102)⟩,⟨Z1174,Z5173,Z1174,Z1174⟩,⟨Z2171,Z6035,Z2171,Z2171⟩,⟨Z3084,Z6728,Z3084,Z3084⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4400 u26 26) u90 90),Z7696,(R u79 Z555 79)⟩,⟨Z1473,Z5344,Z1473,Z1473⟩,⟨Z2377,Z6160,Z2377,Z2377⟩,⟨(R u127 Z3256 127),Z6857,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4694,Z7850,(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5563 u26 26) u90 90) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2550 49),Z6336,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3505,Z7006,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3806,Z7162,(R u65 Z69 65)⟩,⟨(R Z1019 u88 88),(R Z4884 u72 72),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R u36 Z2036 36),(R Z5869 u120 120),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u49 Z2926 49),Z6604,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z349 u72 72),Z4162,Z7454,(R Z349 u72 72)⟩,⟨(R u24 Z1193 24),(R (R Z5194 u26 26) u90 90),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨(R Z2214 u44 44),Z6063,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3152 127),Z6751,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4458 u120 120),Z7737,(R u79 Z645 79)⟩,⟨Z1504,Z5404,Z1504,Z1504⟩,⟨Z2401,Z6202,Z2401,Z2401⟩,⟨(R u63 Z3274 63),Z6891,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R (R Z4754 u26 26) u72 72) u90 90),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1817,Z5633,Z1817,Z1817⟩,⟨(R u113 Z2621 113),Z6448,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3585,Z7038,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3868,(R Z7231 u92 92),(R u65 Z127 65)⟩,⟨Z1071,Z5066,Z1071,Z1071⟩,⟨Z2105,Z5966,Z2105,Z2105⟩,⟨Z2977,Z6642,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z434 65),Z4224,Z7631,(R u65 Z434 65)⟩,⟨(R Z1260 u26 26),Z5260,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z6091,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R u118 Z3208 118),Z6784,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨Z691,(R Z4542 u120 120),Z7769,Z691⟩,⟨Z1541,Z5460,Z1541,Z1541⟩,⟨(R u108 Z2492 108),Z6242,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3352,Z6913,Z3352,Z3352⟩⟩,⟨⟨Z902,(R Z4780 u72 72),Z902,Z902⟩,⟨(R Z1894 u38 38),(R Z5735 u120 120),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2669,Z6504,Z2669,Z2669⟩,⟨Z3649,Z7062,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3704,Z7121,(R u65 Z24 65)⟩,⟨Z969,(R Z4812 u72 72),Z969,Z969⟩,⟨(R u102 Z1965 102),Z5828,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u113 Z2743 113),Z6548,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4000 u72 72),Z7262,(R u65 Z233 65)⟩,⟨(R u118 Z1112 118),Z5127,(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨Z2146,Z6014,Z2146,Z2146⟩,⟨(R u63 Z3037 63),Z6713,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u76 Z496 76),Z4348,(R Z7669 u92 92),(R u76 Z496 76)⟩,⟨Z1401,(R (R Z5327 u26 26) u90 90),Z1401,Z1401⟩,⟨Z2352,Z6137,Z2352,Z2352⟩,⟨(R u63 Z3241 63),Z6839,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4657,Z7812,(R u15 Z734 15)⟩,⟨(R u24 Z1624 24),(R (R Z5534 u26 26) u90 90),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u113 Z2533 113),Z6291,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3465,(R Z6979 u92 92),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3758,Z7144,(R u1 Z41 1)⟩,⟨Z985,(R Z4854 u72 72),Z985,Z985⟩,⟨Z2010,Z5853,Z2010,Z2010⟩,⟨(R u63 Z2826 63),Z6580,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4040 u72 72) u120 120),Z7380,(R Z294 u72 72)⟩,⟨(R Z1180 u88 88),Z5178,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2175 108),Z6040,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3099,Z6733,Z3099,Z3099⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R (R (R Z4412 u26 26) u90 90) u120 120),Z7705,(R u108 (R u76 Z600 76) 108)⟩,⟨Z1481,Z5366,Z1481,Z1481⟩,⟨(R u102 Z2382 102),Z6170,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3260 127),Z6865,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4708,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1756 102),(R (R (R Z5569 u26 26) u90 90) u120 120),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2570 113),Z6408,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3524,Z7015,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z88,Z3829,(R Z7176 u92 92),Z88⟩,⟨Z1023,(R Z4889 u72 72),Z1023,Z1023⟩,⟨Z2040,Z5902,Z2040,Z2040⟩,⟨(R u113 Z2943 113),Z6616,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u24 Z367 24),Z4169,Z7485,(R u24 Z367 24)⟩,⟨(R u24 Z1197 24),Z5211,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R u108 Z2223 108),Z6068,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3163 127),Z6755,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4486,Z7744,(R u79 Z656 79)⟩,⟨Z1514,(R Z5412 u120 120),Z1514,Z1514⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6207,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3296 127),Z6895,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4763 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1824 36),Z5662,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2632 113),(R Z6460 u92 92),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3604,Z7044,Z3604,Z3604⟩⟩⟩,⟨⟨⟨Z139,Z3878,(R Z7237 u92 92),Z139⟩,⟨Z1076,Z5083,Z1076,Z1076⟩,⟨Z2110,Z5988,Z2110,Z2110⟩,⟨(R Z2990 u26 26),Z6651,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z446 65),Z4240,(R Z7640 u92 92),(R u65 Z446 65)⟩,⟨(R Z1282 u90 90),Z5266,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2295,Z6103,Z2295,Z2295⟩,⟨(R u118 Z3214 118),Z6789,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨Z702,Z4624,Z7778,Z702⟩,⟨(R Z1548 u90 90),(R Z5485 u120 120),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨Z2504,Z6250,Z2504,Z2504⟩,⟨Z3373,Z6925,Z3373,Z3373⟩⟩,⟨⟨Z913,(R Z4784 u72 72),Z913,Z913⟩,⟨(R u102 Z1900 102),Z5743,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2695 u120 120),Z6512,(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3656,Z7081,Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3666,(R Z7108 u92 92),(R u1 Z5 1)⟩,⟨Z941,(R Z4792 u72 72),Z941,Z941⟩,⟨(R u102 Z1952 102),(R Z5751 u120 120),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2700,Z6534,Z2700,Z2700⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),Z3884,Z7242,(R (R Z190 u72 72) u100 100)⟩,⟨Z1082,(R Z5099 u120 120),Z1082,Z1082⟩,⟨Z2130,Z5995,Z2130,Z2130⟩,⟨Z3002,Z6664,Z3002,Z3002⟩⟩,⟨⟨Z455,Z4290,(R Z7649 u92 92),Z455⟩,⟨Z1341,(R Z5295 u120 120),Z1341,Z1341⟩,⟨Z2319,Z6112,Z2319,Z2319⟩,⟨(R u118 Z3220 118),(R Z6820 u92 92),(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨Z715,Z4634,Z7786,Z715⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5506 u120 120),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2515 49),Z6260,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3397,Z6940,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3721,Z7128,(R u65 Z29 65)⟩,⟨Z974,(R (R (R Z4819 u26 26) u72 72) u90 90),Z974,Z974⟩,⟨(R u118 (R u102 Z1970 102) 118),(R Z5836 u120 120),(R u118 (R u102 Z1970 102) 118),(R u118 (R u102 Z1970 102) 118)⟩,⟨(R u118 (R u102 Z2789 102) 118),Z6559,(R u118 (R u102 Z2789 102) 118),(R u118 (R u102 Z2789 102) 118)⟩⟩,⟨⟨Z261,(R Z4018 u72 72),Z7275,Z261⟩,⟨(R Z1123 u88 88),(R Z5145 u120 120),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u108 Z2163 108),Z6020,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z3056 127),Z6720,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z512,Z4368,(R Z7677 u92 92),Z512⟩,⟨(R (R Z1418 u12 12) u26 26),(R (R Z5334 u26 26) u90 90),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨Z2361,Z6143,Z2361,Z2361⟩,⟨(R u127 Z3249 127),Z6847,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4668,Z7822,(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5539 u26 26) u90 90) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2538 113),Z6314,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3493,Z6986,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3763,Z7151,(R u65 Z62 65)⟩,⟨Z990,(R Z4876 u72 72),Z990,Z990⟩,⟨Z2024,Z5859,Z2024,Z2024⟩,⟨(R u127 Z2852 127),Z6591,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4136 u26 26) u90 90),Z7434,(R u15 Z315 15)⟩,⟨(R u24 Z1186 24),Z5186,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2181,Z6052,Z2181,Z2181⟩,⟨(R u108 Z3111 108),Z6740,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R (R u76 Z612 76) u92 92),Z4438,Z7717,(R (R u76 Z612 76) u92 92)⟩,⟨Z1495,Z5392,Z1495,Z1495⟩,⟨(R u102 Z2388 102),Z6190,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3266 63),Z6878,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4720,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1783,(R (R Z5580 u26 26) u90 90),Z1783,Z1783⟩,⟨(R u113 Z2575 113),Z6423,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3553,Z7023,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3848,Z7195,(R u1 Z104 1)⟩,⟨Z1051,(R Z4897 u72 72),Z1051,Z1051⟩,⟨(R u102 Z2058 102),Z5955,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u113 Z2955 113),Z6628,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z406,(R Z4180 u120 120),Z7598,Z406⟩,⟨(R u24 Z1202 24),(R (R Z5224 u26 26) u90 90),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u108 Z2269 108),Z6075,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3183,Z6761,Z3183,Z3183⟩⟩,⟨⟨Z669,(R Z4502 u120 120),Z7753,Z669⟩,⟨Z1528,(R (R Z5420 u26 26) u90 90),Z1528,Z1528⟩,⟨Z2454,Z6220,Z2454,Z2454⟩,⟨Z3318,(R Z6905 u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4769 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1834 36),Z5704,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2645,(R Z6484 u92 92),Z2645,Z2645⟩,⟨Z3632,Z7050,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3683,(R Z7112 u92 92),(R u1 Z15 1)⟩,⟨Z951,(R Z4797 u72 72),Z951,Z951⟩,⟨(R u102 Z1957 102),(R Z5820 u120 120),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2724 u54 54),Z6539,(R Z2724 u54 54),(R Z2724 u54 54)⟩⟩,⟨⟨(R u1 Z207 1),(R Z3982 u72 72),Z7248,(R u1 Z207 1)⟩,⟨(R u24 Z1090 24),(R (R Z5108 u26 26) u90 90),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2135,Z6000,Z2135,Z2135⟩,⟨(R Z3014 u90 90),Z6691,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),(R (R Z4314 u26 26) u90 90),(R Z7654 u92 92),(R (R Z482 u12 12) u26 26)⟩,⟨Z1381,(R Z5307 u120 120),Z1381,Z1381⟩,⟨Z2343,Z6128,Z2343,Z2343⟩,⟨Z3226,(R Z6826 u92 92),Z3226,Z3226⟩⟩,⟨⟨Z720,Z4646,Z7797,Z720⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5518 u26 26) u90 90) u120 120),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2526 113),Z6270,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3418,(R Z6971 u92 92),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3739,Z7134,(R u65 Z34 65)⟩,⟨Z978,(R (R (R Z4824 u26 26) u72 72) u90 90),Z978,Z978⟩,⟨Z1989,Z5843,Z1989,Z1989⟩,⟨(R u118 (R u102 Z2799 102) 118),Z6568,(R u118 (R u102 Z2799 102) 118),(R u118 (R u102 Z2799 102) 118)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4026 u72 72),Z7331,(R Z272 u38 38)⟩,⟨(R u24 Z1136 24),Z5168,(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2168,Z6031,Z2168,Z2168⟩,⟨(R u127 Z3063 127),Z6724,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4392 u26 26) u90 90),Z7691,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1468,(R (R Z5338 u26 26) u90 90),Z1468,Z1468⟩,⟨(R Z2370 u38 38),Z6155,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3253 127),Z6853,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4682 u120 120),Z7837,(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5560 u26 26) u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2544 49),Z6323,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3500,Z6994,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3774,Z7157,(R u65 Z66 65)⟩,⟨Z1012,(R (R Z4880 u72 72) u120 120),Z1012,Z1012⟩,⟨Z2029,Z5865,Z2029,Z2029⟩,⟨Z2912,Z6600,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z343 79),Z4144,Z7444,(R u79 Z343 79)⟩,⟨(R u24 Z1190 24),(R Z5191 u120 120),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2209,Z6059,Z2209,Z2209⟩,⟨(R u63 Z3128 63),Z6745,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4448,Z7729,(R u15 Z622 15)⟩,⟨Z1500,Z5399,Z1500,Z1500⟩,⟨(R u102 Z2392 102),Z6196,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u63 Z3270 63),Z6886,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4728 u120 120),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1813 u100 100),(R (R (R Z5584 u26 26) u90 90) u120 120),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2597 49),Z6439,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3560,Z7033,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3861,(R Z7227 u92 92),(R u65 Z117 65)⟩,⟨Z1058,(R (R Z4901 u72 72) u120 120),Z1058,Z1058⟩,⟨Z2095,Z5962,Z2095,Z2095⟩,⟨Z2965,Z6638,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4200 u26 26) u90 90),Z7617,(R u1 Z421 1)⟩,⟨Z1235,(R (R Z5231 u26 26) u90 90),Z1235,Z1235⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6087,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3200,Z6780,Z3200,Z3200⟩⟩,⟨⟨Z688,Z4522,Z7763,Z688⟩,⟨Z1535,(R (R Z5430 u26 26) u90 90),Z1535,Z1535⟩,⟨Z2478,Z6231,Z2478,Z2478⟩,⟨Z3326,Z6909,Z3326,Z3326⟩⟩,⟨⟨Z887,(R Z4776 u72 72),Z887,Z887⟩,⟨Z1885,Z5732,Z1885,Z1885⟩,⟨Z2665,Z6496,Z2665,Z2665⟩,⟨Z3641,Z7058,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3699,Z7118,(R u65 Z21 65)⟩,⟨Z965,(R Z4809 u72 72),Z965,Z965⟩,⟨(R u118 (R u102 Z1962 102) 118),(R Z5825 u120 120),(R u118 (R u102 Z1962 102) 118),(R u118 (R u102 Z1962 102) 118)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6543,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z3994 u26 26) u72 72) u90 90),Z7258,(R u65 Z226 65)⟩,⟨(R u118 Z1109 118),(R (R (R Z5112 u26 26) u90 90) u120 120),(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨Z2143,Z6007,Z2143,Z2143⟩,⟨Z3018,Z6700,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z486 76),Z4328,(R Z7663 u92 92),(R u76 Z486 76)⟩,⟨(R Z1392 u92 92),Z5316,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2348,Z6134,Z2348,Z2348⟩,⟨(R u63 Z3235 63),Z6833,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4653,Z7804,(R u15 Z727 15)⟩,⟨Z1606,(R (R (R Z5529 u26 26) u90 90) u120 120),Z1606,Z1606⟩,⟨(R u113 Z2530 113),Z6282,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3458,(R Z6975 u92 92),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3747,Z7139,(R u1 Z38 1)⟩,⟨(R u24 Z982 24),(R (R Z4846 u72 72) u120 120),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2004,Z5848,Z2004,Z2004⟩,⟨(R u63 Z2815 63),Z6575,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4034 u72 72),Z7355,(R u102 Z291 102)⟩,⟨(R Z1176 u88 88),Z5174,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2172,Z6036,Z2172,Z2172⟩,⟨Z3086,Z6730,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4404 u26 26) u90 90),Z7698,(R u79 Z557 79)⟩,⟨Z1478,Z5348,Z1478,Z1478⟩,⟨Z2378,Z6166,Z2378,Z2378⟩,⟨(R u127 Z3257 127),Z6859,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4696,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1712,(R (R Z5566 u26 26) u90 90),Z1712,Z1712⟩,⟨(R u49 Z2551 49),Z6338,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3517,Z7009,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3808,Z7167,(R u65 Z70 65)⟩,⟨(R Z1020 u92 92),(R Z4885 u72 72),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u36 Z2037 36),(R Z5870 u120 120),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u49 Z2929 49),Z6607,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u24 Z359 24),Z4164,Z7458,(R u24 Z359 24)⟩,⟨(R u24 Z1194 24),Z5197,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R u108 Z2217 108),Z6064,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3153 127),(R Z6752 u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4460 u120 120),Z7738,(R u79 Z646 79)⟩,⟨Z1508,Z5408,Z1508,Z1508⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6203,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3291 127),Z6892,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z794 79),(R Z4757 u72 72),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u36 Z1819 36),Z5638,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2622 113),(R Z6454 u92 92),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3589,(R Z7041 u92 92),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3873,(R Z7232 u92 92),(R u65 Z128 65)⟩,⟨Z1072,Z5072,Z1072,Z1072⟩,⟨Z2107,Z5968,Z2107,Z2107⟩,⟨(R Z2987 u26 26),Z6643,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z437 65),Z4228,(R Z7633 u92 92),(R u65 Z437 65)⟩,⟨Z1274,Z5261,Z1274,Z1274⟩,⟨(R u108 (R u76 Z2284 76) 108),Z6092,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3210,Z6785,Z3210,Z3210⟩⟩,⟨⟨Z692,(R Z4544 u120 120),Z7770,Z692⟩,⟨Z1542,(R Z5461 u120 120),Z1542,Z1542⟩,⟨(R u108 Z2493 108),Z6244,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3353,Z6914,Z3353,Z3353⟩⟩,⟨⟨Z903,(R (R Z4781 u72 72) u120 120),Z903,Z903⟩,⟨(R Z1896 u38 38),Z5736,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2682,Z6506,Z2682,Z2682⟩,⟨Z3651,Z7067,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3706,Z7122,(R u65 Z25 65)⟩,⟨Z970,(R (R (R Z4813 u26 26) u72 72) u90 90),Z970,Z970⟩,⟨(R u118 (R u102 Z1966 102) 118),Z5831,(R u118 (R u102 Z1966 102) 118),(R u118 (R u102 Z1966 102) 118)⟩,⟨(R u113 Z2744 113),Z6554,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4002 u72 72),Z7265,(R u65 Z237 65)⟩,⟨Z1119,Z5134,Z1119,Z1119⟩,⟨Z2153,Z6015,Z2153,Z2153⟩,⟨(R u127 Z3045 127),Z6714,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u76 Z498 76),Z4352,(R Z7670 u92 92),(R u76 Z498 76)⟩,⟨Z1403,(R (R Z5328 u26 26) u90 90),Z1403,Z1403⟩,⟨Z2354,Z6139,Z2354,Z2354⟩,⟨(R u63 Z3242 63),Z6841,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4658,Z7814,(R u15 Z735 15)⟩,⟨Z1629,(R (R Z5535 u26 26) u90 90),Z1629,Z1629⟩,⟨(R u113 Z2534 113),Z6292,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3467,(R Z6981 u92 92),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3759,Z7145,(R u1 Z42 1)⟩,⟨Z986,(R Z4855 u72 72),Z986,Z986⟩,⟨Z2015,(R Z5854 u120 120),Z2015,Z2015⟩,⟨(R u127 Z2846 127),Z6586,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z300,(R Z4044 u72 72),Z7382,Z300⟩,⟨Z1181,Z5179,Z1181,Z1181⟩,⟨(R u108 Z2176 108),Z6042,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u108 Z3100 108),(R Z6736 u92 92),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u76 Z602 76),(R (R Z4418 u26 26) u90 90),Z7709,(R u76 Z602 76)⟩,⟨Z1482,Z5367,Z1482,Z1482⟩,⟨(R u102 Z2383 102),Z6172,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3261 127),Z6866,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4710 u120 120),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1762 u100 100),(R (R Z5571 u26 26) u90 90),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2571 113),Z6411,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3525,Z7016,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3830,Z7177,(R u1 Z91 1)⟩,⟨Z1026,(R Z4890 u72 72),Z1026,Z1026⟩,⟨(R u36 Z2047 36),Z5903,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u113 Z2946 113),Z6618,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u24 Z369 24),Z4170,(R Z7577 u92 92),(R u24 Z369 24)⟩,⟨(R u24 Z1198 24),(R Z5219 u120 120),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u108 Z2224 108),Z6070,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3164 127),Z6756,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4492,Z7747,(R u79 Z657 79)⟩,⟨Z1515,Z5413,Z1515,Z1515⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6208,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3297 127),Z6897,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4764 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1825 36),Z5681,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2633 113),(R Z6463 u92 92),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3613,Z7045,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z141,Z3879,Z7238,Z141⟩,⟨(R u24 Z1077 24),Z5084,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2115,Z5990,Z2115,Z2115⟩,⟨(R Z2991 u26 26),Z6652,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u65 Z447 65),Z4256,(R Z7643 u92 92),(R u65 Z447 65)⟩,⟨(R Z1283 u90 90),Z5288,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2300,Z6104,Z2300,Z2300⟩,⟨Z3215,Z6790,Z3215,Z3215⟩⟩,⟨⟨Z703,Z4626,Z7779,Z703⟩,⟨(R Z1549 u90 90),(R Z5491 u120 120),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2509 49),Z6254,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3375,Z6935,Z3375,Z3375⟩⟩,⟨⟨(R Z914 u90 90),(R (R (R Z4785 u26 26) u72 72) u90 90),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u102 Z1901 102),(R Z5744 u120 120),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R (R Z2696 u100 100) u120 120),Z6519,(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩,⟨Z3658,Z7100,Z3658,Z3658⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3668,(R Z7109 u92 92),(R u1 Z8 1)⟩,⟨Z948,(R Z4793 u72 72),Z948,Z948⟩,⟨(R u118 (R u102 Z1953 102) 118),Z5817,(R u118 (R u102 Z1953 102) 118),(R u118 (R u102 Z1953 102) 118)⟩,⟨(R u49 Z2712 49),Z6535,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z194,Z3885,Z7244,Z194⟩,⟨Z1084,(R (R Z5103 u26 26) u90 90),Z1084,Z1084⟩,⟨Z2131,Z5996,Z2131,Z2131⟩,⟨Z3005,Z6671,Z3005,Z3005⟩⟩,⟨⟨Z459,Z4292,(R Z7651 u92 92),Z459⟩,⟨Z1343,Z5296,Z1343,Z1343⟩,⟨Z2327,Z6120,Z2327,Z2327⟩,⟨(R u118 Z3221 118),(R Z6822 u92 92),(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨Z716,Z4636,Z7791,Z716⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5507 u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2518 49),Z6264,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3412,Z6943,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3722,Z7130,(R u65 Z30 65)⟩,⟨(R u24 Z975 24),(R (R (R Z4821 u26 26) u72 72) u90 90),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u102 Z1972 102),Z5838,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u118 (R u102 Z2796 102) 118),Z6560,(R u118 (R u102 Z2796 102) 118),(R u118 (R u102 Z2796 102) 118)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4020 u72 72),Z7277,(R Z269 u38 38)⟩,⟨Z1129,Z5147,Z1129,Z1129⟩,⟨(R u108 Z2164 108),Z6026,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u127 Z3057 127),Z6721,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4372 u26 26) u90 90),(R Z7684 u92 92),(R u15 Z531 15)⟩,⟨(R (R Z1420 u12 12) u26 26),(R (R Z5335 u26 26) u90 90),(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨Z2364,Z6144,Z2364,Z2364⟩,⟨(R u127 Z3250 127),Z6849,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4674,Z7827,(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5540 u26 26) u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2540 113),Z6318,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3495,Z6988,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3764,Z7152,(R u65 Z63 65)⟩,⟨Z999,(R Z4877 u72 72),Z999,Z999⟩,⟨Z2025,(R Z5860 u120 120),Z2025,Z2025⟩,⟨(R Z2855 u120 120),Z6592,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u15 Z318 15),Z4138,Z7435,(R u15 Z318 15)⟩,⟨(R u24 Z1187 24),(R Z5187 u120 120),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2182,(R Z6055 u92 92),Z2182,Z2182⟩,⟨(R u108 Z3114 108),Z6741,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z618,Z4440,Z7720,Z618⟩,⟨Z1496,Z5393,Z1496,Z1496⟩,⟨(R u102 Z2389 102),Z6192,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3267 63),Z6880,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4722 u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1791,(R (R (R Z5581 u26 26) u90 90) u120 120),Z1791,Z1791⟩,⟨(R u113 Z2576 113),Z6424,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3555,Z7024,Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z113,Z3849,(R Z7215 u92 92),Z113⟩,⟨Z1052,(R (R Z4898 u72 72) u120 120),Z1052,Z1052⟩,⟨(R (R (R Z2081 u72 72) u100 100) u120 120),Z5956,(R (R (R Z2081 u72 72) u100 100) u120 120),(R (R (R Z2081 u72 72) u100 100) u120 120)⟩,⟨(R u113 Z2956 113),Z6630,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z411 1),Z4186,Z7604,(R u1 Z411 1)⟩,⟨(R u24 Z1203 24),(R (R Z5228 u26 26) u90 90),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u108 Z2271 108),Z6076,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3196,Z6763,Z3196,Z3196⟩⟩,⟨⟨Z671,(R Z4504 u120 120),Z7755,Z671⟩,⟨Z1529,(R (R Z5424 u26 26) u90 90),Z1529,Z1529⟩,⟨(R Z2475 u44 44),Z6222,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3320,Z6906,Z3320,Z3320⟩⟩,⟨⟨Z864,(R (R (R Z4770 u26 26) u72 72) u90 90),Z864,Z864⟩,⟨(R u36 Z1837 36),(R Z5705 u120 120),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2647,(R Z6492 u92 92),Z2647,Z2647⟩,⟨Z3635,Z7052,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3684,(R Z7114 u92 92),(R u1 Z18 1)⟩,⟨Z952,(R (R (R Z4799 u26 26) u72 72) u90 90),Z952,Z952⟩,⟨(R u118 (R u102 Z1958 102) 118),Z5822,(R u118 (R u102 Z1958 102) 118),(R u118 (R u102 Z1958 102) 118)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6540,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u1 Z213 1),(R Z3984 u72 72),Z7250,(R u1 Z213 1)⟩,⟨Z1093,(R (R Z5109 u26 26) u90 90),Z1093,Z1093⟩,⟨Z2136,Z6002,Z2136,Z2136⟩,⟨(R Z3015 u90 90),Z6692,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R (R Z4316 u26 26) u90 90),(R Z7657 u92 92),(R (R Z483 u12 12) u26 26)⟩,⟨(R Z1388 u92 92),(R Z5310 u120 120),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2344,Z6130,Z2344,Z2344⟩,⟨(R u63 Z3232 63),Z6829,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z721,Z4648,Z7799,Z721⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5520 u26 26) u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2527 113),Z6272,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3420,(R Z6972 u92 92),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z35,Z3742,Z7136,Z35⟩,⟨Z979,(R (R (R Z4825 u26 26) u72 72) u90 90),Z979,Z979⟩,⟨Z1999,(R Z5844 u120 120),Z1999,Z1999⟩,⟨(R (R u118 Z2801 118) u120 120),Z6571,(R (R u118 Z2801 118) u120 120),(R (R u118 Z2801 118) u120 120)⟩⟩,⟨⟨(R Z273 u38 38),(R Z4028 u72 72),(R Z7336 u92 92),(R Z273 u38 38)⟩,⟨Z1167,(R Z5169 u120 120),Z1167,Z1167⟩,⟨Z2169,Z6032,Z2169,Z2169⟩,⟨Z3071,Z6725,Z3071,Z3071⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4396 u26 26) u90 90),Z7693,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1470,(R (R Z5339 u26 26) u90 90),Z1470,Z1470⟩,⟨(R Z2373 u38 38),Z6156,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3254 127),Z6855,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4684 u120 120),Z7839,(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5561 u26 26) u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2545 49),Z6328,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3501,Z6998,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3793,Z7159,(R u65 Z67 65)⟩,⟨(R (R Z1017 u88 88) u92 92),(R Z4882 u72 72),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨Z2030,(R Z5867 u120 120),Z2030,Z2030⟩,⟨(R u49 Z2920 49),Z6602,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z344 79),Z4158,Z7446,(R u79 Z344 79)⟩,⟨(R u24 Z1191 24),Z5192,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R Z2210 u44 44),Z6060,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3140 63),Z6747,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z632 15),Z4450,Z7731,(R u15 Z632 15)⟩,⟨Z1502,(R Z5400 u120 120),Z1502,Z1502⟩,⟨(R u102 Z2394 102),Z6198,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3271 63),(R Z6889 u92 92),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4751 u72 72),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1814 u100 100),(R (R (R Z5585 u26 26) u90 90) u120 120),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2598 49),Z6440,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3561,Z7035,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3864,(R Z7229 u92 92),(R u65 Z118 65)⟩,⟨Z1063,(R (R Z4902 u72 72) u120 120),Z1063,Z1063⟩,⟨Z2096,Z5963,Z2096,Z2096⟩,⟨Z2966,Z6639,Z2966,Z2966⟩⟩,⟨⟨(R u1 Z424 1),Z4204,Z7622,(R u1 Z424 1)⟩,⟨(R Z1257 u26 26),(R (R (R Z5232 u26 26) u90 90) u120 120),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z6088,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R Z3201 u54 54),Z6782,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z689,Z4530,Z7765,Z689⟩,⟨Z1536,(R Z5451 u120 120),Z1536,Z1536⟩,⟨(R Z2479 u44 44),Z6232,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3327,Z6910,Z3327,Z3327⟩⟩,⟨⟨(R Z888 u26 26),(R Z4777 u72 72),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z1892 u38 38),Z5733,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u36 Z2666 36),Z6500,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3642,Z7060,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3701,Z7119,(R u65 Z22 65)⟩,⟨Z966,(R (R Z4810 u72 72) u120 120),Z966,Z966⟩,⟨(R u102 Z1963 102),Z5826,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u113 Z2738 113),Z6544,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z3996 u26 26) u72 72) u90 90),Z7259,(R u65 Z227 65)⟩,⟨Z1110,(R (R Z5113 u26 26) u90 90),Z1110,Z1110⟩,⟨Z2144,Z6008,Z2144,Z2144⟩,⟨(R u63 Z3024 63),Z6707,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u76 Z489 76),Z4340,(R Z7666 u92 92),(R u76 Z489 76)⟩,⟨Z1393,(R Z5324 u120 120),Z1393,Z1393⟩,⟨Z2349,Z6135,Z2349,Z2349⟩,⟨(R u63 Z3238 63),Z6835,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4654,Z7805,(R u15 Z730 15)⟩,⟨(R u24 Z1617 24),(R (R Z5530 u26 26) u90 90),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2531 113),Z6284,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3460,(R Z6976 u92 92),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3749,Z7141,(R u1 Z39 1)⟩,⟨(R u24 Z983 24),(R Z4848 u72 72),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2007,Z5849,Z2007,Z2007⟩,⟨(R u63 Z2820 63),Z6576,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4036 u72 72),Z7356,(R u102 Z292 102)⟩,⟨(R Z1177 u88 88),(R Z5175 u120 120),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2173 108),Z6038,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R Z3092 u44 44),Z6731,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4408 u26 26) u90 90),Z7701,(R u76 Z593 76)⟩,⟨Z1479,(R Z5349 u120 120),Z1479,Z1479⟩,⟨(R u102 Z2379 102),Z6167,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u127 Z3258 127),Z6862,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4698 u120 120),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1737 u38 38),(R (R Z5567 u26 26) u90 90),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6339,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3519,Z7010,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3823,Z7169,(R u65 Z71 65)⟩,⟨(R (R Z1021 u88 88) u92 92),(R (R Z4886 u72 72) u120 120),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2038,Z5871,Z2038,Z2038⟩,⟨(R u49 Z2932 49),Z6608,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u24 Z365 24),Z4166,Z7470,(R u24 Z365 24)⟩,⟨(R u24 Z1195 24),(R Z5205 u120 120),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R u108 Z2218 108),Z6066,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3154 127),Z6753,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4482,Z7740,(R u79 Z647 79)⟩,⟨Z1509,Z5410,Z1509,Z1509⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6204,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3293 127),Z6893,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4760 u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z1821 36),Z5643,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2623 113),(R Z6455 u92 92),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3595,Z7042,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3874,(R Z7234 u92 92),(R u65 Z129 65)⟩,⟨Z1074,(R (R Z5074 u26 26) u90 90),Z1074,Z1074⟩,⟨Z2108,Z5970,Z2108,Z2108⟩,⟨(R Z2988 u26 26),Z6644,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u65 Z440 65),Z4232,(R Z7634 u92 92),(R u65 Z440 65)⟩,⟨Z1277,Z5262,Z1277,Z1277⟩,⟨(R u108 (R u76 Z2287 76) 108),Z6099,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R u118 Z3211 118),Z6786,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨Z694,Z4548,Z7775,Z694⟩,⟨Z1546,Z5462,Z1546,Z1546⟩,⟨(R u108 Z2497 108),(R Z6246 u92 92),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3357,Z6916,Z3357,Z3357⟩⟩,⟨⟨(R Z911 u90 90),(R Z4782 u72 72),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1897,Z5738,Z1897,Z1897⟩,⟨Z2688,Z6507,Z2688,Z2688⟩,⟨Z3652,(R Z7070 u92 92),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3716,Z7124,(R u65 Z26 65)⟩,⟨(R u24 Z971 24),(R (R (R Z4814 u26 26) u72 72) u90 90),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u118 (R u102 Z1967 102) 118),(R Z5832 u120 120),(R u118 (R u102 Z1967 102) 118),(R u118 (R u102 Z1967 102) 118)⟩,⟨(R u113 Z2745 113),Z6555,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4004 u72 72),Z7269,(R u65 Z239 65)⟩,⟨(R u118 Z1120 118),Z5137,(R u118 Z1120 118),(R u118 Z1120 118)⟩,⟨Z2154,Z6016,Z2154,Z2154⟩,⟨(R u127 Z3049 127),Z6716,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u76 Z500 76),Z4356,(R Z7672 u92 92),(R u76 Z500 76)⟩,⟨Z1412,(R (R Z5329 u26 26) u90 90),Z1412,Z1412⟩,⟨Z2355,Z6140,Z2355,Z2355⟩,⟨(R u63 Z3244 63),Z6842,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z739 15),Z4660,Z7816,(R u15 Z739 15)⟩,⟨(R (R Z1653 u88 88) u92 92),(R (R Z5536 u26 26) u90 90),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u113 Z2535 113),Z6306,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3488,Z6982,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3760,Z7146,(R u1 Z43 1)⟩,⟨(R u24 Z987 24),(R (R Z4856 u72 72) u120 120),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2016,Z5855,Z2016,Z2016⟩,⟨(R u127 Z2847 127),Z6587,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4046 u72 72),Z7387,(R u15 Z305 15)⟩,⟨(R u24 Z1183 24),Z5183,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R u108 Z2177 108),Z6043,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u108 Z3105 108),Z6737,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R (R Z4420 u26 26) u90 90),Z7712,(R u108 (R u76 Z604 76) 108)⟩,⟨Z1490,Z5369,Z1490,Z1490⟩,⟨Z2384,Z6174,Z2384,Z2384⟩,⟨(R u127 Z3263 127),Z6868,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4712 u120 120),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1765,(R (R Z5572 u26 26) u90 90),Z1765,Z1765⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6412,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3545,Z7018,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3831,Z7181,(R u1 Z92 1)⟩,⟨Z1043,(R (R Z4891 u72 72) u120 120),Z1043,Z1043⟩,⟨(R u36 Z2048 36),(R Z5907 u92 92),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u113 Z2947 113),Z6619,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u24 Z370 24),Z4172,Z7587,(R u24 Z370 24)⟩,⟨(R u24 Z1199 24),Z5220,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2229,Z6071,Z2229,Z2229⟩,⟨(R u127 Z3165 127),Z6757,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4494,Z7748,(R u79 Z658 79)⟩,⟨Z1516,Z5414,Z1516,Z1516⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6212,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3300 127),Z6898,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z4765 u72 72) u120 120),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u36 Z1828 36),Z5689,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2634 113),(R Z6467 u92 92),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3618,Z7046,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3880,Z7239,(R Z162 u12 12)⟩,⟨(R u24 Z1078 24),Z5087,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2116,Z5991,Z2116,Z2116⟩,⟨Z2992,Z6659,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4260 u26 26) u90 90),(R Z7645 u92 92),(R u65 Z449 65)⟩,⟨(R Z1285 u90 90),(R Z5289 u120 120),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2301,Z6106,Z2301,Z2301⟩,⟨Z3216,Z6817,Z3216,Z3216⟩⟩,⟨⟨Z704,Z4628,Z7781,Z704⟩,⟨Z1550,Z5495,Z1550,Z1550⟩,⟨(R u49 Z2510 49),Z6255,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3376,Z6936,Z3376,Z3376⟩⟩,⟨⟨(R Z915 u90 90),(R Z4786 u72 72),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u102 Z1906 102),(R Z5747 u120 120),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2697 u100 100),Z6522,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3661,Z7101,Z3661,Z3661⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30868 ok30868)
