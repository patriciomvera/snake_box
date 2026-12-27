import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s31150 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293523) (lf 91262015406092) (lf 57349)) (node (lf 16040452263) (lf 1135020368882270286) (lf 9003056058540317540434) (lf 16040452263)) (node (lf 64327672045651) (lf 8265006135112823734324) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846315699) (lf 115461539381260) (lf 16846315699) (lf 16846315699))) (node (node (lf 2885787659) (lf 3539327) (lf 972875381952888852) (lf 2885787659)) (node (lf 93696104730989123407757334) (lf 9297996761853464100880) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003407855771) (lf 9298140900131284402234) (lf 138003407855771) (lf 138003407855771)) (node (lf 141303956185273) (lf 1099000915765919782) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12416376969) (lf 107215269134376) (lf 990883183661121574) (lf 12416376969)) (node (lf 516143) (lf 7084387479601361141788) (lf 516143) (lf 516143)) (node (lf 9445746397716005191840) (lf 138553498501216) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 1958079) (lf 909834889686761540) (lf 1958079) (lf 1958079))) (node (node (lf 1564815) (lf 927843788759089210) (lf 7969903268128231079992) (lf 1564815)) (node (lf 8634058123378647646346) (lf 1008906378532012072) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 136905372803303) (lf 12818571284) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162407) (lf 1044957723861254236) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1204363) (lf 3440987) (lf 1098969576328445964) (lf 1204363)) (node (lf 11289668611578937106450) (lf 1080983768276009050) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 1761367) (lf 927840484922605620) (lf 1761367) (lf 1761367)) (node (lf 9298276040563618513076) (lf 105015306240020) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5301985295) (lf 878307490117713936) (lf 118753161871380) (lf 5301985295)) (node (lf 66524279136309) (lf 918813494458548240) (lf 66524279136309) (lf 66524279136309)) (node (lf 51133398229021) (lf 927847081992372288) (lf 51133398229021) (lf 51133398229021)) (node (lf 16980599019) (lf 122607492366386) (lf 16980599019) (lf 16980599019))) (node (node (lf 3959660571) (lf 11678277678) (lf 97860561813546) (lf 3959660571)) (node (lf 565315) (lf 112160655638556) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 8043744298613848326220) (lf 1990887) (lf 1990887)) (node (lf 17249050817) (lf 1098986069003329604) (lf 17249050817) (lf 17249050817))) (node (node (lf 12953329809) (lf 918841539252813888) (lf 990899676335603772) (lf 12953329809)) (node (lf 14832738501) (lf 14362001448) (lf 14832738501) (lf 14832738501)) (node (lf 16980517099) (lf 1004393985495842824) (lf 16980517099) (lf 16980517099)) (node (lf 3277107) (lf 909801896485748744) (lf 3277107) (lf 3277107)))) (node (node (node (lf 565253) (lf 3342691) (lf 134148203708428) (lf 565253)) (node (lf 1482805) (lf 6862891436130552741904) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061472918) (lf 112162400469046) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577880247) (lf 118753631862804) (lf 16577880247) (lf 16577880247))) (node (node (lf 87970662170760) (lf 1135014318145765392) (lf 990907372917112852) (lf 87970662170760)) (node (lf 16711688377) (lf 9298122862643030704144) (lf 16711688377) (lf 16711688377)) (node (lf 139103322218715) (lf 113263388508236) (lf 139103322218715) (lf 139103322218715)) (node (lf 14020102025498824769596) (lf 122607895019576) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 51129237020685) (lf 918833290969448500) (lf 909824986230259762) (lf 51129237020685)) (node (lf 112163408068740) (lf 7896134290838605381660) (lf 112163408068740) (lf 112163408068740)) (node (lf 827461) (lf 8855446074954330406990) (lf 827461) (lf 827461)) (node (lf 3350935) (lf 1099000917913403462) (lf 3350935) (lf 3350935))) (node (node (lf 30239724199943) (lf 14362894422) (lf 1099005860212703292) (lf 30239724199943)) (node (lf 8781650092016033906830) (lf 131948912214056) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449960495) (lf 1004418174752014344) (lf 7449960495) (lf 7449960495)) (node (lf 3440961) (lf 7231952413996934955016) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11208417415) (lf 3424633) (lf 801731996492808212) (lf 11208417415)) (node (lf 12349513906) (lf 6862999522521609830416) (lf 12349513906) (lf 12349513906)) (node (lf 1794139) (lf 8855301948771138011194) (lf 1794139) (lf 1794139)) (node (lf 113643491687329514818043960) (lf 105014501015590) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10182981059645553156114) (lf 107212853379100) (lf 801731997163995174) (lf 10182981059645553156114)) (node (lf 35738222026781) (lf 1134992876326158364) (lf 35738222026781) (lf 35738222026781)) (node (lf 794719) (lf 14630469716) (lf 794719) (lf 794719)) (node (lf 974943) (lf 108864469516348) (lf 974943) (lf 974943))) (node (node (lf 221199) (lf 927848737836482614) (lf 9002983983354093436978) (lf 221199)) (node (lf 58829174317131) (lf 9298239962830412316700) (lf 58829174317131) (lf 58829174317131)) (node (lf 15638257831) (lf 1117024657037197396) (lf 15638257831) (lf 15638257831)) (node (lf 3293461) (lf 990907373118521426) (lf 3293461) (lf 3293461))) (node (node (lf 7046897705) (lf 981896879892283468) (lf 9002983993249698086980) (lf 7046897705)) (node (lf 102158438020456222141603906) (lf 918829987132964910) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175194345) (lf 6375686156) (lf 16175194345) (lf 16175194345)) (node (lf 3342663) (lf 7969876220142187741192) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 155655) (lf 3408215) (lf 111055640625164) (lf 155655)) (node (lf 1581231) (lf 123156241842260) (lf 9003056064037875679324) (lf 1581231)) (node (lf 64327135158293) (lf 113261777895476) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727597867093) (lf 122610042732556) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13624369291) (lf 112161125400643) (lf 882806686598234132) (lf 13624369291)) (node (lf 101717107859607) (lf 9150449830861283524624) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029675162) (lf 112163071557696) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445854497302812360888) (lf 107764957872170) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14563942537) (lf 113260637044776) (lf 7748515307749944885286) (lf 14563942537)) (node (lf 1564847) (lf 8855274910680699322396) (lf 1564847) (lf 1564847)) (node (lf 876645) (lf 927853679062138956) (lf 876645) (lf 876645)) (node (lf 8658067569) (lf 945863680263340100) (lf 8658067569) (lf 8658067569))) (node (node (lf 4362346525) (lf 981886984287633466) (lf 8117513249515194957880) (lf 4362346525)) (node (lf 6241755211) (lf 918836583665713192) (lf 6241755211) (lf 6241755211)) (node (lf 131957033582820) (lf 12818571324) (lf 131957033582820) (lf 131957033582820)) (node (lf 3162411) (lf 1099005860212703327) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597587) (lf 3244381) (lf 882806686598234124) (lf 1597587)) (node (lf 102816619602099) (lf 1080987066810892384) (lf 102816619602099) (lf 102816619602099)) (node (lf 103367511432038939215151126) (lf 981883680853753908) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1135043461982748852) (lf 12818284564) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 13892722831) (lf 918841536031588368) (lf 891820483057057812) (lf 13892722831)) (node (lf 35737953542185) (lf 927820693713305616) (lf 35737953542185) (lf 35737953542185)) (node (lf 53332555767837) (lf 963875879145603136) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846315707) (lf 891817741525762098) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537361547) (lf 107214061338670) (lf 111055640952874) (lf 10537361547)) (node (lf 1614019) (lf 119857237147676) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 8265123241897275113548) (lf 1925315) (lf 1925315)) (node (lf 17248952545) (lf 1004413780866187334) (lf 17248952545) (lf 17248952545))) (node (node (lf 1466531) (lf 981890282822516800) (lf 972888576092618812) (lf 1466531)) (node (lf 7449731147) (lf 16643981352) (lf 7449731147) (lf 7449731147)) (node (lf 16980517093) (lf 105012487749640) (lf 16980517093) (lf 16980517093)) (node (lf 3424567) (lf 1098953083653881864) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1006706695) (lf 3342697) (lf 990899676335603724) (lf 1006706695)) (node (lf 33538661834773) (lf 8855139796094808195088) (lf 33538661834773) (lf 33538661834773)) (node (lf 66526426882133) (lf 136351656640566) (lf 66526426882133) (lf 66526426882133)) (node (lf 9150697582724241866934) (lf 122610311200788) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5570256915) (lf 810737553593761820) (lf 1044953867785797652) (lf 5570256915)) (node (lf 33539064422427) (lf 9150666003643397701648) (lf 33539064422427) (lf 33539064422427)) (node (lf 139103053766813) (lf 123158993305676) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249050869) (lf 1004411580903374904) (lf 17249050869) (lf 17249050869))) (node (node (lf 85837127663781805736280076) (lf 981883685752750132) (lf 1098976173398392882) (lf 85837127663781805736280076)) (node (lf 12027736550504854511682) (lf 981870486714220572) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 2007269) (lf 9298239990318203011150) (lf 2007269) (lf 2007269)) (node (lf 3293449) (lf 972888576562495562) (lf 3293449) (lf 3293449))) (node (node (lf 127005875364007) (lf 16107462768) (lf 9002902928456405270596) (lf 127005875364007)) (node (lf 7584096335) (lf 1008926169741606952) (lf 7584096335) (lf 7584096335)) (node (lf 16175194319) (lf 990866691188293640) (lf 16175194319) (lf 16175194319)) (node (lf 3547567) (lf 7969822176946659196936) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122313) (lf 3219847) (lf 945847186716147732) (lf 1122313)) (node (lf 16376045746) (lf 7600869285471334072336) (lf 16376045746) (lf 16376045746)) (node (lf 104575551798932480008470554) (lf 113262180548666) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 136905775554777) (lf 1004410480183771174) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1237015) (lf 981891931620196380) (lf 8560090982201348735014) (lf 1237015)) (node (lf 68723570860061) (lf 6862999529118679597084) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843423) (lf 16912449620) (lf 1843423) (lf 1843423)) (node (lf 2105591) (lf 115461539381308) (lf 2105591) (lf 2105591))) (node (node (lf 1319067) (lf 981891933365026870) (lf 972878680487854136) (lf 1319067)) (node (lf 58829174300683) (lf 819754091852234792) (lf 58829174300683) (lf 58829174300683)) (node (lf 16577781927) (lf 9150566962934502342742) (lf 16577781927) (lf 16577781927)) (node (lf 3490077) (lf 1044957723190165586) (lf 3490077) (lf 3490077))) (node (node (lf 32438747488267) (lf 1080976071694614604) (lf 7748542346939895201862) (lf 32438747488267)) (node (lf 102158438020456222074355730) (lf 7084369478396991160372) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1990771) (lf 122607894986764) (lf 1990771) (lf 1990771)) (node (lf 3260747) (lf 7969885227341442498568) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1138821) (lf 3178841) (lf 801731996492808204) (lf 1138821)) (node (lf 1581201) (lf 138549404860500) (lf 1581201) (lf 1581201)) (node (lf 64327403610181) (lf 123157382692916) (lf 64327403610181) (lf 64327403610181)) (node (lf 112434528969722038816768052) (lf 127556167467020) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 81000833945388945089052676) (lf 107212047712272) (lf 972878680487821332) (lf 81000833945388945089052676)) (node (lf 135801968418983) (lf 9664364560) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555817045) (lf 119859653066816) (lf 53332555817045) (lf 53332555817045)) (node (lf 9445854496202495295672) (lf 115461539381290) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 118757994446984) (lf 119857706909736) (lf 9002893904764476096550) (lf 118757994446984)) (node (lf 11806492703664705601592) (lf 7600923335263932383260) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 942187) (lf 9150512914241415659596) (lf 942187) (lf 942187)) (node (lf 8658034785) (lf 1004421477313478724) (lf 8658034785) (lf 8658034785))) (node (node (lf 6510092321) (lf 1080966176089964602) (lf 9002983986652628320312) (lf 6510092321)) (node (lf 51132458688525) (lf 12885426216) (lf 51132458688525) (lf 51132458688525)) (node (lf 7449960523) (lf 127556167467103) (lf 7449960523) (lf 7449960523)) (node (lf 3309867) (lf 828737101985054728) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1409359877) (lf 3408225) (lf 990893079265738764) (lf 1409359877)) (node (lf 102816619585683) (lf 1135030262339436640) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804250415303) (lf 8265123228703135580212) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986896951) (lf 122608700391444) (lf 7986896951) (lf 7986896951))) (node (node (lf 13892706439) (lf 981874338628845584) (lf 990899676335603732) (lf 13892706439)) (node (lf 11511308765289750364200) (lf 8855364976076177129488) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 68725718556749) (lf 1116998268757901376) (lf 68725718556749) (lf 68725718556749)) (node (lf 2072701) (lf 1004418177570586674) (lf 2072701) (lf 2072701))) (node (node (lf 14698111123) (lf 1080971124630487086) (lf 990910671452045354) (lf 14698111123)) (node (lf 1613893) (lf 138548935098396) (lf 1613893) (lf 1613893)) (node (lf 1597603) (lf 963883575726997582) (lf 1597603) (lf 1597603)) (node (lf 3162371) (lf 990900782491205702) (lf 3162371) (lf 3162371))) (node (node (lf 160532187643908) (lf 1116998271643877440) (lf 972892974139195452) (lf 160532187643908)) (node (lf 131405532717255) (lf 1008918473160097832) (lf 131405532717255) (lf 131405532717255)) (node (lf 1974477) (lf 882780300131205128) (lf 1974477) (lf 1974477)) (node (lf 3211577) (lf 8117315064743311228936) (lf 3211577) (lf 3211577)))) (node (node (node (lf 4764917767) (lf 3457393) (lf 972888576092618764) (lf 4764917767)) (node (lf 4094107701) (lf 864770297587630096) (lf 4094107701) (lf 4094107701)) (node (lf 1549291054346977364) (lf 981884780365381686) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 70926621122665) (lf 134148203995156) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12013756563) (lf 837759151358033948) (lf 1099005860212703252) (lf 12013756563)) (node (lf 94905178124558541550665754) (lf 837755296490520604) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053652125) (lf 13825114190) (lf 139103053652125) (lf 139103053652125)) (node (lf 1153060609606975708) (lf 1004423675531460664) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 120957017759898) (lf 1135006073083625524) (lf 7969885250431186681906) (lf 120957017759898)) (node (lf 118211393151111) (lf 1134992876326518812) (lf 118211393151111) (lf 118211393151111)) (node (lf 7986815079) (lf 1080981565829988436) (lf 7986815079) (lf 7986815079)) (node (lf 3244301) (lf 1004423676739420234) (lf 3244301) (lf 3244301))) (node (node (lf 1035927981061849222) (lf 16912769148) (lf 8560199085085080240196) (lf 1035927981061849222)) (node (lf 6510190609) (lf 98967723868206) (lf 6510190609) (lf 6510190609)) (node (lf 16040911055) (lf 1098953083654496264) (lf 16040911055) (lf 16040911055)) (node (lf 3260741) (lf 882780298319200264) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1188972292462395396) (lf 3441021) (lf 1098969576328445972) (lf 1188972292462395396)) (node (lf 31339772796951) (lf 9297969740255699828752) (lf 31339772796951) (lf 31339772796951)) (node (lf 121510733439179) (lf 136351925076026) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905775325369) (lf 1004418176765280294) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1237139) (lf 1080971123422527516) (lf 7969822193439333613606) (lf 1237139)) (node (lf 68723570810909) (lf 810733700471226396) (lf 68723570810909) (lf 68723570810909)) (node (lf 1843297) (lf 136353804124246) (lf 1843297) (lf 1843297)) (node (lf 2056439) (lf 122610042732604) (lf 2056439) (lf 2056439))) (node (node (lf 1826977) (lf 1080971125167358006) (lf 7453367412465659838520) (lf 1826977)) (node (lf 99740291233316286277107722) (lf 918833285130780712) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 62129454243881) (lf 9150666042126304673878) (lf 62129454243881) (lf 62129454243881)) (node (lf 3490079) (lf 1099000918718709842) (lf 3490079) (lf 3490079))) (node (node (lf 1342130966965346314) (lf 113262784577614) (lf 8117513259410799607882) (lf 1342130966965346314)) (node (lf 1089988771729391762) (lf 102266661453876) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7718199347) (lf 107758515421196) (lf 7718199347) (lf 7718199347)) (node (lf 3211601) (lf 8117513223126915891208) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1138823) (lf 3293529) (lf 909818389160312844) (lf 1138823)) (node (lf 131954281660560) (lf 1080981571400237142) (lf 131954281660560) (lf 131954281660560)) (node (lf 51132995510293) (lf 918833285667848244) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104933028069) (lf 134148203995148) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3154255887) (lf 878301992559493136) (lf 107756703416340) (lf 3154255887)) (node (lf 9076653868811560468630) (lf 131951059927056) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398294605) (lf 138551351017536) (lf 51133398294605) (lf 51133398294605)) (node (lf 8389615675) (lf 127556167467050) (lf 8389615675) (lf 8389615675))) (node (node (lf 118759605141640) (lf 131952334995496) (lf 8560262118987189125158) (lf 118759605141640)) (node (lf 12953526433) (lf 8265006121918684200988) (lf 12953526433) (lf 12953526433)) (node (lf 1990885) (lf 1008918473160163404) (lf 1990885) (lf 1990885)) (node (lf 8657838145) (lf 1044942878508122180) (lf 8657838145) (lf 8657838145))) (node (node (lf 15100813469) (lf 1135014320964337722) (lf 891820483057057852) (lf 15100813469)) (node (lf 51132458639373) (lf 1135012667535654952) (lf 51132458639373) (lf 51132458639373)) (node (lf 2056427) (lf 105012487421960) (lf 2056427) (lf 2056427)) (node (lf 3506479) (lf 1044909887320064008) (lf 3506479) (lf 3506479)))) (node (node (node (lf 106501) (lf 3539297) (lf 108856349261836) (lf 106501)) (node (lf 8929061901273753084066) (lf 1135039058432458864) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 118211661586583) (lf 9298239976024551850036) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130791) (lf 111057050353684) (lf 16712130791) (lf 16712130791))) (node (node (lf 1140973581) (lf 1080953530431176720) (lf 945866977925742612) (lf 1140973581)) (node (lf 136902151184567) (lf 1008885487811330064) (lf 136902151184567) (lf 136902151184567)) (node (lf 105181121531399715726983244) (lf 9298122889031309770816) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 14020102025499227619388) (lf 1044940128856637490) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 8043618171440365453450) (lf 878304193998700596) (lf 7969822200036403380274) (lf 8043618171440365453450)) (node (lf 11953940561512599404548) (lf 8855355975473992138780) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7047258181) (lf 1135020364117213262) (lf 7047258181) (lf 7047258181)) (node (lf 3227907) (lf 1044957722384859206) (lf 3227907) (lf 3227907))) (node (node (lf 160535408967684) (lf 13825761358) (lf 1044953867785797692) (lf 160535408967684)) (node (lf 1071978770998051014) (lf 1080977167783411752) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1135039063198040268) (lf 909832137216704520) (lf 1135039063198040268) (lf 1135039063198040268)) (node (lf 3277117) (lf 7231925392399170682888) (lf 3277117) (lf 3277117)))) (node (node (node (lf 11208302727) (lf 3277173) (lf 1098993765584617484) (lf 11208302727)) (node (lf 7852236853) (lf 1080943082922639376) (lf 7852236853) (lf 7852236853)) (node (lf 15101272279) (lf 105565599039546) (lf 15101272279) (lf 15101272279)) (node (lf 70926621024345) (lf 801731999512805414) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 29139004465171) (lf 918823944650850332) (lf 909818389160345638) (lf 29139004465171)) (node (lf 137451705688242) (lf 85767544438812) (lf 137451705688242) (lf 137451705688242)) (node (lf 9298167940976811278492) (lf 131955220676686) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 1007735) (lf 1098979471933562936) (lf 1007735) (lf 1007735))) (node (node (lf 270363) (lf 12215148598) (lf 9002920932959310135346) (lf 270363)) (node (lf 1035945575395639430) (lf 8855419025868775440412) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6912794663) (lf 1135026961187029076) (lf 6912794663) (lf 6912794663)) (node (lf 3457297) (lf 1098989367538212938) (lf 3457297) (lf 3457297))) (node (node (lf 7046766631) (lf 112161125466188) (lf 8560235113882099269700) (lf 7046766631)) (node (lf 1513262256589733904) (lf 11677630510) (lf 1513262256589733904) (lf 1513262256589733904)) (node (lf 1974385) (lf 14965440524) (lf 1974385) (lf 1974385)) (node (lf 3211591) (lf 1044909887320457224) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9731907717) (lf 3383707) (lf 134148203560980) (lf 9731907717)) (node (lf 65424633258007) (lf 9150404794865009737744) (lf 65424633258007) (lf 65424633258007)) (node (lf 121510733373595) (lf 1008908577555513402) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905641238745) (lf 1004423674323501094) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12282159251) (lf 100066497314856) (lf 891803990382575654) (lf 12282159251)) (node (lf 1564735) (lf 7084369465202851627036) (lf 1564735) (lf 1564735)) (node (lf 123709890961569) (lf 136354072559706) (lf 123709890961569) (lf 123709890961569)) (node (lf 2023663) (lf 134155384815676) (lf 2023663) (lf 2023663))) (node (node (lf 1826971) (lf 12483584058) (lf 8560172056890246201400) (lf 1826971)) (node (lf 129207314800843) (lf 1080962874132037672) (lf 129207314800843) (lf 129207314800843)) (node (lf 13282196226605860044900) (lf 9298240000213807661152) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3227941) (lf 1044957723592818776) (lf 3227941) (lf 3227941))) (node (node (lf 11142328850567594852390) (lf 1008919579315667022) (lf 8560262143176444936274) (lf 11142328850567594852390)) (node (lf 48933972369477) (lf 9297996781644673400884) (lf 48933972369477) (lf 48933972369477)) (node (lf 16443662515) (lf 122608834625548) (lf 16443662515) (lf 16443662515)) (node (lf 3162451) (lf 8560262102494514708488) (lf 3162451) (lf 3162451)))))) (node (node (node (node (node (lf 90117) (lf 3342675) (lf 101158828015628) (lf 90117)) (node (lf 16040452239) (lf 117660831105108) (lf 8560280160873489334360) (lf 16040452239)) (node (lf 51132995624981) (lf 8855301945472603127860) (lf 51132995624981) (lf 51132995624981)) (node (lf 16309182643) (lf 115455096930316) (lf 16309182643) (lf 16309182643))) (node (node (lf 5033271307) (lf 10939293736) (lf 1044932977064558612) (lf 5033271307)) (node (lf 101717107957927) (lf 105562780467216) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003407790235) (lf 9298167921729048674362) (lf 138003407790235) (lf 138003407790235)) (node (lf 141303956054201) (lf 105015306240042) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14563860617) (lf 1335336) (lf 1044926379994873894) (lf 14563860617)) (node (lf 1581247) (lf 102265050841116) (lf 1581247) (lf 1581247)) (node (lf 1153045214564941984) (lf 136355548954736) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9445859000902036996286) (lf 909834883244310596) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1826959) (lf 927848738104918074) (lf 8117477220718175928376) (lf 1826959)) (node (lf 8634058124478159274122) (lf 1116992771199516712) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136905372803301) (lf 122606687084582) (lf 136905372803301) (lf 136905372803301)) (node (lf 3211559) (lf 1098999263142862940) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335435) (lf 3473755) (lf 97860561813516) (lf 1335435)) (node (lf 11289920815357227335731) (lf 1080983770423492698) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 48934106587207) (lf 8043708256622689763380) (lf 48934106587207) (lf 48934106587207)) (node (lf 1135043461982863540) (lf 122607492284436) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 9731956875) (lf 10939924496) (lf 120952453562388) (lf 9731956875)) (node (lf 35737953558569) (lf 8265060158517142978576) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725718605853) (lf 7896134310629814681664) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599003) (lf 882810542271004722) (lf 16980599003) (lf 16980599003))) (node (node (lf 6107144219) (lf 13087653934) (lf 972878680487821354) (lf 6107144219)) (node (lf 581699) (lf 113260167282716) (lf 581699) (lf 581699)) (node (lf 1892547) (lf 8265105227498765598796) (lf 1892547) (lf 1892547)) (node (lf 17249018097) (lf 1099000917779185732) (lf 17249018097) (lf 17249018097))) (node (node (lf 15100813457) (lf 927847087293972544) (lf 1044942872669356092) (lf 15100813457)) (node (lf 120960038027460) (lf 14630469672) (lf 120960038027460) (lf 120960038027460)) (node (lf 1974507) (lf 105012487602184) (lf 1974507) (lf 1974507)) (node (lf 3309875) (lf 945830694041583624) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13221568645) (lf 3178857) (lf 909834881834975244) (lf 13221568645)) (node (lf 3825639475) (lf 7084252365015470014480) (lf 3825639475) (lf 3825639475)) (node (lf 9076798001593970114710) (lf 12214501430) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781975) (lf 122610042732564) (lf 16577781975) (lf 16577781975))) (node (node (lf 1204243) (lf 89620666974236) (lf 1044950569250865172) (lf 1204243)) (node (lf 1116998273120780468) (lf 8855446040869469945872) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 123709890977949) (lf 13690896460) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980599029) (lf 882810542673657912) (lf 16980599029) (lf 16980599029))) (node (node (lf 51131384569877) (lf 918841538447507508) (lf 972875381952970802) (lf 51131384569877)) (node (lf 125357547602052) (lf 8855364982673246896156) (lf 125357547602052) (lf 125357547602052)) (node (lf 1908965) (lf 9150593980134220103758) (lf 1908965) (lf 1908965)) (node (lf 3178761) (lf 945866985240674378) (lf 3178761) (lf 3178761))) (node (node (lf 10847144907794660253702) (lf 14631329882) (lf 7748524331441874059332) (lf 10847144907794660253702)) (node (lf 6510207053) (lf 136347495596072) (lf 6510207053) (lf 6510207053)) (node (lf 7449731119) (lf 972882532000006152) (lf 7449731119) (lf 7449731119)) (node (lf 3473729) (lf 7305739390291907379208) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13355901063) (lf 3449251) (lf 828753594659684372) (lf 13355901063)) (node (lf 134152768102578) (lf 7084360451406527102992) (lf 134152768102578) (lf 134152768102578)) (node (lf 51133398278219) (lf 9150449853951027707962) (lf 51133398278219) (lf 51133398278219)) (node (lf 113643749955258445145505848) (lf 122606687060006) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10182981059645083369476) (lf 963859940924637212) (lf 7231925408891845099558) (lf 10182981059645083369476)) (node (lf 68723839311931) (lf 7600842270470639566876) (lf 68723839311931) (lf 68723839311931)) (node (lf 778331) (lf 15033172052) (lf 778331) (lf 778331)) (node (lf 909407) (lf 108858027065404) (lf 909407) (lf 909407))) (node (node (lf 778267) (lf 107214598209590) (lf 9003001997752602951730) (lf 778267)) (node (lf 58829979623499) (lf 9298275991627431346204) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040911047) (lf 1135039055815114836) (lf 16040911047) (lf 16040911047)) (node (lf 3326229) (lf 1004423677276291154) (lf 3326229) (lf 3326229))) (node (node (lf 7046766601) (lf 981896882039767116) (lf 8560280149878373056580) (lf 7046766601)) (node (lf 102157552558725185994768402) (lf 9298086850338686091310) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 17248952553) (lf 105015306240012) (lf 17248952553) (lf 17248952553)) (node (lf 3162443) (lf 8117450172732132589576) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 155659) (lf 3424599) (lf 115454224007180) (lf 155659)) (node (lf 1433745) (lf 123158389325908) (lf 1433745) (lf 1433745)) (node (lf 51133264076869) (lf 12080283700) (lf 51133264076869) (lf 51133264076869)) (node (lf 68727597867061) (lf 120959097602060) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 111061010333835) (lf 734172510832263184) (lf 891813885987192852) (lf 111061010333835)) (node (lf 135802102669479) (lf 9298023783451228373008) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029609626) (lf 113262583201856) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445854497302812229816) (lf 122608700391466) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14564139169) (lf 113262784528424) (lf 7969876236634862157862) (lf 14564139169)) (node (lf 1581121) (lf 9150422815860589019164) (lf 1581121) (lf 1581121)) (node (lf 942181) (lf 7896134317226884448332) (lf 942181) (lf 942181)) (node (lf 8658067553) (lf 1004418178778546244) (lf 8658067553) (lf 8658067553))) (node (node (lf 6509830173) (lf 981891933633462330) (lf 8560235107285029503032) (lf 6509830173)) (node (lf 5167996941) (lf 102260219002920) (lf 5167996941) (lf 5167996941)) (node (lf 136355080093924) (lf 107764958093380) (lf 136355080093924) (lf 136355080093924)) (node (lf 3195179) (lf 1099005867393450088) (lf 3195179) (lf 3195179)))) (node (node (node (lf 7158066364012550996100) (lf 3277149) (lf 909828284765110284) (lf 7158066364012550996100)) (node (lf 133602945179827) (lf 1080987068958376032) (lf 133602945179827) (lf 133602945179827)) (node (lf 103367511432038939215052822) (lf 1008905279020630068) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2023543) (lf 14965768212) (lf 2023543) (lf 2023543))) (node (node (lf 11745222795) (lf 927848735286345744) (lf 909834881834975252) (lf 11745222795)) (node (lf 66524816023605) (lf 7896134284241535614992) (lf 66524816023605) (lf 66524816023605)) (node (lf 68725987057741) (lf 981890277923520576) (lf 68725987057741) (lf 68725987057741)) (node (lf 16846250203) (lf 1004411580500721714) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550643867) (lf 963877534318641198) (lf 127550328635434) (lf 12550643867)) (node (lf 1630403) (lf 123155772080156) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 9298140910026889052236) (lf 1925283) (lf 1925283)) (node (lf 17248952513) (lf 945864786217418822) (lf 17248952513) (lf 17248952513))) (node (node (lf 3557105669) (lf 1008911880586788928) (lf 990902974870536252) (lf 3557105669)) (node (lf 7449731143) (lf 16912449576) (lf 7449731143) (lf 7449731143)) (node (lf 1974501) (lf 74773166522376) (lf 1974501) (lf 1974501)) (node (lf 3473719) (lf 6789149491433807593480) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1543577607) (lf 3285391) (lf 1044942872669356044) (lf 1543577607)) (node (lf 3557187605) (lf 9297861653864642740240) (lf 3557187605) (lf 3557187605)) (node (lf 66526963769431) (lf 138550679928886) (lf 66526963769431) (lf 66526963769431)) (node (lf 2039929) (lf 127556167467028) (lf 2039929) (lf 2039929))) (node (node (lf 5570453523) (lf 878300893853155356) (lf 1098997064119549972) (lf 5570453523)) (node (lf 67624059232299) (lf 9298239956233342550032) (lf 67624059232299) (lf 67624059232299)) (node (lf 139103322218701) (lf 131955086458956) (lf 139103322218701) (lf 139103322218701)) (node (lf 141304224719069) (lf 945860937456959544) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 85837127663780156267462668) (lf 981891933230809140) (lf 7969876243231931924530) (lf 85837127663780156267462668)) (node (lf 12027736546106338197510) (lf 1008892084881096732) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1876165) (lf 9298276019115222040654) (lf 1876165) (lf 1876165)) (node (lf 3326217) (lf 1004421477716131914) (lf 3326217) (lf 3326217))) (node (node (lf 819750800901554310) (lf 16107724912) (lf 7748542345840383574084) (lf 819750800901554310)) (node (lf 6510206993) (lf 1080987063388209192) (lf 6510206993) (lf 6510206993)) (node (lf 16175194287) (lf 1004423672310235144) (lf 16175194287) (lf 16175194287)) (node (lf 3178821) (lf 8117396129536604045320) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9740061023700435124228) (lf 3375485) (lf 972868784883023892) (lf 9740061023700435124228)) (node (lf 16376070325) (lf 810727103401459728) (lf 16376070325) (lf 16376070325)) (node (lf 104576584825608357357961242) (lf 12482936890) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905775554745) (lf 1004411579695415334) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3691175955) (lf 1008895937198424092) (lf 9002812839971183280166) (lf 3691175955)) (node (lf 35738221977629) (lf 7084360458003596869660) (lf 35738221977629) (lf 35738221977629)) (node (lf 1827035) (lf 119861129461846) (lf 1827035) (lf 1827035)) (node (lf 2105583) (lf 115455096930364) (lf 2105583) (lf 2105583))) (node (node (lf 1319063) (lf 1008906383028650038) (lf 990893079265771576) (lf 1319063)) (node (lf 99740291233317385855918146) (lf 837768490630152232) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 15503777959) (lf 9298140915524447191126) (lf 15503777959) (lf 15503777959)) (node (lf 3522845) (lf 1098993765584617535) (lf 3522845) (lf 3522845))) (node (node (lf 58827831894059) (lf 1080976073842098252) (lf 8117513257211776352326) (lf 58827831894059)) (node (lf 133605361377491) (lf 100067638165556) (lf 133605361377491) (lf 133605361377491)) (node (lf 7852679251) (lf 12818284556) (lf 7852679251) (lf 7852679251)) (node (lf 3293515) (lf 7969903241739952013320) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1204357) (lf 3211609) (lf 828753594659684364) (lf 1204357)) (node (lf 1974465) (lf 981902379597906006) (lf 1974465) (lf 1974465)) (node (lf 48933972254741) (lf 131953475846196) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104933028083) (lf 127550328922124) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9887797105876965343236) (lf 810737552788455440) (lf 990893079265738772) (lf 9887797105876965343236)) (node (lf 7010591510958326464662) (lf 117657408552976) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555817037) (lf 123158187999296) (lf 53332555817037) (lf 53332555817037)) (node (lf 2056315) (lf 122609640030250) (lf 2056315) (lf 2056315))) (node (node (lf 118759605141654) (lf 119859854393384) (lf 8117477210822571278374) (lf 118759605141654)) (node (lf 96718788228421268288241696) (lf 864776895999770652) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13060808272824844976194) (lf 9298086866831360507980) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 8658034753) (lf 990899682979577924) (lf 8658034753) (lf 8658034753))) (node (node (lf 1319069) (lf 1080971125435793466) (lf 8560280143281303289912) (lf 1319069)) (node (lf 6241755205) (lf 918839882200645672) (lf 6241755205) (lf 6241755205)) (node (lf 8255266859) (lf 134153237332063) (lf 8255266859) (lf 8255266859)) (node (lf 3359023) (lf 74770817318920) (lf 3359023) (lf 3359023)))) (node (node (node (lf 73733) (lf 3440993) (lf 1044936275599491084) (lf 73733)) (node (lf 133603213631667) (lf 1135030264486920288) (lf 133603213631667) (lf 133603213631667)) (node (lf 119311441649815) (lf 9298140896832749518900) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986798647) (lf 108864469516308) (lf 7986798647) (lf 7986798647))) (node (node (lf 13892968591) (lf 981891930814890000) (lf 1044942872669356052) (lf 13892968591)) (node (lf 106115288719541) (lf 9150512881256066826256) (lf 106115288719541) (lf 106115288719541)) (node (lf 51132995575837) (lf 1135012667535818816) (lf 51132995575837) (lf 51132995575837)) (node (lf 70926889558077) (lf 1004421476105519154) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 12550627467) (lf 1135002774548742190) (lf 1098999263142838314) (lf 12550627467)) (node (lf 55531042086981) (lf 918820091528314908) (lf 55531042086981) (lf 55531042086981)) (node (lf 8929278100447367282850) (lf 1008919572671791182) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3187075) (lf 990900776048754758) (lf 3187075) (lf 3187075))) (node (node (lf 160535408967720) (lf 1135012670153392192) (lf 1044950569250865212) (lf 160535408967720)) (node (lf 113813078204559) (lf 1080976068271767592) (lf 113813078204559) (lf 113813078204559)) (node (lf 2072805) (lf 1004410478170505224) (lf 2072805) (lf 2072805)) (node (lf 3359035) (lf 8560036922513145774088) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4765048839) (lf 3482023) (lf 990902974870536204) (lf 4765048839)) (node (lf 3825639445) (lf 9664004112) (lf 3825639445) (lf 3825639445)) (node (lf 1549304248486510676) (lf 1008906378532257846) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 66528306077785) (lf 134155384815636) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14161240211) (lf 864780749122306076) (lf 801731996492840998) (lf 14161240211)) (node (lf 94905178124558541550600218) (lf 864776894657396764) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1135030266232520908) (lf 117661569302606) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1056891) (lf 1044940129259290680) (lf 1056891) (lf 1056891))) (node (node (lf 120957017759898) (lf 1135014320561684532) (lf 9002902918560800620594) (lf 120957017759898)) (node (lf 1035945575865442498) (lf 8043744272225569259548) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7047274567) (lf 1135024762163740756) (lf 7047274567) (lf 7047274567)) (node (lf 3260685) (lf 1044946177043005514) (lf 3260685) (lf 3260685))) (node (node (lf 8486322024707295297670) (lf 16913031292) (lf 9002920942854914785348) (lf 8486322024707295297670)) (node (lf 7583932433) (lf 105564793733166) (lf 7583932433) (lf 7583932433)) (node (lf 16040911023) (lf 1099000913752653832) (lf 16040911023) (lf 16040911023)) (node (lf 3293509) (lf 909801896486076424) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1188972292932182022) (lf 3506557) (lf 101158828195860) (lf 1188972292932182022)) (node (lf 31339772698647) (lf 7084369458605781860368) (lf 31339772698647) (lf 31339772698647)) (node (lf 138003542139091) (lf 138550948364346) (lf 138003542139091) (lf 138003542139091)) (node (lf 141303956283625) (lf 972882534013272102) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1237127) (lf 1134996726765027356) (lf 8117396146029278461990) (lf 1237127)) (node (lf 11658630518499585720348) (lf 8264952078723155656732) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 6510321753) (lf 138552827412566) (lf 6510321753) (lf 6510321753)) (node (lf 2056431) (lf 122610311200828) (lf 2056431) (lf 2056431))) (node (node (lf 1269911) (lf 1116992774085738550) (lf 7748515317645549535288) (lf 1269911)) (node (lf 99740291233317385788735498) (lf 98961684070440) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66527500754985) (lf 9298239994716249522262) (lf 66527500754985) (lf 66527500754985)) (node (lf 3522847) (lf 990910671653404760) (lf 3522847) (lf 3522847))) (node (node (lf 1433647) (lf 963883583041880142) (lf 9002956974950468698186) (lf 1433647)) (node (lf 1089990970752647314) (lf 837768492375031860) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577896691) (lf 122608700391436) (lf 16577896691) (lf 16577896691)) (node (lf 3244369) (lf 8560235080896750436360) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1204359) (lf 3342681) (lf 972868784883023884) (lf 1204359)) (node (lf 1466419) (lf 1135024764781297750) (lf 1466419) (lf 1466419)) (node (lf 64327672045589) (lf 8043699249423435006004) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104933028021) (lf 105014500835348) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 5301723147) (lf 837759150552727568) (lf 108856349261844) (lf 5301723147)) (node (lf 1515577) (lf 136349106503696) (lf 1515577) (lf 1515577)) (node (lf 68725718605909) (lf 918839882737614912) (lf 68725718605909) (lf 68725718605909)) (node (lf 8255332443) (lf 127558314950698) (lf 8255332443) (lf 8255332443))) (node (node (lf 1269787) (lf 131954482479144) (lf 8560280133385698639910) (lf 1269787)) (node (lf 17248559289) (lf 8855301932278463594524) (lf 17248559289) (lf 17248559289)) (node (lf 1876163) (lf 1080976068271833164) (lf 1876163) (lf 1876163)) (node (lf 17249050873) (lf 1044942872669577284) (lf 17249050873) (lf 17249050873))) (node (node (lf 1319057) (lf 12886237248) (lf 909834881834975292) (lf 1319057)) (node (lf 121509793849541) (lf 13690830888) (lf 121509793849541) (lf 121509793849541)) (node (lf 1925323) (lf 74773166194696) (lf 1925323) (lf 1925323)) (node (lf 3522863) (lf 828737101985120264) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4630618117) (lf 3162467) (lf 111055640952844) (lf 4630618117)) (node (lf 8929043885775664726162) (lf 1135039060579942512) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798002144061571270) (lf 105565330604086) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130775) (lf 122609103093780) (lf 16712130775) (lf 16712130775))) (node (node (lf 1140957193) (lf 1080971122617221136) (lf 972888576092618772) (lf 1140957193)) (node (lf 16711622839) (lf 1116971880478834704) (lf 16711622839) (lf 16711622839)) (node (lf 105180088500219139439820828) (lf 9298167925027583557696) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 114852675792889672658288700) (lf 1044957721042681906) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1286173) (lf 864790095440904244) (lf 8560118010396182773810) (lf 1286173)) (node (lf 11953940565910645915652) (lf 9150503880653881835548) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 860261) (lf 8265105228598277226574) (lf 860261) (lf 860261)) (node (lf 3285391) (lf 1098987168514752575) (lf 3285391) (lf 3285391))) (node (node (lf 1368103) (lf 13826023502) (lf 1098997064119550012) (lf 1368103)) (node (lf 999912930287337614) (lf 1135020364117164072) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1957999) (lf 909801897895477256) (lf 1957999) (lf 1957999)) (node (lf 3350935) (lf 7969795155348894924808) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355786375) (lf 3342709) (lf 990910671452045324) (lf 13355786375)) (node (lf 64325524299797) (lf 1116971880478474256) (lf 64325524299797) (lf 64325524299797)) (node (lf 16711885015) (lf 7600923351756606799930) (lf 16711885015) (lf 16711885015)) (node (lf 66527500640313) (lf 1004400584578973734) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 46732801187861) (lf 918841536836894748) (lf 990883183660974118) (lf 46732801187861)) (node (lf 1126004372998078618) (lf 963856087935942684) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1135028616763637916) (lf 136353267253326) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 1007727) (lf 107764957872188) (lf 1007727) (lf 1007727))) (node (node (lf 270359) (lf 13087719478) (lf 9002956961756329164850) (lf 270359)) (node (lf 8486466157489704943750) (lf 9298140883638609985564) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040927463) (lf 1080987063388209236) (lf 16040927463) (lf 16040927463)) (node (lf 3490065) (lf 1099000918181838922) (lf 3490065) (lf 3490065))) (node (node (lf 57728185999399) (lf 112163272949836) (lf 9002956971651933814852) (lf 57728185999399)) (node (lf 1728595) (lf 123156980039726) (lf 1728595) (lf 1728595)) (node (lf 1657395039200723048) (lf 105014500835340) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3227975) (lf 1098953083654209544) (lf 3227975) (lf 3227975)))) (node (node (node (lf 79174032212100) (lf 3408255) (lf 97860561813524) (lf 79174032212100)) (node (lf 93694038668630720082395158) (lf 7084387473004291375120) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 138003542139035) (lf 1116994970223018042) (lf 138003542139035) (lf 138003542139035)) (node (lf 136905641238713) (lf 1044940128051331110) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12282159239) (lf 102265520603176) (lf 909818389160493094) (lf 12282159239)) (node (lf 532543) (lf 100066027552796) (lf 532543) (lf 532543)) (node (lf 141302345474209) (lf 138553095848026) (lf 141302345474209) (lf 141302345474209)) (node (lf 2023647) (lf 891820491177246788) (lf 2023647) (lf 2023647))) (node (node (lf 1237135) (lf 13087752250) (lf 9002893914660080746552) (lf 1237135)) (node (lf 8634058124478226456770) (lf 837769590141796392) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 108807751488355205487820840) (lf 105012488036360) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3260709) (lf 1098997064119607384) (lf 3260709) (lf 3260709))) (node (node (lf 11142328850567594852366) (lf 1080977171206242382) (lf 9002984000946279481426) (lf 11142328850567594852366)) (node (lf 64327403610195) (lf 105565196386356) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577880275) (lf 111063492804620) (lf 16577880275) (lf 16577880275)) (node (lf 3195219) (lf 8560280116893024223240) (lf 3195219) (lf 3195219)))))) (node (node (node (node (node (lf 155653) (lf 3424597) (lf 4026695692) (lf 155653)) (node (lf 131403384938639) (lf 119857706909780) (lf 9003002018643323879512) (lf 131403384938639)) (node (lf 64327135158341) (lf 9298023803242437673012) (lf 64327135158341) (lf 64327135158341)) (node (lf 9224480056519836713138) (lf 122609640030220) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5033517067) (lf 102265520676922) (lf 1098976173398310932) (lf 5033517067)) (node (lf 101717107957911) (lf 7600923328666862616592) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029675210) (lf 9298239979323086733370) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136904835801273) (lf 122607492284458) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14564139159) (lf 1597480) (lf 1098969576328626214) (lf 14564139159)) (node (lf 1564859) (lf 837755298235498524) (lf 1564859) (lf 1564859)) (node (lf 1153045214564909216) (lf 138554572243056) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 2105473) (lf 1004413780731969604) (lf 2105473) (lf 2105473))) (node (node (lf 8191210140627507527822) (lf 102265520816186) (lf 8560199078488010473528) (lf 8191210140627507527822)) (node (lf 1679437) (lf 864793387331960872) (lf 1679437) (lf 1679437)) (node (lf 1117024664621465828) (lf 122607492390962) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3326247) (lf 1099000919389798492) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597579) (lf 3490139) (lf 1098976173398310924) (lf 1597579)) (node (lf 11289920813158069854226) (lf 1135026963804553306) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 65426780905495) (lf 8265069185507607035956) (lf 65426780905495) (lf 65426780905495)) (node (lf 1117027414004498612) (lf 105015708942356) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 9731956871) (lf 13087408144) (lf 127550328635412) (lf 9731956871)) (node (lf 66524816023607) (lf 8855355968876922372112) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332555767885) (lf 9150512907644345892928) (lf 53332555767885) (lf 53332555767885)) (node (lf 16980598971) (lf 882803389875388466) (lf 16980598971) (lf 16980598971))) (node (node (lf 6107389979) (lf 918841538044854318) (lf 107756703416362) (lf 6107389979)) (node (lf 614467) (lf 10469670940) (lf 614467) (lf 614467)) (node (lf 1892515) (lf 9150548943038434689100) (lf 1892515) (lf 1892515)) (node (lf 17249018081) (lf 909835989198389318) (lf 17249018081) (lf 17249018081))) (node (node (lf 15101075617) (lf 927848738507571264) (lf 1098986069003108412) (lf 15101075617)) (node (lf 1695823) (lf 15033172008) (lf 1695823) (lf 1695823)) (node (lf 2072811) (lf 860285394489851912) (lf 2072811) (lf 2072811)) (node (lf 3326259) (lf 990866690986377224) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13154451589) (lf 3211625) (lf 945863679390810124) (lf 13154451589)) (node (lf 31339638579221) (lf 85771570872336) (lf 31339638579221) (lf 31339638579221)) (node (lf 1777753) (lf 123157516910646) (lf 1777753) (lf 1777753)) (node (lf 16577781943) (lf 120959097602068) (lf 16577781943) (lf 16577781943))) (node (node (lf 3422724115) (lf 107212853018652) (lf 1098993765584617492) (lf 3422724115)) (node (lf 1531963) (lf 9150593946049359642640) (lf 1531963) (lf 1531963)) (node (lf 139103053766861) (lf 117661435084876) (lf 139103053766861) (lf 139103053766861)) (node (lf 139105067245789) (lf 882806688410271800) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 51131384569869) (lf 963869287243235380) (lf 990889780730888242) (lf 51131384569869)) (node (lf 1026932878448541828) (lf 9150512887853136592924) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16443580645) (lf 9298167932724164952142) (lf 16443580645) (lf 16443580645)) (node (lf 3211529) (lf 945866978798223434) (lf 3211529) (lf 3211529))) (node (node (lf 10847144912192706764806) (lf 15033720928) (lf 7969885260326791331908) (lf 10847144912192706764806)) (node (lf 7583948877) (lf 138546787287080) (lf 7583948877) (lf 7583948877)) (node (lf 16175194347) (lf 972852292678778888) (lf 16175194347) (lf 16175194347)) (node (lf 3506497) (lf 7453313342881852227592) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13356032135) (lf 3539321) (lf 91263491948564) (lf 13356032135)) (node (lf 134152768102578) (lf 98965710602256) (lf 134152768102578) (lf 134152768102578)) (node (lf 67626206978123) (lf 9298023806540972556346) (lf 67626206978123) (lf 67626206978123)) (node (lf 113643749955257345633878072) (lf 882810541465698342) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 83418980840616371454885892) (lf 963877533110681628) (lf 7453286337776762372134) (lf 83418980840616371454885892)) (node (lf 33539064504349) (lf 783712102706954268) (lf 33539064504349) (lf 33539064504349)) (node (lf 778327) (lf 16107044948) (lf 778327) (lf 778327)) (node (lf 115457138689183988937637950) (lf 122608834625596) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 188431) (lf 963877534855512118) (lf 9003056040948131495986) (lf 188431)) (node (lf 58829979639883) (lf 11677319208) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911015) (lf 1135043453861691476) (lf 16040911015) (lf 16040911015)) (node (lf 3391773) (lf 1044950575089516626) (lf 3391773) (lf 3391773))) (node (node (lf 57728185999369) (lf 1008918477656555596) (lf 9003002007648207601732) (lf 57728185999369)) (node (lf 102158438002440724053245970) (lf 1008901980485746734) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1974505) (lf 122607492284428) (lf 1974505) (lf 1974505)) (node (lf 3195211) (lf 8560172030501967134728) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 9518817189505810874372) (lf 3490135) (lf 134148203380748) (lf 9518817189505810874372)) (node (lf 1974447) (lf 131952334995540) (lf 1974447) (lf 1974447)) (node (lf 64327672078421) (lf 117659824472116) (lf 64327672078421) (lf 64327672078421)) (node (lf 66528305913909) (lf 120952655151116) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 42333143965709) (lf 878287698908119056) (lf 909828284765110292) (lf 42333143965709)) (node (lf 135802102669463) (lf 112159850332176) (lf 135802102669463) (lf 135802102669463)) (node (lf 9224371956382669815962) (lf 12885590080) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9187586568371679461560) (lf 108864469516330) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14564139145) (lf 10939433000) (lf 8117450189224807006246) (lf 14564139145)) (node (lf 70922862567481) (lf 9297996768450533867548) (lf 70922862567481) (lf 70922862567481)) (node (lf 876647) (lf 8265069198701746569292) (lf 876647) (lf 876647)) (node (lf 8658067521) (lf 972885284470063172) (lf 8658067521) (lf 8658067521))) (node (node (lf 4362346513) (lf 1008908582051905594) (lf 9002956965054864048184) (lf 4362346513)) (node (lf 51132458688581) (lf 1008908577555300392) (lf 51132458688581) (lf 51132458688581)) (node (lf 136355549880550) (lf 122608834625599) (lf 136355549880550) (lf 136355549880550)) (node (lf 3244331) (lf 74768132964360) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1089541) (lf 3318163) (lf 945857082320945164) (lf 1089541)) (node (lf 102816485367955) (lf 1117015863829921888) (lf 102816485367955) (lf 102816485367955)) (node (lf 119311441748167) (lf 1080962874132299828) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147479) (lf 107764957872148) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892706443) (lf 107212048072720) (lf 945863679390810132) (lf 13892706443)) (node (lf 66524279119913) (lf 8043708236831480463376) (lf 66524279119913) (lf 66524279119913)) (node (lf 53332555702301) (lf 1008911876090396736) (lf 53332555702301) (lf 53332555702301)) (node (lf 16846119099) (lf 1004413779524010034) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698127515) (lf 981891932828155950) (lf 945863679390810154) (lf 14698127515)) (node (lf 1663171) (lf 131951865233436) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 8855446073854818779212) (lf 1990851) (lf 1990851)) (node (lf 17248821441) (lf 1004418178912763974) (lf 17248821441) (lf 17248821441))) (node (node (lf 6778429481) (lf 1080969474624847936) (lf 1044946171204288572) (lf 6778429481)) (node (lf 61028197556295) (lf 927853678659469352) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980517069) (lf 122604673794056) (lf 16980517069) (lf 16980517069)) (node (lf 3506487) (lf 747672308961034248) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2617319431) (lf 3408241) (lf 1098986069003108364) (lf 2617319431)) (node (lf 7852171315) (lf 810727101253877776) (lf 7852171315) (lf 7852171315)) (node (lf 66526963769429) (lf 918834385179476022) (lf 66526963769429) (lf 66526963769429)) (node (lf 66528440393833) (lf 127550328922132) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12013723795) (lf 819744752848519196) (lf 1044956066809085972) (lf 12013723795)) (node (lf 32439015923739) (lf 810733698323644444) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709890863261) (lf 136353133035596) (lf 123709890863261) (lf 123709890863261)) (node (lf 17249050845) (lf 1004418177973239864) (lf 17249050845) (lf 17249050845))) (node (node (lf 85837127663781805736230924) (lf 1008905283517022260) (lf 8560172053591711318066) (lf 85837127663781805736230924)) (node (lf 12027736550504384708614) (lf 1080949679992766492) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16443547845) (lf 981902372551442516) (lf 16443547845) (lf 16443547845)) (node (lf 3178765) (lf 990902981514461258) (lf 3178765) (lf 3178765))) (node (node (lf 1035927981531652258) (lf 16644333688) (lf 7969903274725300846660) (lf 1035927981531652258)) (node (lf 7583948817) (lf 1135043453861691432) (lf 7583948817) (lf 7583948817)) (node (lf 16040943823) (lf 1044940126038065160) (lf 16040943823) (lf 16040943823)) (node (lf 3195205) (lf 8560117987306438590472) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1188959098322862084) (lf 3391869) (lf 990883183660941332) (lf 1188959098322862084)) (node (lf 1499191) (lf 8264952072126085890064) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357895706) (lf 123157785346106) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905775456473) (lf 1004413778718703654) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 3691175943) (lf 1008913529384468508) (lf 828753594928267302) (lf 3691175943)) (node (lf 68723839311925) (lf 98966515908636) (lf 68723839311925) (lf 68723839311925)) (node (lf 1827031) (lf 123159664394326) (lf 1827031) (lf 1827031)) (node (lf 2105567) (lf 122609640030268) (lf 2105567) (lf 2105567))) (node (node (lf 1319055) (lf 1008913531129298998) (lf 1044936275599523896) (lf 1319055)) (node (lf 99739700883462732043010058) (lf 864790088797028392) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9076870068535266164902) (lf 9150593984532266614870) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359007) (lf 1098993770618060882) (lf 3359007) (lf 3359007))) (node (node (lf 1342104577880973322) (lf 1135019267223158860) (lf 9002956972751445442630) (lf 1342104577880973322)) (node (lf 1089990970954113218) (lf 819754093865517108) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7852679219) (lf 6375833612) (lf 7852679219) (lf 7852679219)) (node (lf 3490127) (lf 9002920909869565952008) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1335429) (lf 3227993) (lf 91263491948556) (lf 1335429)) (node (lf 1974417) (lf 1008923977362178134) (lf 1974417) (lf 1974417)) (node (lf 64327403610133) (lf 136351522422836) (lf 64327403610133) (lf 64327403610133)) (node (lf 136905641320629) (lf 127558314950668) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 9887797112474035109892) (lf 878300893047848976) (lf 1044936275599491092) (lf 9887797112474035109892)) (node (lf 9076653869361651925142) (lf 119856431841296) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725987057755) (lf 131954281152576) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389615723) (lf 122610042732586) (lf 8389615723) (lf 8389615723))) (node (node (lf 118759605059720) (lf 123156241842216) (lf 9002956955159259398182) (lf 118759605059720)) (node (lf 11806492703664705601568) (lf 7896071240443822080028) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1892581) (lf 963882476215369804) (lf 1892581) (lf 1892581)) (node (lf 8657969249) (lf 990899676537126980) (lf 8657969249) (lf 8657969249))) (node (node (lf 10805813393) (lf 1116994973108994106) (lf 9003002001051137835064) (lf 10805813393)) (node (lf 5167947789) (lf 105558753935400) (lf 5167947789) (lf 5167947789)) (node (lf 7181262891) (lf 105012487356424) (lf 7181262891) (lf 7181262891)) (node (lf 3440943) (lf 882780298318807048) (lf 3440943) (lf 3440943)))) (node (node (node (lf 4630585349) (lf 3490145) (lf 1098979471933243404) (lf 4630585349)) (node (lf 133602945163411) (lf 1117024659922944112) (lf 133602945163411) (lf 133602945163411)) (node (lf 135804250415255) (lf 8855446060660679245876) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986667575) (lf 122608834625556) (lf 7986667575) (lf 7986667575))) (node (node (lf 7600842263877932630150) (lf 1008895936393117712) (lf 1098986069003108372) (lf 7600842263877932630150)) (node (lf 12416639157) (lf 9298086833846011674640) (lf 12416639157) (lf 12416639157)) (node (lf 68725718556701) (lf 8043744292016778559552) (lf 68725718556701) (lf 68725718556701)) (node (lf 68727329235005) (lf 990896933328093234) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14698111115) (lf 819754099167117364) (lf 1099005860212703274) (lf 14698111115)) (node (lf 11953940565911115702338) (lf 8043699236229295472668) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1876069) (lf 1080977167783460942) (lf 1876069) (lf 1876069)) (node (lf 3195139) (lf 1004423676470984774) (lf 3195139) (lf 3195139))) (node (node (lf 160535408869380) (lf 13691543628) (lf 1098993765584617532) (lf 160535408869380)) (node (lf 131405532717199) (lf 1135019264605519912) (lf 131405532717199) (lf 131405532717199)) (node (lf 1876173) (lf 891817738707189768) (lf 1876173) (lf 1876173)) (node (lf 3391803) (lf 828737101985300488) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9597689991) (lf 3539313) (lf 1098989367538040844) (lf 9597689991)) (node (lf 7852204085) (lf 918813493921382416) (lf 7852204085) (lf 7852204085)) (node (lf 1549304248956297302) (lf 1135007169977679926) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 66528306077753) (lf 105014500868134) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161436819) (lf 10940022812) (lf 91263491981350) (lf 14161436819)) (node (lf 138001260109979) (lf 10469310492) (lf 138001260109979) (lf 138001260109979)) (node (lf 1008927827197264028) (lf 119860592590926) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 1056887) (lf 1044957721445335096) (lf 1056887) (lf 1056887))) (node (node (lf 14765236378) (lf 837769597188259894) (lf 7969903264829696196658) (lf 14765236378)) (node (lf 963883583311200390) (lf 8265105201110486532124) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7047274535) (lf 1008926169741606996) (lf 7047274535) (lf 7047274535)) (node (lf 3293453) (lf 1044946171204460618) (lf 3293453) (lf 3293453))) (node (node (lf 3825541159) (lf 927853684363739212) (lf 7969939303522319876164) (lf 3825541159)) (node (lf 7584096273) (lf 112161863598126) (lf 7584096273) (lf 7584096273)) (node (lf 16040714415) (lf 12817956876) (lf 16040714415) (lf 16040714415)) (node (lf 3342661) (lf 972852292208787464) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1188972292932182020) (lf 3539325) (lf 4026875924) (lf 1188972292932182020)) (node (lf 65424767508519) (lf 100065222246416) (lf 65424767508519) (lf 65424767508519)) (node (lf 121510733439131) (lf 8855355991966666555450) (lf 121510733439131) (lf 121510733439131)) (node (lf 141303956283609) (lf 1004421475300212774) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1499287) (lf 1135014318951071772) (lf 8560118003799113007142) (lf 1499287)) (node (lf 11658900736126696767540) (lf 8855247889082935050268) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 106390194929471084095537184) (lf 123159932829786) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2056415) (lf 127556167467068) (lf 2056415) (lf 2056415))) (node (node (lf 1269903) (lf 1135007172595253302) (lf 7969876246530466807864) (lf 1269903)) (node (lf 120410416455883) (lf 963869282075574312) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129454227497) (lf 9298167939321234718810) (lf 62129454227497) (lf 62129454227497)) (node (lf 3178789) (lf 1004423677678944344) (lf 3178789) (lf 3178789))) (node (node (lf 25841409253391) (lf 981897981551394894) (lf 9003002010946742485066) (lf 25841409253391)) (node (lf 8929206034056095482002) (lf 8264979113515059462196) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846332147) (lf 108864469516300) (lf 16846332147) (lf 16846332147)) (node (lf 3260753) (lf 9002956938666584981512) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1335431) (lf 3359067) (lf 990883183660941324) (lf 1335431)) (node (lf 32439284441139) (lf 1135024766928781398) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327135043605) (lf 8265060178308352278580) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641205941) (lf 122606686879764) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 3154239495) (lf 878304191582781456) (lf 111055640952852) (lf 3154239495)) (node (lf 35737953558581) (lf 138548129792016) (lf 35737953558581) (lf 35737953558581)) (node (lf 51133398294557) (lf 8855355995265201438784) (lf 51133398294557) (lf 51133398294557)) (node (lf 8255135803) (lf 860288695843356722) (lf 8255135803) (lf 8255135803))) (node (node (lf 1946378259) (lf 136350381572136) (lf 9003001991155533185062) (lf 1946378259)) (node (lf 1153027620231119008) (lf 9150449837458353291292) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1876131) (lf 1117004865827668044) (lf 1876131) (lf 1876131)) (node (lf 17249050865) (lf 1044957722250641476) (lf 17249050865) (lf 17249050865))) (node (node (lf 1581217) (lf 13087801408) (lf 945863679390810172) (lf 1581217)) (node (lf 13758980293) (lf 13825065000) (lf 13758980293) (lf 13758980293)) (node (lf 16040943819) (lf 122604673466376) (lf 16040943819) (lf 16040943819)) (node (lf 3162419) (lf 74770817384456) (lf 3162419) (lf 3162419)))) (node (node (node (lf 172037) (lf 3260771) (lf 120952453562380) (lf 172037)) (node (lf 8929061900174174208146) (lf 1135043456478969976) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8191327264458147414166) (lf 9150449851752004452406) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130743) (lf 115455096930324) (lf 16712130743) (lf 16712130743))) (node (node (lf 10035172900632860393480) (lf 1116982327450206224) (lf 1098989367538040852) (lf 10035172900632860393480)) (node (lf 12953526453) (lf 1134986279256752144) (lf 12953526453) (lf 12953526453)) (node (lf 105181121531399715324264476) (lf 9298239982621621616704) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 14020102025499227422780) (lf 1098983324385181746) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 33537319477261) (lf 12080930868) (lf 9002839868166017318962) (lf 33537319477261)) (node (lf 97926681115943859833552900) (lf 9298077833243826683932) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564549) (lf 9150548944137946316878) (lf 7852564549) (lf 7852564549)) (node (lf 3293443) (lf 1098987173548294214) (lf 3293443) (lf 3293443))) (node (node (lf 30239724216359) (lf 1335380) (lf 1044956066809086012) (lf 30239724216359)) (node (lf 1071978770998050958) (lf 117653516222504) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7584211023) (lf 1004413776705437704) (lf 7584211023) (lf 7584211023)) (node (lf 3375425) (lf 9002812823478508863496) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208351879) (lf 3252619) (lf 1098999263142838284) (lf 11208351879)) (node (lf 7852171285) (lf 783705505637187600) (lf 7852171285) (lf 7852171285)) (node (lf 16711950553) (lf 864793388674187322) (lf 16711950553) (lf 16711950553)) (node (lf 113643749955258445950943288) (lf 860288695038050342) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10182836931262867980292) (lf 927848736091652124) (lf 1044926379994726438) (lf 10182836931262867980292)) (node (lf 137451705688218) (lf 981870486713860124) (lf 137451705688218) (lf 137451705688218)) (node (lf 1135030266232406172) (lf 138552290541646) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 1007711) (lf 107758515421244) (lf 1007711) (lf 1007711))) (node (node (lf 778273) (lf 918834390481076278) (lf 8117540267814424346674) (lf 778273)) (node (lf 1663051) (lf 8855446047466539712540) (lf 1663051) (lf 1663051)) (node (lf 16577798375) (lf 1117015860944044116) (lf 16577798375) (lf 16577798375)) (node (lf 3178773) (lf 972892974609006674) (lf 3178773) (lf 3178773))) (node (node (lf 57727112241161) (lf 963882481382768716) (lf 8117540277710028996676) (lf 57727112241161)) (node (lf 50033618231379) (lf 136351119769646) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175194345) (lf 122606686879756) (lf 16175194345) (lf 16175194345)) (node (lf 3260743) (lf 7453367386077380771848) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1138699) (lf 3473791) (lf 882803388063301652) (lf 1138699)) (node (lf 93696104730989123407855654) (lf 102264245534736) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 138003407855819) (lf 1135009369000935482) (lf 138003407855819) (lf 138003407855819)) (node (lf 136905641107641) (lf 1098983323579875366) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14429642887) (lf 107214866432040) (lf 945847186716327974) (lf 14429642887)) (node (lf 516155) (lf 819740899725983772) (lf 516155) (lf 516155)) (node (lf 1153045214564942040) (lf 131956428636256) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 2023615) (lf 891820484734795844) (lf 2023615) (lf 2023615))) (node (node (lf 1564823) (lf 918836589504331834) (lf 7969885253729721565240) (lf 1564823)) (node (lf 8043708269824413548682) (lf 864791188308672552) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13282160193960349040680) (lf 12818571276) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3309861) (lf 1044956072647655516) (lf 3309861) (lf 3309861))) (node (node (lf 11142328850567594819598) (lf 1080977173353726030) (lf 8560280157574954451026) (lf 11142328850567594819598)) (node (lf 48933972369429) (lf 7527136372163099492404) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577880243) (lf 111057050353676) (lf 16577880243) (lf 16577880243)) (node (lf 3227987) (lf 9003001974662858768392) (lf 3227987) (lf 3227987)))))) (node (node (node (node (node (lf 90119) (lf 3359063) (lf 107756703088652) (lf 90119)) (node (lf 1071961176664227982) (lf 119859854393428) (lf 9003056061838852423768) (lf 1071961176664227982)) (node (lf 46734814781461) (lf 112162266251316) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007157) (lf 118753631862796) (lf 2007157) (lf 2007157))) (node (node (lf 13624270987) (lf 105564055560256) (lf 101159096746004) (lf 13624270987)) (node (lf 135802102669491) (lf 864770298930003984) (lf 135802102669491) (lf 135802102669491)) (node (lf 8191345281055680184474) (lf 9298276008120105762874) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445854497302812360920) (lf 6375833642) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12416458889) (lf 112161125400616) (lf 7453367402570055188518) (lf 12416458889)) (node (lf 1564855) (lf 8264979100320919928860) (lf 1564855) (lf 1564855)) (node (lf 843877) (lf 138555109113976) (lf 843877) (lf 843877)) (node (lf 8658067577) (lf 945863686705791044) (lf 8658067577) (lf 8658067577))) (node (node (lf 2214830097) (lf 963877535123947578) (lf 7969939296925250109496) (lf 2214830097)) (node (lf 5167996997) (lf 12482723880) (lf 5167996997) (lf 5167996997)) (node (lf 1117024664621465828) (lf 105015306608690) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3424553) (lf 1099005865245966440) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1335443) (lf 3539291) (lf 101159096745996) (lf 1335443)) (node (lf 11289920815357093109778) (lf 1135026965952036954) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 103367511432038939215151174) (lf 8855364995867386429492) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1135041812513980596) (lf 122607894986772) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 11745239183) (lf 918823943845543952) (lf 134148203708436) (lf 11745239183)) (node (lf 66524279136297) (lf 9298077826646756917264) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725987057749) (lf 9298086860234290741312) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846315739) (lf 1004410480989077554) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537361555) (lf 927848737299611694) (lf 108856349261866) (lf 10537361555)) (node (lf 680003) (lf 117658213859356) (lf 680003) (lf 680003)) (node (lf 1990891) (lf 9298122895628379537484) (lf 1990891) (lf 1990891)) (node (lf 17249018049) (lf 909835982755938374) (lf 17249018049) (lf 17249018049))) (node (node (lf 1368227) (lf 105564055699520) (lf 1098987168514752572) (lf 1368227)) (node (lf 5302214727) (lf 16107044904) (lf 5302214727) (lf 5302214727)) (node (lf 1925325) (lf 860288693024784392) (lf 1925325) (lf 1925325)) (node (lf 3359031) (lf 1044909887320129544) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1105927) (lf 3309929) (lf 972885277557686284) (lf 1105927)) (node (lf 4094074931) (lf 702640712344371216) (lf 4094074931) (lf 4094074931)) (node (lf 53332287348821) (lf 131953610063926) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577650871) (lf 120952655151124) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570207763) (lf 878297595318222876) (lf 990910671452045332) (lf 5570207763)) (node (lf 33539064487979) (lf 9298167898639304491024) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510733389981) (lf 119860458373196) (lf 121510733389981) (lf 121510733389981)) (node (lf 16980599005) (lf 1004410481391730744) (lf 16980599005) (lf 16980599005))) (node (node (lf 85837127663781805736280084) (lf 963877534721294388) (lf 1044932977064640562) (lf 85837127663781805736280084)) (node (lf 1630279) (lf 963856087936303132) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 9150666037728258162766) (lf 15638241477) (lf 15638241477)) (node (lf 3227913) (lf 1004418179181199434) (lf 3227913) (lf 3227913))) (node (node (lf 100617059360903) (lf 15033983072) (lf 8117459212916736180292) (lf 100617059360903)) (node (lf 5302231057) (lf 1008923970718318632) (lf 5302231057) (lf 5302231057)) (node (lf 16175194343) (lf 990896930509520904) (lf 16175194343) (lf 16175194343)) (node (lf 3522881) (lf 7748461248061741924360) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7305658333200028598407) (lf 3187075) (lf 882796790993436692) (lf 7305658333200028598407)) (node (lf 134152768102578) (lf 7527082309176361648144) (lf 134152768102578) (lf 134152768102578)) (node (lf 67626072694859) (lf 112162668904506) (lf 67626072694859) (lf 67626072694859)) (node (lf 136905775554793) (lf 882796792805621798) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10182981059645553156100) (lf 981874339434151964) (lf 7969795171841569341478) (lf 10182981059645553156100)) (node (lf 68723570860085) (lf 6715425576528734748700) (lf 68723570860085) (lf 68723570860085)) (node (lf 778319) (lf 16643981396) (lf 778319) (lf 778319)) (node (lf 2105595) (lf 111057050353724) (lf 2105595) (lf 2105595))) (node (node (lf 86441664369572614215221262) (lf 981884785264377910) (lf 882806686598266936) (lf 86441664369572614215221262)) (node (lf 50033081278475) (lf 95663149137960) (lf 50033081278475) (lf 50033081278475)) (node (lf 16577781959) (lf 8265123247394833252438) (lf 16577781959) (lf 16577781959)) (node (lf 3473693) (lf 1044950569250971730) (lf 3473693) (lf 3473693))) (node (node (lf 10920940896786378440712) (lf 1008918479804039244) (lf 9003056050843736145988) (lf 10920940896786378440712)) (node (lf 102158438020455122562727954) (lf 6863008549512073887796) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2105585) (lf 105015708942348) (lf 2105585) (lf 2105585)) (node (lf 3244363) (lf 9002893888271801679880) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1106053) (lf 3539287) (lf 91262283989004) (lf 1106053)) (node (lf 16174669969) (lf 131954482479188) (lf 16174669969) (lf 16174669969)) (node (lf 51133264076821) (lf 119858847760436) (lf 51133264076821) (lf 51133264076821)) (node (lf 68727329169461) (lf 122610311200780) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9887580933094851559428) (lf 89619861667856) (lf 945857082320945172) (lf 9887580933094851559428)) (node (lf 100617327796375) (lf 113259361976336) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810525) (lf 117660629778496) (lf 1810525) (lf 1810525)) (node (lf 9445854497302006923448) (lf 122608834625578) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 101165808402568) (lf 117658683621416) (lf 8560172046994641551398) (lf 101165808402568)) (node (lf 11806208975238779568160) (lf 105563585773596) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 942183) (lf 8855365009061525962828) (lf 942183) (lf 942183)) (node (lf 8658034801) (lf 972885278027612228) (lf 8658034801) (lf 8658034801))) (node (node (lf 6509830161) (lf 1008913531397734458) (lf 8560262128882793775160) (lf 6509830161)) (node (lf 42336231399437) (lf 1135009369000722472) (lf 42336231399437) (lf 42336231399437)) (node (lf 136355549880548) (lf 115461539487826) (lf 136355549880548) (lf 136355549880548)) (node (lf 3260715) (lf 747672307484426248) (lf 3260715) (lf 3260715)))) (node (node (node (lf 872488965) (lf 3375457) (lf 972878680487821324) (lf 872488965)) (node (lf 133603213615283) (lf 1117015865977405536) (lf 133603213615283) (lf 133603213615283)) (node (lf 135804250415315) (lf 1135006070466052148) (lf 135804250415315) (lf 135804250415315)) (node (lf 8121147447) (lf 107758515421204) (lf 8121147447) (lf 8121147447))) (node (node (lf 11745222791) (lf 963877532305375248) (lf 972885277557686292) (lf 11745222791)) (node (lf 66524816023593) (lf 8265069165716397735952) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725987057693) (lf 1080969471202066496) (lf 68725987057693) (lf 68725987057693)) (node (lf 9298289549712696230074) (lf 945860937054306354) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12550627475) (lf 1008913530592428078) (lf 972885277557686314) (lf 12550627475)) (node (lf 1728707) (lf 136349911810076) (lf 1728707) (lf 1728707)) (node (lf 1990819) (lf 9298167931624653324364) (lf 1990819) (lf 1990819)) (node (lf 9482761497348356702400) (lf 1004421477447696454) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 6778331141) (lf 1080971125838446656) (lf 1098989367538040892) (lf 6778331141)) (node (lf 100949364644899552838074382) (lf 112155823800360) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2072817) (lf 882810539452432392) (lf 2072817) (lf 2072817)) (node (lf 3522871) (lf 7969741112153366380552) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4764803079) (lf 3441009) (lf 945866977925742604) (lf 4764803079)) (node (lf 64324987412501) (lf 819734300642836496) (lf 64324987412501) (lf 64324987412501)) (node (lf 12691900407449987498068) (lf 7896134305132256542774) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 66528440295513) (lf 127558314950676) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14161207443) (lf 878301993364799516) (lf 1098999263142838292) (lf 14161207443)) (node (lf 67623924949035) (lf 819740897712603164) (lf 67623924949035) (lf 67623924949035)) (node (lf 139103322218653) (lf 138552156323916) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980549853) (lf 990893079467360312) (lf 16980549853) (lf 16980549853))) (node (node (lf 10738704538) (lf 1080962877555081268) (lf 9002893911361545863218) (lf 10738704538)) (node (lf 127008023109831) (lf 1116978477548601372) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892455) (lf 1008923970718318676) (lf 1892455) (lf 1892455)) (node (lf 3195149) (lf 990902975072010314) (lf 3195149) (lf 3195149))) (node (node (lf 1035923583015338118) (lf 16644595832) (lf 8117477227315245695044) (lf 1035923583015338118)) (node (lf 7584096333) (lf 6862999539014284247086) (lf 7584096333) (lf 7584096333)) (node (lf 16040943791) (lf 1098983321566609416) (lf 16040943791) (lf 16040943791)) (node (lf 3227973) (lf 9002839845076273135624) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9740061023700435124228) (lf 3416479) (lf 1044926379994693652) (lf 9740061023700435124228)) (node (lf 31339772796967) (lf 8855247882485865283600) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825607806998102042) (lf 131953878499386) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 136905775456441) (lf 945860936248999974) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5838921751) (lf 1080953531236483100) (lf 7231952430489609371686) (lf 5838921751)) (node (lf 68723839311901) (lf 7527082315773431414812) (lf 68723839311901) (lf 68723839311901)) (node (lf 1827023) (lf 131955757547606) (lf 1827023) (lf 1827023)) (node (lf 2105535) (lf 118753631862844) (lf 2105535) (lf 2105535))) (node (node (lf 1564833) (lf 1080963977066709046) (lf 1098979471933276216) (lf 1564833)) (node (lf 99740291179273090748661770) (lf 12080021544) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1908841) (lf 9298167937122211463254) (lf 1908841) (lf 1908841)) (node (lf 3440927) (lf 1098993765584724050) (lf 3440927) (lf 3440927))) (node (node (lf 1342130966160039946) (lf 1135019269370642508) (lf 9003002008747719229510) (lf 1342130966160039946)) (node (lf 981902380672499858) (lf 7084387492795500675124) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7986896947) (lf 107764957872140) (lf 7986896947) (lf 7986896947)) (node (lf 3178833) (lf 7969939270536971042824) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1597573) (lf 3277145) (lf 882796790993436684) (lf 1597573)) (node (lf 16174817425) (lf 1080981569252753494) (lf 16174817425) (lf 16174817425)) (node (lf 64327672045637) (lf 138550545711156) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104664576181) (lf 134153237331980) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1171471) (lf 819744752043212816) (lf 1098979471933243412) (lf 1171471)) (node (lf 9076653869361651826838) (lf 123154966773776) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555816989) (lf 136352327729216) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389615707) (lf 122610311200810) (lf 8389615707) (lf 8389615707))) (node (node (lf 972878685320429704) (lf 123158389325864) (lf 8117540261217354580006) (lf 972878685320429704)) (node (lf 11806492703664705568800) (lf 8043645193033766928412) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1925349) (lf 981896874993287244) (lf 1925349) (lf 1925349)) (node (lf 8657969217) (lf 1004423676336767044) (lf 8657969217) (lf 8657969217))) (node (node (lf 12953329821) (lf 1135009371618508858) (lf 9003056044246666379320) (lf 12953329821)) (node (lf 6241755149) (lf 1116998268757737512) (lf 6241755149) (lf 6241755149)) (node (lf 1958123) (lf 122604673400840) (lf 1958123) (lf 1958123)) (node (lf 3457327) (lf 990866690986311688) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1409392645) (lf 3514795) (lf 107756703416332) (lf 1409392645)) (node (lf 6863008549520194945170) (lf 1117024662070427760) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804116164807) (lf 9298167918430513791028) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130803) (lf 111063492804628) (lf 16712130803) (lf 16712130803))) (node (node (lf 1187857) (lf 1008913528579162128) (lf 1098987168514752532) (lf 1187857)) (node (lf 12953526455) (lf 963849490866536464) (lf 12953526455) (lf 12953526455)) (node (lf 68725718491165) (lf 8265105220901695832128) (lf 68725718491165) (lf 68725718491165)) (node (lf 14020102025499227619420) (lf 1004423675128807474) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14698373275) (lf 837768497676632116) (lf 828760191998033970) (lf 14698373275)) (node (lf 11953868503918561476612) (lf 8265060165114212745244) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7852597349) (lf 1117005965339295822) (lf 7852597349) (lf 7852597349)) (node (lf 3219847) (lf 1044943978019749958) (lf 3219847) (lf 3219847))) (node (node (lf 1315106070263562244) (lf 13691805772) (lf 990910671452045372) (lf 1315106070263562244)) (node (lf 131405532684431) (lf 1008919572671741992) (lf 131405532684431) (lf 131405532684431)) (node (lf 2072781) (lf 1004411577682149384) (lf 2072781) (lf 2072781)) (node (lf 3440955) (lf 882780298319052808) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10134560903) (lf 3195253) (lf 990907372917112844) (lf 10134560903)) (node (lf 4094074901) (lf 79170474672144) (lf 4094074901) (lf 4094074901)) (node (lf 136904298930391) (lf 8043744286519220420662) (lf 136904298930391) (lf 136904298930391)) (node (lf 66528305946681) (lf 860285396503117862) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 945853788618670227) (lf 13087506460) (lf 882796790993469478) (lf 945853788618670227)) (node (lf 104466155454618) (lf 918820090991149084) (lf 104466155454618) (lf 104466155454618)) (node (lf 1135030266232520860) (lf 123159127523406) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1056863) (lf 1098983324787834936) (lf 1056863) (lf 1056863))) (node (node (lf 14765260957) (lf 864791194952532022) (lf 8117477217419641045042) (lf 14765260957)) (node (lf 1035941177349128326) (lf 8265123215508996046876) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7986798631) (lf 1117012562409111636) (lf 7986798631) (lf 7986798631)) (node (lf 3326221) (lf 1044957722653294666) (lf 3326221) (lf 3326221))) (node (node (lf 2751782921) (lf 927853686511222860) (lf 8117513256112264724548) (lf 2751782921)) (node (lf 1513271053890732108) (lf 113261375242286) (lf 1513271053890732108) (lf 1513271053890732108)) (node (lf 8855513644349823500462) (lf 6375505932) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3162439) (lf 990866690986704904) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9731907719) (lf 3359103) (lf 107756703268884) (lf 9731907719)) (node (lf 65424633258023) (lf 819734302656217104) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003542139083) (lf 9150503897146556252218) (lf 138003542139083) (lf 138003542139083)) (node (lf 141303956283577) (lf 990896932522786854) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1761431) (lf 98966985670696) (lf 882796790993616934) (lf 1761431)) (node (lf 11658900734477227950108) (lf 9297969746852769595420) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 141302345474265) (lf 131956025983066) (lf 141302345474265) (lf 141302345474265)) (node (lf 2056383) (lf 127558314950716) (lf 2056383) (lf 2056383))) (node (node (lf 1564827) (lf 864793393975787578) (lf 8117450199120411656248) (lf 1564827)) (node (lf 120410282221707) (lf 1008905279020367912) (lf 120410282221707) (lf 120410282221707)) (node (lf 66528037642281) (lf 9150666047623862812768) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195173) (lf 1044953867785855064) (lf 3195173) (lf 3195173))) (node (node (lf 61026049810471) (lf 1008919577168183374) (lf 8117540285406610391122) (lf 61026049810471)) (node (lf 51133264076883) (lf 8855274923874838855732) (lf 51133264076883) (lf 51133264076883)) (node (lf 16443662547) (lf 108858027065356) (lf 16443662547) (lf 16443662547)) (node (lf 3342673) (lf 8117540244724680163336) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1597575) (lf 3391835) (lf 1044926379994693644) (lf 1597575)) (node (lf 32439284424723) (lf 1008926176385433690) (lf 32439284424723) (lf 32439284424723)) (node (lf 102762974726248130400632852) (lf 8855355988668131672116) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1135043461982863588) (lf 14965620756) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5301723143) (lf 864780748316999696) (lf 115454224334868) (lf 5301723143)) (node (lf 31339772813353) (lf 7600977371862391160848) (lf 31339772813353) (lf 31339772813353)) (node (lf 68725718605901) (lf 9150503900445091135552) (lf 68725718605901) (lf 68725718605901)) (node (lf 16980599027) (lf 105015306321970) (lf 16980599027) (lf 16980599027))) (node (node (lf 1946378251) (lf 138549404860456) (lf 9003056034351061729318) (lf 1946378251)) (node (lf 1597507) (lf 9298023790048298139676) (lf 1597507) (lf 1597507)) (node (lf 1925351) (lf 1135019264605585484) (lf 1925351) (lf 1925351)) (node (lf 17249050849) (lf 1098986074036666436) (lf 17249050849) (lf 17249050849))) (node (node (lf 1843361) (lf 918839888039215168) (lf 972885277557686332) (lf 1843361)) (node (lf 14832738507) (lf 688168) (lf 14832738507) (lf 14832738507)) (node (lf 16846250187) (lf 860278797419986952) (lf 16846250187) (lf 16846250187)) (node (lf 3227955) (lf 882780298318872584) (lf 3227955) (lf 3227955)))) (node (node (node (lf 4630683653) (lf 3309923) (lf 127550328635404) (lf 4630683653)) (node (lf 8929061901273685835922) (lf 6641530507245635469328) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798002144061571222) (lf 9298023804341949300790) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880279) (lf 122609640030228) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731956873) (lf 1134996725959720976) (lf 972892974139195412) (lf 9731956873)) (node (lf 16711622837) (lf 9150548910053085855760) (lf 16711622837) (lf 16711622837)) (node (lf 123709890977997) (lf 9298276011418640646208) (lf 123709890977997) (lf 123709890977997)) (node (lf 14020088513050675216444) (lf 1099000916571226162) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 33537050976269) (lf 13087703092) (lf 882803388063383602) (lf 33537050976269)) (node (lf 125358017388738) (lf 927827290783072284) (lf 125358017388738) (lf 125358017388738)) (node (lf 958565) (lf 9298122896727891165262) (lf 958565) (lf 958565)) (node (lf 3318163) (lf 1098987168514957382) (lf 3318163) (lf 3318163))) (node (node (lf 25841275035655) (lf 1597524) (lf 1098999263142838332) (lf 25841275035655)) (node (lf 1071978770998018190) (lf 123151745450024) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7584210991) (lf 945860934235734024) (lf 7584210991) (lf 7584210991)) (node (lf 3408193) (lf 828737102253850632) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13355835527) (lf 3375481) (lf 1099005860212703244) (lf 13355835527)) (node (lf 134702591025331) (lf 6715425569931664982032) (lf 134702591025331) (lf 134702591025331)) (node (lf 136354476007638) (lf 8265006138411358617658) (lf 136354476007638) (lf 136354476007638)) (node (lf 113643749955258445950812216) (lf 1004403883113906214) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10182981046450943836164) (lf 89620667334684) (lf 1098969576328478758) (lf 10182981046450943836164)) (node (lf 35738222026805) (lf 1008892084880736284) (lf 35738222026805) (lf 35738222026805)) (node (lf 1826911) (lf 14362001492) (lf 1826911) (lf 1826911)) (node (lf 974959) (lf 122608700391484) (lf 974959) (lf 974959))) (node (node (lf 221207) (lf 918841538581725238) (lf 8560262125584258891826) (lf 221207)) (node (lf 50033081294923) (lf 9298167905236374257692) (lf 50033081294923) (lf 50033081294923)) (node (lf 15638257863) (lf 1135030259721961556) (lf 15638257863) (lf 15638257863)) (node (lf 3277077) (lf 1004421478253002834) (lf 3277077) (lf 3277077))) (node (node (lf 3825541129) (lf 963882483530252364) (lf 8560262135479863541828) (lf 3825541129)) (node (lf 50033618214931) (lf 138550143057966) (lf 50033618214931) (lf 50033618214931)) (node (lf 1974511) (lf 12818137100) (lf 1974511) (lf 1974511)) (node (lf 3293511) (lf 7748515291257270468616) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1812045835) (lf 3506559) (lf 945853783786012692) (lf 1812045835)) (node (lf 93696104730989123407855638) (lf 837748701165731856) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 120410684874907) (lf 8043744288718243676218) (lf 120410684874907) (lf 120410684874907)) (node (lf 141303956185305) (lf 1098969576328912934) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14429905047) (lf 105564055535656) (lf 972868784883204134) (lf 14429905047)) (node (lf 516151) (lf 8043600157037493141532) (lf 516151) (lf 516151)) (node (lf 1013431976714764448) (lf 136354475212896) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1958111) (lf 1004411581708681284) (lf 1958111) (lf 1958111))) (node (node (lf 1826967) (lf 918841538850160698) (lf 8560181064089500958776) (lf 1826967)) (node (lf 8634004080183119200394) (lf 12214255656) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13282196222757368004648) (lf 14965792788) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3326245) (lf 1044956066809110620) (lf 3326245) (lf 3326245))) (node (node (lf 11745419407) (lf 1117005970372755534) (lf 9003002015344788996178) (lf 11745419407)) (node (lf 51132995625029) (lf 864790090139303988) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846315731) (lf 122609103093772) (lf 16846315731) (lf 16846315731)) (node (lf 3277139) (lf 9003056017858387312648) (lf 3277139) (lf 3277139)))))))
set_option maxRecDepth 524288 in
private def p31150 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49220e7c56b039d1e1e4318786a6271eb4406c83710191ea643187a8a62304ac0a75115818a3ff2834d06922294c3e0a7812d09a51fae2a587eaa61b16842d48532840b1c0c102818486b701942b5835a815f02bc055802a86770c8419d530b8a46007c93d5309860e18f407a8294a60f138438c84f4953f0f3c54f5303a6060fec20a841121594c161709300a6074c0c2048405215d4c0e85f841d23a90fc619783f0a0d34c0c834841d22114c0e204840520cd4c0625492daa5ff06241708121028d4bf620491d6a5f7107420491d8a5f304d40518184a5ef1c4427292f307ba207440f887910de20bc404929f02b610a297ac5430b1520e6388844d095223f40c58839028e1dae3e4876aa5b7064496d52f3824a1a741ee846aa5e3066c08752ef8d4a0b62976c44d08922f1a1a1c04306854bae27684e908bd41ae2b0858aa03741ac87f813f2035480e8ef90c90832480a2e2c5c70b8a14ca973c30701ea0a4a7cbc83310c3218c43048fd89c2062c25484f4918b231448089171f2e23f27d2cfd91f3204fc7d34f9785c24b6a7c6d2e71f2e050c0a28f8c9f2f3e9409f8f96a5d315842c352e79f3a3e4c0a08fd6a5cb42d48f083fd23b54b8e86791e5080e47fa7fec321007e038c7fe833a87e3180c1f852e18252053a88ad071222a101c88852df9ca63dc42038f22a5bb429c8da840723490fc606a83f0a5b7138438c84f524e20c52836d06d203a04fc88052d98a46007c0e842db860a0b6a96bc16902e6043a96ac17102fe043a915d22b193d4b4e96692d180b20742967c4eb09da0fb2966c5690aca1c0a64fc193021d31ee5a78c7b05c232c263bc6a505b52cee64f8b3b05c231da932c71d24c90c76390831ca5970cbc1f852c98aa6013c2bf8071108f211c3a4c82d0e914b1e07a8296a39347241d391d29083069c2b081cc8e830c0c0ce831c8bdf02640fe45578aae17bc13b8513038a1d0442042dd860a0b72962c3050d4a0b72961c12b02a54b06383860b0d754afe95a92baa57b14e42bf45cf8ba6173c29944538846114a19bc321066d4aee04081f08a0b1ca428252b98a720cea95bc397072a0e2c8e752b58f121d32959c6f10dce1a3a958c0f7087d4abe0b4817302214ab618285f50bf20b62955c08503e11f4e41687d2a55305a40b98116a54f031c01e825d081248fc952d23901c51d8641687609ffb1f543b1c7bb0ec53fc67f8841b08063fd27f8cff108123ff2951c51f0a421aba5c1c56b17054a8606d8146a53f113427a43bd89d202a41de529d86061cb40d2831ca5371cb4281484d90da21bc42652998e1a0c4a94bc7890ee94a4619584ef09da0d6a340c72d252119be33786810e054a56103808701660dfa949c08503dd1e76433879ca52313a40d28504a51f066c946c0a90181046629986130b71045608a816b02314a2e06a83f484ff0bfc13f5289806a0ce403687450f9949b617d926ca50f00d419c41cf834e019410081cea50b0a0c5c14a9f87aa0f2454f52838f7a1e4e43c8792a50305bc0c080c08ecb21bc3b2527f81ee045a935c62f24d549f6350869f0a6549ee0d381ce9707069c5c1527986060c7293bc5450cf6161a93ac12308d949ce2df81bd03f948c627780b3246149c63e28835906e20d2937c2ff054649b60c88316a4d70bfc0de85bf03fa0594140526981ea067415b8116a4cf1a7409282d0a4cb1714381526389d60c143568702a4c3180c06a823a82af17cc29986390c4905560aa816902ad497e29d81b6a4bb1564029834ca4b7075c0da925980de495e3bb874590d21d1292ac04f00e11a4635287028d1b1a44374868ca4a3078c0da524b8176024a39fc5492322494439f924aa4a700e40dc525184ba424239fd2510efa1cfc3e98041064215248c885352122107419d5251808214d40dc524f84b206e2926c1930225492e2a59174a493191c07f82948fc71f8c43387caa48f0064008807aa48b14f401f841d0679178e2f185dd0e05490e30086ad0479490620480c701c948fe29f825d037148f632380ff087d48ee07292398ef61d7e425875e8ccf199c3398702a46f198c3d3887910bd48d63518488a46713a4282467f8cda19fc38152318baa0ef2917c4ef0baa0f021a0c329068148b607a82b5021d1e1627783bc8e831d043c247df905a1f7a3ebc8670fc50d1619483448e671ccc3eb478990ce1e2261ec7d90fc91ffe07b81848e771cec3ff48458aa60d2a3f5c3a106891cde39b88448f431cec3d047d98e6e1f623cfc32906851e2e39f87ea8f071e0c434878a8f03219c3c0478d8f3e21743c6475990a61d6207dc0fb01f200aa079c0f301e200aa5cbc6a3025a12225c1c06503a118a6275837507790c5617d83148c4718a428c862296fb2df4155829d05522e0a5becb7d187a0a7c5cb4b7d85420ab45be522b82d605cc0a95183a45645dc1c79182a4570e441cc9170a45304a40968380a44f069c00f852303a548960b6817502a5487612c9194a4374874912921aa047408c1269040a44b09541219148a43b094490e522393c60f744ef52218dde1b9c09582daa43f118c4f1521ba436487612c82472279486e89b824d22dd486666483d51519485e67e83d1153148561e783c519ad484e02e8061030948461fc840b2181483e1908413066d4836019803d00723e32905c1910625) (ReplayFast.packedGroup 6 0x4f369e68131046d4f462a48620a79b49849e68238a79f1a5c35e53cd8c021222921c6f124860a52933c21d24cd4f2e07f8440a79303dc22053c789ea4ae435d53c5865e0cb424353c38c6a09fa9e0c37527714efe30780db219d4ef60778635250d4eee0988184a7731b9c375848b276f05d43c253b58ed605229d9c04d0aaa4a529d8c12308d54ebe0ba848aa75b024c9d5c7570fa94ea639b87cca74f06649b653a5a376428420e919ea7473f5c0eb9100a743010c1a0539f8bca40fa998c6a326614e7623c8184a73703d40895399825a130c0a953978a2e149c31253958a8a18929c9c4cb0a054e463dd846ca71f0adc94e538d862a4e2e0a493898ed21f12997c71f265d4e1e9ad833aa6371c7c98d5385832a01e40159383824e053a9c0c0f708854dbe090936ea6ff049c094802aa6df0ba49b7537d82564b129bdc54d0c494de631f8702a6ef17f438153758afe1e2e39b87768ee31e2c3b85373807602529b8c7310eea06e299fc2ef267d4d3e174934ea6df1a64169536d8e52140a9b5c54d0f3d1ffe27687fea6d31c349b3c31526cb1af49b1c8590f7d49fe22c927ea6c31a8c9afc12d26614d7638f84cb26394d6e3bf87d4a6b305ec08753578d3a0d7c23653558d5a12329a9c5ab0a654d4631a80ef08554d3e34c84af0e1620c442c86bca69b03d414a534b8e1212dc091869706be1af4999846c8ed71dac43a5349824a11b29a3c16d02f604429a2c5612687016493d53418a960cfa99fc70d06294cf6096848aa67715ac1ac533982ea030299bc19f09fd4cd634b846ca6671eec439533186ea122a997c4cb265b067c281532b8332133428153298df21102993c189264b1c5c18a53238986140a98dc4cf26354c8638c8314a63f15142c548558f8e215298ec1a30a054c6e0cc8502a633048c34b92f987ba11aa97bc5c303f94bce2b092d0a5d31cec3e852e58d2e11aa969c833101610a2963c17b022d4ae642c8830a53f067c919529b833248ca94cc83b105d015e02a805703094a560068770a527157c944c5430b0d4a1e0b3883ca4eb17241df526f8a864ba242ec69710b949ae06a86030479081618482048233152408c52658c5a4bda92dc307258d493e0d392d2a47f0c84944520f865a4a52905c2a724d52206019925a90ff4c0c972487d8e224a7a43dc4eb25f121e627192f290df00d495c46a18d4249922f7c3010bdd0b6618482d890db13a494d486985f64a62433c321250d218e2ca929290bb138c93a484586462112429c03d247d20de29f924e905b1c64937431785f60c5a0fdc30103f50dce192837286930c8c1a4434d86460d32140c2ff050107f618081fc86df0c941b7427d85fe09f213dc2ff04f507e618081f8904b0bec905431385f60c4a188c2fb06210c3e17d830e86730c8419c47c9807e483a19ac32106690cf6190833c87cb0c9c1f2434b86460d2a1f0c32707c10fa619383e887c70c9c1f1446989c611a2236c4e308d91dbe3e4876e8f8f1f243e347af8f921eba3cdc7c90f35059e41b81668ed320dc3b447ed906e1fb23ddc83710491d6e41b875a8eff1eec3bf47578f761d5a3a5c7bb0e951e963dd87a4801b20b40064819905a20623aac82d0ea92006416880090a3214c428479790a61e5a402c8631009202e431880a90b321bc436481f90de207a3dac86f0f6920ee43c883a8e7b21e439e481d90f22072403c879100d1ece43c87b28f4f21e43d3484b90962162415c84b1055205e42588168f73212c3dc482990ba20a23f9c85d0fe51f9e42e87e68ea321743a8481390d2204a3f8c8690fe11ec643487b08ee7219c3b9473190ce1cc23fcc8670ff11b9643e86e490ef2204372483f90f61b9241ec87f0dc920ee43b86e48a2720f428947739076144a3b8c83f0a25059e3b881668edf1dcc0b3476d8ede059a39ec76d02cd003639e800c8e731ce400647358e6a0032398c73100190b4617e82d085a70bf4169446f89c611ba235c4e308d5109e272842688531394214442b89ca10aa1d7c4e7075d0db6192836c86e30c941b8436b864a0daa1f3c32707cd13d627084f4a423104c90847eb86521faa983c191260d4bbe18292ee86870ca41a1523589d648d2282c4e90a090c76181831ca5a3069c96852b189da4ac263bc30518ed4c5e15e8740a50b15ac942526d8e3249b2955c59525554a2e301928aa48b0c8492252438352490a933c2fd24cd4976191925c972f13245cb42078612081a1e0c4ef078112162758484867f0ca419f4383865a0e0a1bec32d06f90dee196837a877713bc1dd43b989de0ee21dfc4ef077d0a5e183829685330c1c14c43ed865e0fb298ac30505b10b5e18282d683a3069c0e841cd834e07320e9c1a703a508de0d48236847706a411d43f5865e0fd21f7c32f07dd072e0d381ca86b30cac1ac444389da110a220c4ed088110fe276843e85270c1c1494295860e0a5211fc1a9047d08e60d48238847b06a411e435786560d5a1a9c32b06a50d56195835486ff0cb41bf4381865a0e021f9c32f07e510ee276843a887b13b421e450189d21402984c5c90c511236275848c891313ac244448789d6121a245c4eb091548a6196922889ff13a427f44fd89d213f2281c4e90a050d6e195835aa5b30aec98452cf865e4b3a298c53125b148f6276923ca4c306a49305249860e)) (q (ReplayFast.packedGroup 6 0x392c770c41d2229395637786fd1caa506c770864b0d0e518c0f192d2a8c70104a3a81b6a5a71114183830308ba116c5fd8beb182230346058d990c6a03bc9694ee1860e0c0c1614eaf883a366272ac0410dde1bf43448c1528363954746c04f1dc139566e786551b4d36e63038e2128fe3abc6dc8e8d28c63a6472a8ef4a8c7013c0208ee183c64fe2746c6071d5e38849648e8d25923b8472ac3051ca937d66fa838f1e4936e6964946b1b72518aa35d41b1b9936e6303947f1d5e0c146dc946b2836368c72ac2c717e136e6a3280410642152437b8177060e0c240db87750efa1ddc39987d30e6e0ce472a864b0c46189436785210bd2149c2fb81d30ee61224023801900b20d2c1c083611b7151fe9648efb28fb3c64a3381e30066013c9fc547b8a4e1882710c24128de388475182471db551e6398874d011d38861208e211d5e091c1258e28a8d7506c77a81e31b513abea3792c91d7a51ac75c8eaf03c6506c6d24eaf808206d42a4877d0eee1f4c39b833b1caa192c31286230bee1b3c75783ff1d693886120946f049a097471054778f1615eaa3ac7770e6e3952a39c305060e0c240e5801b047e51c629081cca8df0c141838309047208dc290801b03a551b618283071e3e50cc751546b860a0c1c75494331e7951a60408092a8cf506c6d74845a5920c1c18481cb039a506c02380190a3e36d46dc837f074a2112a32d2c9060e0c242a7855303a601646da5463a83636d29add35b06715186422806f079a15f2a2fc033036a013ca2ec77d0e9201c2a24cb75060e0c24a2485150399516e019824d24bd51660078344a8af16541b75449a8922dd2a21c537049e510aa2ac53b26ea497aa29d2570369514627380a102cd510e2f69442a89f14fc7c3480190021df2a24c30706120d1400781caa7a74f4c66b83c7152d4b2618383091c3715ac03281d290830c1c184884096eb2dd470d4e7d867a4b243ea4e7b848239de2a080411ccb06e4730c77d0fa60ce272ec0831caf1df43aa80949bb74e1c0dc4d9f8aa60d225bace5d16ea39f420e8e650a9639745ba8e7d083a399419f8e5d16ea39f420e8e6508360e8473b4b759cba395c01e8b750482398473b84191cca15341a18d9f0efa1d846ed80dc9cc3395c01e8b75048239ec3be87611cc20372a23c42d288b016c1ac4371810a16541b84e5d9cae00f45ba82411cba39dc9528e7a98fb0b841778c7c9cf700f45ba82410372214c29a85411cfa39946cf83a1286d397672e8e7d10a6395c01e8b75048251143be4e5d9cae00f45ba8241288e4a946cfcd9f007a2dd412094490a7639eca0281df1cba513633d944b8bca1632a24cb75048206e2a23c03d16ea0904a168e650a82511c3be81b8a88f395c01e8b75048251163b08ddb01c9510e32984150c21376e0a08dda9cc3398409f8dda9cdf17dc30f4e57818e0314737943d1cad510601e80e2a87f151c19f543d860a0c1ca1dc0d50c0608faa1cc59b0b7150de0218344a86b06c43bc80928007000c00281f10f1a089aa19c5f904712fe61708bf8a863020404a47798ea21de2a17c6cf0c452ba65758ae905c62bdaa15c6531829509e05d8a64a847152c1d0833ea843154c027834ca83f00f4a0ec0e3247206da72ac55325792dd6182830716ea395c11c92610bf239bc70d92a71cf92dd6a108b751cc20c1c1828be7058e3952739c52125e92dd6a11942716ea39cca158e1b285e507429d853f283d50be20984151cca39f4a16c54d0685507670d942d007a5074071875f0ef606e2a16c305060e030c06282371cad50ae5ba931382fa05bc088485b8c22216c964c77f03712dd6a13829b2846192ca0e84450d0a043422d8e1b1cf6367c01e853b03c64b245ba863501de0a04989842aa853151c1a154279cba5074181942705462feaa13d41d16dd50960f08b6ea5a7106420392d3260d508ea0e8307060630541618e5d054a0a9c5b6541da83a395ca10c2471cc1507618283072839507e73d867b1cf9507611c85f91c36097473e541b860e0c24a0cc0590395505e1768868a82b0bf434c883aa82705b40ba814ea82350445fd82e317e1504617382ed18b1503e17180ef0c6a087414e827f10d250363d387bca817502ca068cd7079a2a5aa06c3d507922a3aa05ca9919b20f2c67e540995da305c1748bf0a6b74d6c0da53778c024ddaa03c6990d79501601e81b0a807067c07b85010dd21102a00c1a30a094ffe0b9848ca7fb03dc08853fb832a054a9fcc07127ef495c0db53f5826e1ab424453c78e164f1a094c7250d15029605180a50055049e094812727e701e403b802aa7271c7c9c953f182421a64168486d834a21b29f7c64505314fb60cc8500a7d7068c91942818c6a03bc14053e9895e05229f3c4af17894f96251849d1abd4f8e68183c919b54f861e48b2ca7bf46f481f814121494f7607f8442a7b718b432f40cf81a6033c0c253d9895612b42498b5aa40712ac25684a516a135de2bb92029a870af40874ac98e1a1a5c24f9366958b2a6c68183cd19b52ace5598d7715920f2c6a34ab395660f541e68d4295672b141e48ab2a7af175405983bea78703bc9e153d587aa33fa3dac2d30f6a1efa990c19126414d862629360a7a70f0c1e88a8e94f30a7453c458f82461274950458d8b1a14542c747ad81de18d40b387ad04fd) (ReplayFast.packedGroup 6 0x3de41a98f38a94f13a42758b511ab2125c6af54a589d613bca41859b073a0e141cf83831e3a3e0403e803b07fe0cdc3ea8757012a051477b53e38ebe1f4419b409fa7c633fa008c4eb09de0df41bd80110a2e0d1204dc09b013e1cc2a51d3630d71528627684eb290d527e1cc833ca93b17e43134f3988463ce2a4dc4ed19bd5266228949790261f32a47d48f09d213bc2768a9319da0f2c669548f842a523aa4ac41d080e3e2ca458f68812301b404894918ea21d1aa47d48f09da33baa47d48f2921524e04987510e71523e27684ef291d524627484ed19d9523e1e48cd2a47f013491f548d8e2e0c42a29d45300e9522e2fb92cea913053c26a5487865e4a2aa42c25d036d37e66fc835b1bb9520e27584ef2903166c1bd547f80b60d52a3ec70b0d814fb638f84cf27d951d65a8946f892a2d229b3c6ad026e0b7299dc70d0d2e4d9a7cbc065267521f627084a70c1221f47cb865ea7c34f8459153a98e461a3a348c71d0d214ce69d4857c9fe305a499c4fa18e4a4c723a9c04307b64d047d0875307423fc27f6c55f06ad1d4e021946f1f42031c9a08385005a51c47f680831fb6095c09f809501ca1d7c3a95471873a4d02a37d2a71f43010c7d49341070a00b41ce83a11f42020c7ce8f8d0a7e096472b81b8a8d7194c227524184b604fc92054678d461212a32c4631a2d48ee12b813f247606e23c5c59b06fd03263c581b480ff0c9c064807f0e615186085810503095176269812d09b95126096848ca80b002403853f98aa6013c1a553dd850607429c6c28304754dd63b180e29003200442952d381ee10f2913c64727b93e5600c837e8a1700e40198f948017032c1238227244e06e2001c0030a1606cc3ba87890f3a002a001c22300061e843bd81b08f1f00f416380c503e21e3c3c487a10eea089c28581b884434e1c2a080410369002e11182210a22002c0f852bd8a8201040dc52a58626219432f52578a7e17b40db8225244f1e743ba5115885a0efa7b6c189271937ae06585f107cd2b9e5738dea9e631b3c5f3c5490c4d2b9e6d3832102de05dc6f78de31baa053c0208541048e03140dc87750ef61ddc3ce87b90e6e2b9c13082691e62089c28785e917ce192c33d8e1103b24af25f3c5491d52187c70586b102860bda573cae717ce3cc61638dde97cf0c841828f30856309bc1584bcf8efa1d8406e48658f8e21925b5cbcf16d62f9a640cc811906125c5864f3186122f3c5b5c1bd16d52b9e182830706062f9c5f482e115cd3c4e1748c5c9e1b1e040e14da7a87a086c1908f310a6a15ec2a0853f1e0e51b478f824104be17e47618e2d03aa00f46d394050efa1d84071840307fa3c4c7b68f0c9f0f01340eb93f89e633cc46ea4881809a2202798cf311f0e37ba6d3c0c31b4d3e1e190804103aa094c0db877d0ec250f470080c7080e038a798cf311bdd3db636786790c3d3cc66ea8041287a38046f38f371c2e097479888529e6f0c1418385f904be08e2798c409018e4a9278cc2150b113c06019945c96eb154c027946086430c845ba941b25020c241818efb8b620862757c06f108e15f2730c733069539560428595074e0dba719c5530af930f661e836e9beb003c3cf4dcf8612371e18192810431370e92b94049b7300f40198d989b6b17dc96548419cc206da190cb7510820c826d3c0c7060a0c1ca1e823f0bf23db2437c0811d11211601a83390faa1d2c0384321a8920c842bdc53b0a823c62190d44916ea3884190941b25923cdc78c8dcd009e0104183830903960734a3980190a3e153c75c8e9903723bd43ba82c70f121ccc955834b1ea60e941bf432196ea51246dc8e210dde1bf4190864b108a1a242a4861b0c2a369c72a8da725920c1c1849227034e01040db94630efa1ddc3e987370af6219c437854f0a66166c6fa457ba5920c1c18494651b6a15ec02c85d903a636be28f85b89b4f07840f1941b1b4d21165ba9449108a192c18283070612506c0e694730a9e36bc43781e31b9e36946d1867d1b8636646d48413058e31aa437c04110dd36be1848b75060e073428a941b28923c7c6d7861b03c63952422c64b060e0c24a0d81cd28e6153c4228daf1d46078c9ba945a908b0104422886f836e1ddc39b92bc86432dd4a248e211b8e3bec1908041108a06dc3be87490fa63abc437841d24aa2dd49648e329d5f3884422941b008206dc3be87d31d5e0cea422c0410642078ca0d947328ca36942f68da303721dd439987730b2a211277dd44916ea3c045ba94491df63cc40db4efba8921df43a48b7525923beca0d8daf00664952780c1e328cd39565ba92c928923bec2a98307061206cc3ba87770e661cdc2be85d90b72147c2cd81d31e02011c1d3834a9b8f2dd4a248e211caa0c1c18481e3039a506ca398dcf0a2a14846d78da50c3e366436780c51b8e10647fe4e55a892395488a8daf00663e1a88ad41b16e93e1e5ba94491c4206cc3be87492592495477d4f3d8a92187c29385b89e6300cca334e5596ea512471092c9008206dc3be87d306763e1c79e8e330a92101c20c8f2b1e6217dc72a4f8796ea51247108041036e1df43e983390e924954a0d8dcf1f0e0e4c6e34f878a920c1c18486cf28e2187a754c5491cab1b3c30f4db99c424b246dc8e551df63cf4964946f1d523b847194e55a8fa3954a378eb91f0e))) (q (q (ReplayFast.packedGroup 6 0x393c6c18eff0eda012c3af8e2303c214eca508f310ade01f401c81b70efa1d846c68f8b27c5360e3b6804b0ebe388c0f0853b29423cc4727856f008206dc3be87d31bf201f42038d83293e3ca477b8f349b1b031c1fe80e29b07101ca52476d9c9e39ac02c817f0df6086c3b6829503a11db67278e6b25a24d0c2b9853b049607cc7358e8f1bf200f404081b90eea1e243ce81ef0a2236322b9c56f184501262a785550aa601246db8e4f0ae6390a3afce4f288115ce2aa8553009236dc3af854f1cd6092c129804b2856388a024c049088a01a41f3c17f02e20442024c56f1846154c2aa80491c2a494a025c4ed09de3ce2024c5530aaa4f8c71f8e430cfa38eca4480350ebe09046c185510a0e143c26f948b0c463cc420380c706761f2c3ea87f90ec61d2c1f283e701be048c02485710ae616bc6b0404980ea01c40c3804b00921db42154e3f80d24b5271dc75f0aa6155471d8e2304a6390a71dc56f1846153c71f875f0482154c2aa8e1524a619f42a686250bf2092c7554e1584ba1d7e2a985550ade1d7c71d93e3021a36dc61185530aaa3854929854f1c7e39ac3af85070a1e13b4275803124a21dd43be879d0ec23634a328f311d920fbaa32c0c70812038a928c1e3036d38562a985551c764f8c70a875e9d93006c0e84d8d84da0a0c75580c50449360e27684ef1b1a0d6c6c14e3b8aa615549289253088a38ec3af854f02fe05c408882b51d915106735942b80b24f72928c5530aaa4944a458f30a4a34944a2085550aa636dc92885070ade00cc0f181b70efa1d843a48071001250aaa20c75f0aa61554287854f0ade320473592d100b24f741368eab019608943d187612857510461153ab9dca0d6c73152518aa615549d5925124a54eae2b78415184549462a985550ade522c79883fd1c693ce6755835b1cb51d7e0bf817102261d7c96a4f3189da13bc738835b1e591d7e79894a10aa632047968e431e7200f406385070ade038c3af87d11f160ceca444f8b8dda1beca168f8a9e73154c2aa840708125224a1692529e6305fc37d82950aa615542a792d51d9332049688e6a9c7f13b42778352808f011c0384db789da13bc6db835b1b4138ee30385530aaa1bb437d856f0d0e50ac9f14e3580fa37e2711c4ed09de3b241ad8e5e9bf313b42778df88f031e043a14e1f83b2078c6d0438d87fe0e34a324c2380fa37621b1c28304710d8627584ef06c60d846114e1d828a02521b2c4a3095e355203ec36529060e1401c82450a7601f43ea83391c3901f6275836509de166c1c1807d29060e1477b80390eae025479c8e489c3b0d94a41839d1c6135fe12c8f1c9aaf0e9c5564735a7560252328c53b24a1193629d81b48c231654745459183221c6418b9271260d11969d5833886cb0d941228e3b010611942c88e310a7200ec1c783390f961f5c1d3836f0b2a387a2c8c38b074e0e842778cc088cb0d9471a84651c62152c1d084ed09de51641aa44659c7638d4122838f0a7213bc276835b1c3a32046ce80bb247d0d9612284ed02e205e42778f311c9238ec0a88e530a6e1cd4718803b082e527c3ea874b1aae0d9471a835b190238746ce804d03ba01c21b2ce531c9238c420b85370076527c3e587d70722020c0b8817902a211141b283a706d90d9672184170a6e00eca4f87d110961f2c39983251afe13b426f84eb08c6119471f832f2516388c2f686110c9a19443b9859106ca20f4406948f084e10a4028834aa91f13a427684ef1a76125c5a04e4389da13bc2aa85531c3a0d6c71a46118bda09343084d579ca639247188417048a1bb427486fb09d6390c3438653291e355a39ac7350489523e6ae8497169d1cd639a8e3f08c6060c0b884eb292a38d46408d9d0182523aa4ac4eb09de0e9c66a473581060c9427684eb259e0fbc29085190186006c1a192911b3a38d401783a7009e1cd43ec93f895570e9c05d8aaaa91f02ec54a548989da13bc2aa85531cd20d6c77f53e389da13bc73a835b1e5d494e27684ef1d020d6c7a04f818a961e7a7bcce7906b63cd27b4c7d70f960ce27abc4e909d612742548d289e63522c0b881791c9238ec0a88e3f08c60e447988f39828a38aa798c4e909d62d245ab8b35094e16dc5ad4f1d8a76494a6f5c4631bd53bde1cf94829dab13a40b8817909d6522275dc4f31a9d2ab6029855906952aae27684eb09de2aac1ee8aac8edb202c3b64e4f80b64a4270ac67d25d5320627684ef28fd091670a8c81048a3e047bc8f5729163da47278e9b82e205e4275814102a2118c2018b48848b13a427586cf048a3c741d084d2848b393c367948f1d3609043118f310a4217dc2fc8f691d763ce4122867d1da93a6e7278e9b0d9e00dc27484eb09ae525409d93e301cd32066408ef71f0152961c7833c9f171a249754ef79f163a6c727803709d205c40bc84eb294a3da477b875f0fa2491478e83a129113bde01b92411ded5296a5284ed09d60cbc94583ef1d76004c061824f0fd6038c78e875f0fa24912a52c4ed09d610742048f1d1ed21fac00983ee9d373de41c58f5699033a6c7bc8f57091e3e2c37a86ed09d205c40bc84eb1dee0b740a986d1028a1ad46408b5b058e118c75d94a11ed13de627684eb1ef23da427794a5070600841f75375a6ea1f52a52cf791ed2149c9674f79a94a385279cc4ed09de) (ReplayFast.packedGroup 6 0x1c6c343417f833621ec9f984eb2775038e24f8697279e2b2443981592721037e0cb927881b303cc087409b87fa105420985731e45012e0c58146802305c40bc84eb0ade004404d948b009638247af807d0eda05447ba814101b2037ca418f4a81bf118c1c88b3481b315bc03e8f751d360e747a5404b8136522c06c804b0eda3d8a025c56f0096026c06c842301be308c06383a10ade308c1ad80490096004404d80d901be0cc470783e706d200dc071875d073a1ccc7a883a70691037e276817102f213bc76a8c2302a205fc06f834d07862d0206fc4ed09de342c1d380de869b383c09f8ef282ff13a427684eb09de348c69d8d6706be037ea418f5081b3012c06c83f7084613a42768eba81b3123ca4584e902e205e42b78e0500fa05041ad81510f45026e2b78c230a2614e400887a106b600fc19d87d50ec61dfc421809b294217e40bf80c3018e037c06c925f03c23b34141825f047505fe1ad85390f423ff4120817f02e2184204dc3610a260d6c29c803f06761f4440b87d50ec61f2c1a68ffd069a0d6c025824b01350d3606188491551026e6c287f90e660c8c02484ed09be13aca458eb10846114c1a4834d08a233ac1f2864f0136014434d865886c30d6c289853900220d8475980c504963ff21b0c51306b6004429c94a11ebe031c1b08ffc8c2318440894aa9818e031475840df81ce037c12080c3018a212475885f90476094c1418ecc909313b427585f707e9210e00883e68a27144c2b9d48b1e15144e2b9804b00223c44211835b293500462b78c230022144c29d948b1e160d6c063803d1be648ec76f41838bf21882008c573002250b4424835b0096060c0b880c110860e9c3af8bb71bfd210e02484e909de4fe46998aa90e660f54421853b0af90046a16856f002201f46cb4011a91650b46e08d971b5a3b540088da09b5b0e841ce8d971b43372c74d8dbc976f02ec52b48498ae6144c1ad853b03c600f4a458849285a3c2c76f8df3018e48ea424cdc1018e3682289c51303c2144c2b9853906b600fc19d87d50efe212a289c56f176e308c01f853906b6144c063884903c604346d0cdad2476365a5dbc56f1bd201f401b853906b6144c063923b1d81212602085390ade308c1ad82208a2714e4a4587a10ade381403e803706b60cec3ea877f176e3b3442485129b07201c42f45138ade01f401b8513036d2126a4581e310912ede2b7807d006e14e41ad833b0faa1dfc0f080371097094c0db45138482092c2898eb0909304346e046f58496095c75045138dea05e42fc82830a251e862b7884b0f4239d4025835b10922edc734853900820cec3ea874b1ffa094c72f810d1b42387c92a4bb786b6012c277875f1cda1f7e1d38cd08f4305fc0b8856f088a1f7c734884b0f420442425c07d1bb91f7e2b78c23008214e402584ed06b60cec3e8884b0fbe39c42118cde8cb3037c22986590246062c0b383ab875620f23efc4ed09d61f7a424c4ed09d6031c0628e71290e396a3efc32f2516522c72d94431d011e8e2798b4a8f43010c1ad84450dda1bec2b7936b0d0e339c74086531ce9184637a817900b20a0c9ee85210a270b7411c436984ba095c77c825306d250b40868ec686d3095c1b08edf04a6095c76080430fd61534a45804b0496095c120835b06d217e4313851308463bb2289c4e909da353c28984f31cf1144e120817905064b1411c436989d213b40b881791d6e3ac421181511bca05042798b5486c3095c778435b86b60d841b482571dbe522c2038eec86d30d8401e853b06b6012c1b485131d1a36ca289d48b007a14ec2038e8d1b810da61b0948b0a76012c27484ed06d2104c2038f5f021a3b340f0851328c515fe1e28bb686d30d84a45803d0a760d6c27484ed1e160ff4788810d1d8e07840db83690a27192c22f43698eee1cdc29d80490afd0d8601e853b06b6012c191804909da13ac27783611cd23c8c12e84091e160cbc94583ef259e3a9c06180210a4217a429383831e0a0da46d992d104da08943d086110a250d8601e853b06b6012c191804909da13ac277841d25be3a04197928b07de4b3c75f80c30042006c29085e90a4e092c1c18f5b06c2089413681d086d314ec191804f24a21dd439987310ee60da49fc43618f461e843e98513067209a41b0435b8a960d0c025876d0fbe0d6c2018dc103c600cc02780710e861ccc9fc83a71e8e1d7e1ce801086b7012427484eb1ec6372c29d81e3009e1d7c3a1874b0e6621249fc834d0afa0f741e483c506b634a23efc32909da13ac277928b29160fbc96780210a4e0e0c6c1841b1ba63afc7ad853b03c600cc12583a70fbe06da6c1cf851b963d4475b81e3074e516c3efd3f90fbe1df2555c14f09ad1d7e6e5803124a90d6e0c181711b963d8c1ce8e0f1ea20304555404b8ade38d427684ef00961d7c7988409080e100c9298d8306b639a42a68df506a9360e77f8f350edb0e8476a475f89da13aca4583ef259e494c009801b0a42106c20e92911e6a1fac77f404b80961d7c6db803303c614ec6c1941c8097031c062876d1e62180c0254d8384ae360a328c0330ca137e614182c29b0713b427793aa8ebf32047728df90ebe14842b7853b00fa1db412b803d027e2f3c0dc476d89da13ac06180c707ea3cc23afc76d00961d7c7118e4f1b0609447724d839bf2)) (q (ReplayFast.packedGroup 6 0x101485854e59926539464a54ed874e26eaa75c717062d53a62a0927ea9cf0f2466054e58792322aa71c7170bb5538637586f929bf186c3444aff8e2e176c42a93248cb31c4c18b87c10f8a218441a865f260e18bc57f865911fa314257fcafd09222bfaa6ec16b02f60302a66d4cd07260e248cd54cda3560e1c8d04c87990e0b8c1778b06990f320c1708b5e88d71a5c09184a308d52d8e2e9861729992c2e5b182e305de2c2a5b1cb6305c2321aa6dc19f0dd6536622c9232a667290454542d182e605ec04580f284ff09fc0af82d094f7182422684a7278d290e38682e31d664ccca034a419482290c1748a7aa9af185c13454d585ca0b9c58f47ab8f2e1eaaa69c499107d290617182ef148135061e38d40a82f182c383818d0556505c432c86527b5534622c8112a99f165c2dc4b17892a2c5a89bd087049644daa66c597299716cc2994a8990b21ada53cd4c5005529ce06a83f294bf297c5398a8894bf29e415582a514bd29e653c8c14a9934f4c546549b8452526c16d4a7194e20bb41778a3e94e3292c1758a7097b71bcc37c8bdaa98f0b9462c422b8c2e08ac13154c58e021bfc06692dea987149429585d6a9831c4c1894c6186563182a5fcb1918be0ba465d54bd85c62c0aa55c5f904753186196942b180702a41dd4b1ba956300c63082e51635493e389924e96b312b42498b58a977125c2548ce0a97315149fb54b78ac60d4aa57c515295d32f665e8b1b05d23182586c2df05d60bb458654b58e261c5c68154b3991e325c2248c8ca963112c66283c319a552be28b85d6a95b12dc2518d289f170bb47c5545b83120bac9c5945a9e5332b465d8c011e522c62a55d4ab15ea0b845fb54ab85d60b7c584542b8a4650aa0e9c7010de61bfc37581d2a95316741bf54a5843a4f0aa4fc4ad175d074e96681d2a93705cc14a4ffd89c23ff432c5495865e4fd4513484f82d60a52330c84f0cc1523e175858ea9131174a005465837a0a02a31c55b0b11516e0c482eb06251b5615a86d4a103129c84052cf85564b3aa29c18905de21a443293f0901f148429385d68edf1dbc407483f89ce3acc34e883ea8a305ac21f5441a82a1ef23b5c4b50ed520ce383818b106550ae29485d6a543048417292a0a83b08a416d483385e212bc305883309e9500e43586baa7f313947538697107f207c41f53f78ab6161292cc03324b219422b9c5d10ae51dbe090876ea7e31c1c304865ea7d30cbc195843aa7cb06a419786030a654f8e11582948dab08ac9a646658d3a049423546618cca1b5433053cb85c61a649dfc6090d75107e30780db083d4eee306860b17894b060de9068906720cc418886110b2197c36c92c0a7574b2c24653999a0e33a43068c1697b712340b9844297af2f6c5eb83c317a91dae35d876b028d4e463078c14a67f218442c860b267d42061769080a67b132499e535f845249229adc0ff05314d5e0778428a67f1ae436c865ea6732164a3e5331895e0bbc840532382e60a6298cd3f700d5211e02788471c654c5e0199452a5bf03440c252cf85d6420206cc51d0a36036294cc137025e0fca948c0330ca2013c92c528b81fe0a5a786cf0d0ee949fe020935aa46f48dc1405275831249ce1778868a4e3207c3df4bb3807251a43bc81b482b30f0c5d9414d8d0a16320a5c14b02b20532932c03d036920e606d8838984f309c53783cb186929ce53982a114c5495e03081d0a4a70b042c65251a4d60a62909c06524f52b0e030921295632ac456183c31549493e18988650cc54906317887ca477018c21983588f0742cc55490d083871e0c0e1521385120742907c4592791420698392711049211e423806e9ffb1a7494c4fed80b63fb2427c861109d3e2e30582ab22dd3d7e0ca814e9eaf016c1ab478fa6720ce2071c70d01c5002e2f8800a849309243c747ad89ca1eb270ec0811c393ce6126925690fb1c1c43e4e218af63882798c18b27d13ca625a93be9e47112c9324f0ba836493a779c309241d36b62ad8dac8f4703443d14659831619621b0c54106c13bc629d92509ddb00e40da484b807a212a772c03b29491a4618286909dbf00dc9204ecd8076527a764c30128a13aee24b93e49a8706746a14eb3824a4d5a753c49d26313a8618092729c7f150471f4e9b89663d5a285c0410a153a3e22c94029d1b0ba49f84e7d83324c8a73ac189267d39b60cc93989cd713149984e5f833e49fa72dc4c726bd209638c88249c9f02a493a4e438e424c5a5cbc4eb172d38fe02083389c7738ec71f899705c223ca71fc2e305de234271dc97713660ba44694e3588e20e02711c6472795387e2a2867920d538562ad855d0e0538262fc825f0c490ac60ea8243056138162a3943690fb113443e427f8c5e09fa6fac4c3274d37a609684889bcb066427f4ddd8a46146c2c24db780c60d526d6c5970a8614ca6d0c56306ad361602f81849a170f441ea8cca976f095c12390809553105c20e90cc90f721241908ed31d323ae4163826f0005212619081d903aa3b4a421d2cd242607423d1c17902ee1e869bb823c8ebb13bc05481848d37069c195856b24f9196624b84f48c9f3eec1238fd48c230b7c1708af28ae717342994513897e0dd49e084538a0605a40b6848b0de61e12228c1a50e5a14021f2c5f90c3d0da6044847907010d860208e7c869b) (ReplayFast.packedGroup 6 0x38542c24bcda7762f32aa2d4112a89555e7c083a2aaab1c9422e8500aaa7480497d8782979b30545e1860f179955460d38206803b005400e807aaa9f304c532954d879a3022a1ad4351755552e68385771a09552602f8354aa8f063418a554599320b7c6395543899a0552a9fc49b07ba47faa9cc0f5021d53fe8f1840323b1480690091e6a9c3334454883cd19c9530e2fc823ea86b50d45b754bf80f6015402d83bea86b2e845d48a53282e2e42928c05b00f5037e15e80de9c4703fc711923d242649429f1c19d0639368607a8298802300441224c87833e1174073c725246503862a08407018e507a002c0e7000a0382630c55f0b11316e1718ad097330caca614b85970e2b541708b9096232c4462d82e9194d2d865698b9905d22e12539c2e316c126f664394be834310749c340d59a02324c1778b2a813f16cc06a80790b6e0d142d7809f0ab6538403b81a10dd61be405b8a7327d6082ca9a8c6124b626f4a9286f92792156ca708241193a50d24dec6f924b616942ad94e10b66158c6d0835925624f94131952529c209044de94349e47124479153858c824f8a778c0331de11b5632086d4a67b1a8c99e528b8c8e4a2a909c56b2425406e03b938494e7035403b80790336027c2ad94e10dd61be4a7f826b04c2185c0d4901b16c654d492d80bf14e5406e197832b2a11327664e901b19fe111c6785525aa4a312662482a7055e30eaa1ad175205e0e54a1a550fa31e07648784c4998920a8c64b54ffa9ee4c722adc5dd0ab553de367826aa9af075488554c38ac614caa58c71109e929ce37994c514e652bc11f5435a1e240bc8c7912300720764a1a542ba1e607648c9409f842a027a80dcc9d089a543a64ecce319ce112c66f49f7879e0f144fb4c7583ce2f5e3c387c097132e2456b4b39993a31d41708b3897132e241708b92939b286451183dd141d027e4e681550d9e027c05485d501aa01e403b819525c231845398268939b027ca9c80d517ae04042ea870101aa1bac9f580a90b6616dc37c855b139a1bcc63089bd0da209a40d4817f09a926f630b89bd0ae535de5d38ba5079e2e6a5ebc09f0e02035408085d50dd654e49f580a90b6616dca1b86f318c22f5c0d4825f02fe13543684bd78df2156c4e694d704d215cc3678d76813f035404f820b2856530c37fc1271ebd027ea9c86eb27d61bfc37c95390ab6273406a8da1279216dc04f94b124291bfea9c86eb27d60ad4a9c85b70ab60a6c37980d50dd61bfc78582110df227342dd94ff041653dca968bd7242a406ca9f81bd188d55060ec9200aa7f0644a9f4da180b63682a9fc09f2a7b15dca8e553b90fe4c0c20983f9218943fe8dc81d921fd54e608680d4aa6f152c1a1553580b24632a99c4a1095a355223fc08908fe04e2a98cafd037a2b92420c54100822102a97c40920894806900840721a1376e0208ddaa95f04cc16e511d880a10740ec90c2a0df3e940ec92fb23cd417e8e081d92209412e87b81d9234540868f381d922213e9683381d9216531a681081d920bd2eb680b81d9209515fe90481d9223905660ac8bad079e15fa06ac21529ea03548374b599f1a078c7d240d5856a2d6406a935d041654aca57946304221bcc7f8951f18d141be06a952b20dd31a616e95172a5a319c1708c9519160f146444c6798d2319c1e28c6eaa5b2c8c59683c5164154ae0d1928ca0df03549ae950c9f4b545c7d28f99027e075c83740d5a9ea0354a90c19b0cb3537408840d5888a16dc0cd82b516b216cc15f93f70536082ca9082110de63fc4a8f928f01820b7440780a30f16196436780d504d11966a7b95170de61bac368951b0916181c32c921496b3082ca94465983222d6432c8b3aaa37546c0f181d7223554a62b281ccaa4f5034187551daa3a53aa7ead0ff03ae3f52a92cb9117520a945bf552384524bbaa90d28f29fd2f2e96d8ba494f314ec0278a7897733fe40ec8fae82b32ee40ac8bca975b2ec41e48bacaa3f3fc47af551d90aa538aa73d4e71995515e0429456aa373ec40ec8ffa9f33075c80f41a183420c727c7cf8f03b23e62a8cc1d720d14e1e95e854100824e1a480d089212e101484748c5918a245c0c8890081ab08fc06880d49fbf09ac14182689f6754647ef81e103aa3eca7efcfdf1f9954660ef81e303ae43d28c6c56524f53f7e0ec8faa9f473e8c20e840723193e8e8bd840922e53e7e7ef8f9f1f4610147d44fdf9fbe10742038ff49fbf3f9c2048fdeaa2f545c7ec81d91f59545e0eb81e322051f8e3f1836eaa2b339466883c919c5544e2bb8cfe8ab7156ca88c5430b11543e2248cec910314ec44040d58d9e135424680d504d154365cd8ba7078a2e72a85cfc903ae43c2a84d38108bd541e66682af191153ce17094f2a42b4854664550597222e7c5d28ad5260a2e1aa81c3cf13915406486891511fe230c98288faa5db2ea49768b9ea9ff2e9c5ce83c9174953f61e18cd8939b186c1a649bd939a271422689bca9f72e445cf8ba526022b526bbc903139a27246bb89bca9f32ea45cf844d17494b066208cc325822f5298cc1e303ae437253cc033263129ce0d48a788c07180c5395435810250d2a7bcc9519120f3c6494d17892e345aa7ac19b29ba043aa79c1211ed953c6087811501ee117a5acc3cf16b153be06783eea42b485467e50c1a182)))) (q (q (q (ReplayFast.packedGroup 6 0x1041a485371cfe386440d859b06d6139c270880106721f2c3ea87cd0e661dfc3f88d9f07ae17642dc8d231c0e380c6908df69a47348c7778f211a4310b46904d239afe3b8a690c4e309ca13846908d230d4611c438f86d09c3314dc1c388571bc249146eb4de18f961f5c1b9c3731bc1215e01d8f6906d9206e6fe8537072a00ec19c87d50efe35fc77348198bbe1c0a409c039106d0dce27384e3010a16541b947c98e3e4faa1f1c3e31b6219440f18033069214dc27287750efa1ddc39987490e6e367c77e87c91e1e204c784842d198a3e5c7338555009a15f41e9806e90271df43a487750ff2138c27285eb07d2002403780bb1be11f263be88191c320d221f1c34907c63c3c7178537082a00f412e8cc71022206c40987330efe215c6cf8f6f036e510c77e8ec503b21f221f1c34907c63c2471788530eea1ccc76ccd9f102e3bf21f1c34907c638ba752c4091c5d205ea23842d0a4215ac1f892cb1cce3a9471780c303b200f479c826f021a3b1222ac81708a91f8627184e10fc1386632984e509c21152663c4e509c251aa3f0c40d0975113e021925086d7152c1b543e189c6138426384cd19e90dae1a4836b07c21f8428c85431e3637c41c58f031dba35fc3ba877d0e661d8440c8d9f089e3bf47878ed91e123b7c71747e187c20dac1a48df11dba150c78d8d8b0a2a139c27184df09c235fc3ba877d0e661f5c40c8d9f06da3bf4781839f089e3c3c6608cc9198e48ec1d984f92739113e27284e10ca6113c20a8e2e87c30dac1f085431e350f861b5834907c20dac78a83971be10f8678a84e309ca13841f08f0f0ca610342278e1910290f8678a84e309ca13843f08f090bd610041f087fd1c3320a425c86b51db91f8678a8ddb1c3237c43f0851909ce13947788d9f1dfa10b429a83ec9de337c427184e10fbb1f744158ecf89761fde0a08e2e8fc33d642168efd1b3e1f843bf87f69c33376c7818df107460db47ac87e5085a1f646cf8efc9bb73c5420d8e2e8fef35fc76e436b86921fdc6ed836a8a6b0dd4698436b8a6a0dac1c980411c323b3c7b94e1989ca138420886531c320cea767c5350082391c20e825d06761f543bf8f6f1de23b3c0868dc886d738fc3e587331b3e138c270836b1e6638fc20b87d1105612e435a8ee286d714d473f8f3f1c0e0dac7bdc0411002380a7acc4e51a293cfe29a8e7f0076200419c87d50efe3bbc1b58f219afe3baa777cd7f1ddd3b66238842d07d939fe27284e10822194c19a8e19a92e113a6edc7f7069238646ed825d1bad376e29a8ddb1ca310746eb4e198a6a0104400839506721f2c3ea87d70efe35fc1b68ee7073e138c7758471198d0db627384e306d91fde3fb83489ba3138c67047f78fee150c71f87d50efe214c7264801880a20023fbc3950fed200619d92e90fe91fde2a18e128feb138c27285eb07c11f3e27384e107b21f3c19a43e3881220041f147c99d4a4a14733436b8a321454216835900364b2a1a4c34906d655f4790436b8a960d241c2833e86930dac79083492a6e37421a4c4e709c255fc1a48ed903be1fdc3a5957b00010d261b58f2109ce138c3e48dd106923e243fa87ef0fae3864728839d06da3d62728c1e317351fd63e48dd109ce1384abf434989ce13841a487dd0fb6205c3f98e5107ae17642c6434986d63c842a384e709ca13841a485d907ae1fd440b8e5120d6162c73f855f24ba3cfa728c4e509c2192c34284551ef50d261a485890abe3cfa6cfc4e709ca367a3e4c36b2a6e3c821b5ce51007e139c27087c91ef60dac29a83390faa1f343bf87f107ae17647c18f89029a3b6412992bc9f07394401f87c91ef60dac29a83390faa1dfc7b78ed924fe078c0868dd09edf078442547c99ca21394270841329321f221b5ce51007e138c270836b1f06106419b87d1105612ec0a08e189b2710b466f436b9ca2560c7b784e709c20dac3e587cd0fae1fc41eb85d91b250d2627384e50692153c2c44d939b26138c26f84e509c256146638cc9198a11cc26084f7085e533c381558589ce138c1cf8f591c320db6041836c86d73944ac18f6f007e364c27384e309ca138419c85090a0e14e47c49585073e3d6470c836b0fca1f643f8834907b23cfc05d855f085a51146e8558589c6137c27284e1198e3324662847309ee115c21785e32775560e01f8407066e4ba41f1c4e309ca031c1f1558189c2139c66b557faaf60f62abec3951c3155ee05d8e18aaf317c4112557788ea0fcc1f7863f279155d61ff8360a99300bc037407388b601ca612c3d5079a30929e9d4c927a633241e58cc0aae7184c30c8572aae30c1c31e8702a6a7168c9a9556f80ca55ba2c1c5830b0214ca83ec25d049a41f2ab7c56b06ad55b63218440a7334ddc11c5391a7324e44605860b19cd216e29f885aa72318249c8556b8bfe17ec381505d8c7e1c0c2ff8442871b415482e904d071a41623e7c7f30f9d4bde2fa85f30e0521960c6871310ca0c5a970c69709361ada80dc0a125ed3d7e0cd92e11ebe406c7f855698eca1efc18755678c7218dc29954cb8b4a532aab2c723261a18dc3098688aac70afc2c655618576496a8c8c023070144e66f383951d850d36309834c80eb44e4126919080e718ec220400180ea0004039555f8c1a182460b555d8b360e0aaadc353296e55662b38702a777) (ReplayFast.packedGroup 6 0xf5a229c4111e35008e22984e309c2008c67a47db87720eec37c817b0885008e3f8802308a61f6c3f0832f06d6138429a89c50fd11f8627284e1077210b467647db8fde1fc4229802306d6138429a87db06561fec3c287e102ea28c43fec6a309191fee3f8802308a61fbc3fa836d06d613842e48d01098a0cfc66494630fcd1fbe22984e509c233b41a487ef0c12114c270845b19fd1fde1dc83bb0de64eba3fac485090e1bcc9db47f3826e4d523f8c4532b011fbe22983d88fd30fac2b94453990e114a336c4e709ca19b23f3cf55070e3c6a3f2cab707a63542229c45909ca114c25d84c119be1f9c1a486090fc91f9e2728cf08fcb139467947d99a4a349c3048d1488a7116427184e519d6008c3ec93b908a51f6622c87d88fc30ee43c2842d069e05d435a848c8fb72f6c1dc46b58d4e1aac29943738b921e12011c7db08b20dcc1b5833f0fca1ad4270837300460d2468c87e1082e391a35ac34900460dcc3ed87e51e2a13842738d0d09c634a476e86b51a5e1a8c36886eb1be2051459b8de9244a44523f2c3730fca0e4c1cb93411be11f961b9836b067e008c78a83951c191f6e29a84e519be008c1a484e50fb61f762728c8719e11f6e304819f0a061c7c67947d989ce1394669437380460db41a484e709ca1f641ba87dd0fb60dcc69847db89ce13943ee87d906ea1f9469e84e11a760dac1a484df0fb634fc3048d308fcb139427084e7190e34ea3eec7d906ea139c3ee87e508ae336a3f2c4e709c21f641ba8cd68fbb1f641ba802306da0d243ee845909ce13841b98d328fc3107420d8f148fbb1f6427084e706ea116432583490fba35142d6858c8fbb13841ba84e70c1234ca3edd3930e3e1a8c0b785ad27751f661f184ba8f9f138c67a473b81520efa1b9cf7f08363932011c34909c61394270802306e61cec6b384cb1a9a35ac3048c871ad11cee27384e509c212fc1ba8d3a8cdb34c469e86091a7d0dce01184e309ca14d41b98cea8a6b13942708cec86e7008c27384e519a6008c1b9847106d60cfc29a834908ee13dc260866d0b92321c9fb466d89be13941df81810e0619b466f8cf30c1233c22f1cac10c122afa29ac36d069213947b38f1b080a337a1b9c02309ca138429a8ced08f211dc238802306da0dac1a484df09f213dc19f85e307660ec439d923b288a06146c58373006a35ea39dc4df0abe159c6c887028bc7137c1a9955b0abe364229ac0230977138c2728cea8973138c2708cf488ab1be41d884428047008c1f1c4e309c2116467a43d799c233ec3048cf88047116401143738a7a20046c7402380460d241b5836d0b360f5c1cf847708e20f642028f671b1e0cb426f84e11c060e544f283e30bc616e4366870307624e02011c34906d60db42cd83d7073e11dc238832d09ce137c270837f06e6008c1ca8e131afa380c1f184050bc616e42608d3287af0e7c1eb847106d60d2419f84ba87af0f5c1ec43e38aba18fc29943d989c2338a1ebc47706da0dac26f84f708ae0cfc78d8d8b1c2a162a1b9c4e709c2343426084571a12344c3048d1086db0f641b983d7070a0d2422a84b906da0d2470c881b06910db66f88f0306da1f943ec87f107c636c46cf8efd102e12ee7528f0889730f5c1b9845507b20e141a484b91be23c0c1b687e90fca1cec3ec87f10fea0f8c7848ed91b6112e61eb845507b20e141a48537066a1f2c39987f91b3e1fd425c84bb1bc237f225dc4e510ae364c7a244b99bee215c793445587b20dcc1eb8385069214dc27184e1073e115429a83350f961f44399882b1b3e12e47998df70976051477144b9869214dc1c283350f961fe43fa87cd0fe20e7c25c87db0fc23d8225cc38509c20d2429b83350fa220ac27184b90d6a37b41c28537066a1f2c3fc87f50f9e02ec6d587e11dd514d61a483d706e60f6422a839f070a139c2728df11e2a1f7477e87e71b620f8c3f787f90fea3c2421685351ba11f7627184e10fba367a3f3c39f1e2a0e1427184e10fc23c243fa87fd10523b3a3f0c4e309ca10b4a3f83751a9911561cf8ddb082e107472343d986e60f5c1c2834907b20e7c3f084551e1e105c7b944558a6e39fc2068f1487b30e1429b84e509c20f643298e7f1be23c0c1b684550fd11f861b983d7070a0d2429b87e11e1e381c19a87d50efe3bba3f0c3d7073e0dcc1c283490a6e39fc6638df11e2a205441487f70fc10f667878e0710ae3d221b9c3d7070a0dac1ec83a1073a0dcc7038f4906da1f943f883e3068637121b9c34906e61f9c3f787d70fe60db4706841b1bad1fce7a7841b1c711f9e1b5837306860d243ed841b1bae0f8c6cd47db9c1a0f8c6e4437386d60d241a187db0fea1fec3fe87f10fce0dcc1f1836d1b751f6e27287f31c06364c6fb8d9f0fb61f9c1b947f3868613943f9836d1e8a36ec1f187ef0e6650846c98f268fe70d0c3f487e510561fc41f18dc90686138c27084bb0282366a1f1c4e709c20f8a1ecc3d7070a0e841ce836b0692139c27087f3081a38347a7836d0fca1fc41ec80bb068637223f9c36b0692139c2708cc7102220543eb87f307b20dcc1b680bb068636ea1b9c3731bf938be39284fc9aff391c20a8f729a47103420d8e409a43166c29943e381760f621ebc3d706d60cfa1ebc3e306920f5c1ca83931c32206c29b8e0d1ef611c47288dd087af)) (q (ReplayFast.packedGroup 6 0x5420b1d3b50d750366ac080d58046152406c80d50dd212ec9f484b907b20ed437584e107c2058c21c89c50a660de43c280a907c510e606a83b50a6a008a0b1c0d509760f641da86eb0dce008c9e083750d960ee43c281630c3e10e40b6867701b2044a29ac7230e3a187a25dc4b90a69036625c83d9076a035437586e700461b8427284e1088a19d425d93c106ea396c365862307721e140b1861f02da05ec056842d0a2a353c5aa8d6d1ade4b2ca23801301b2350c14d9453196d12ee01180d50cea0ed425d871d06d512ee01180d50cea0ed425d86cb06da187a25dc3d901aa008c9dc85490d9250e225cc3d90a26035438f87290e4a3cf401143d989c6138467a80230a92035438f83d90c960ed430f802287b3138c25c8c8719f10ed606a80230c0e17e41da83d90e4a1c7c39684bb088a116437486e109c6057436b84e51ad632d46b486a1254a139427187a5196912ee06a83d90e5a1c7c39283b5004617e437486070dba138c0ae86d709ca12ec6b58cb51ad24cdc24786a10bd21e9614d82a5269a315a350c4e309ca0bbc1718b53244231fa2f4c6bb26c6530225dc0d5004617dc37492b087b313843e783b581aa1b9c37580230bee058c1ba85270d92179c1d84163877220543c240d581aa058c1ec43b18a9216e206ac4e502c6337c22c929b0d020ec4996848f02c6138c5928ce1191a144c2608cc301aa33a21d8c16308b24fac5484163876a4cb41da83b102c6138c27284c119d50ec627283b102c633ca1d8c3b502c6139425d8e7d07622c9a26fc87107d321849f843b180460ec4325836d0c3e17cc2fb85f50bd20f94311824109c6137c27286a10e06363c6c380cb07d2200c3d2822705d23622350c3b50976144c35047dd854a514a25dc16309751f66159929c8dc704dc238c6ad05b510de1608740886721d4217c7c706290ec61d883b582c614d21d8c1630fb90d262af944482c70d2427184e119ea058c0b694d88693058c0b694d902c6060426f802306924bdc27083b1076a0ee41968433085e27141b6885688670d240b183b10c761bc40c084df00464bdc0ba8ea909110f8e6648a9707a633f21dac6f1086e20521d8c18102f6137c38183b106560d3c27089c506da1ad21d8c44308fa0ee21b5c5490c3d0d260b1817b0df20edc220845b0df2058c0bd83b70886008c2fb83b51d521fda0b1c3490dc60f8c270816306d61e120b1c16307c61b8c1a48471086610b401184e10fb233242e494b90de60ec42468131026a05a43f987f52892175419584e1098a188c3f087e527e604343f3d27904311f96222922d1a86386c4de951729f51f6622d816288e313841dd836b86ea33221a4c471004603dc1a487d907760efc22a85f706d51f6601183e30fb2058c21684310fca0ec436787f48fcb1a8c01184df0e061b3c0bb848886931b8c1a447e18a3a14bc30f47d982c6116c1c280230cda1f642e48f3c8fb3058c01184df077e10b42a4861f25ee363c6c584071b011b8e22c81628d430db42e494ce8cdb153419f43e387c6058a2f1c5450c3d11c62e8834f077d114e2fb92b082c7058c27184e1253e33d21ebc39f0fdd0dae19685491a41058e01184df09c2058c3c283bf065a0de41a7836d06d614cc4e284fd08e21fec754436ba5ee17dc2f9817d087d058e011854900460dac2fb86f927d217342e881630a650db62a4802286d71be440d881082c717240b18385069213f426094ce869313844e2416389c226d428989c481ab058c36b87e080470354011929f01aa008c99b802307ae03541b5871f0e521a041b686e309ce05742618349194234e469a8453167d0d26273834901aa1c9438f836b0e5219b4011868106da178c6538d4b17761b8c0ae82af2a39178e273834901aa1c9438f836b07ae1ca433684c300461a041b685e28cdb35243048d468bc71b8c273815d0c1232945a2845385de2bfa1f0c5210a4a0d3c42b436b86d6035439483d70a261c7ca1c834906d60db401183d70bc61bac06a87250e52144c1f083b9069e0cfc2c287e719850f8622983b9069e0cfc2c283e08bc703541eb836b09ce13942f1866d0dd61c94394871f1a7a35c42898d2507a62afca1c83bc8cdb008c94f80d48bc703541eb80230692139c272866d0d4218242f184fd246613040b68d3f08a61e122f1c3490d42182433680d507ae008c27384e50e521c7c69f85131a4e178c22983bc8d43139466f466d8c9603541eb80230692139437584fd27d612fc26087d90cda17243f285e38c9618242f183d31ae5114e6918d7f08e2114c20a84091eb9114e72083fb1c790fae098802a87c3114c7bb40d589ce138466b83d700460db41b583490dc6137c0ae84e1102e0cbc29a83eb138a338c2b98857086e0d3c35a853306f21e140ba81810152122c3818a970d4233f41e98cc907c239ac680860919fe1c9c64980d515fd1a8626f84e10d421c8c680860919fd215e2b983b9077e0de40bd956d0a6520a62e49462902f13942708ced07ae008c40888170df2206e37983b127fe10fa40bc0f7004620441a7832b07ae0dac270843f0de218fc40a878506f22714299481582ea0ecc2464811887a10ec0bd86f9077d20060cf85048ff7039c31d94508fe34d9418947efa32214ca3f4c71f253d1f86177808d1ed90f5e2718349004612e494f87250e3e) (ReplayFast.packedGroup 6 0x501a5a4c493095a12945a44d3f807201048214d3d8346039a69dc4af24e60bbc99c87be8b2f165c2cc87029a6b0e4c1cb9046844315041104d318a9217dc3134cbd8b6a169c2994c85969a32bc6ad93311ac52c2638d868e94e732f45398b0905de3212539c2e114e5349e28b947a9a4b17dc1f94d238df21bac3474d218c261864299422180820882537cc3507a229ba15cc7270571344e0c7940e882b4e9420a90990822429a20ac413082a4692055c309015602240c24d1185e23192684c7370dc10ce61ca803b067133b601d93ac99d718ec21f4cdb858e43a21f2c08301250dfe1f28260814702a4051837e99af0e548194cd3807614e42aa878e996f0e1c65b4cc78fc640fa527ca51054a293a65bc39520a132d61cf9438994f03dc31d845b087d2fa61538be8994b1adc426c84d0bb5328e7cb93d698ff03d492b4c578c8e4d6a627d56b07e5161629085190b092f6e2a68626979f093412c825d20f52f365e6824b04ae45225e6d0a7048e42125ddc24117992dee8df841d23412dae31e956096ab0b849934b5382420ba40a444378e4e10da580c5170a4e189a574c1e325210e465748b0d29aa2c0204ac083028a0e4404a4b45882e3b325a0c03f26e9004600892f6967f13b49bc4ac18a3216e24ffc9a512160abc4ff4abf8e1a048c2518f6c8f6b0b8499381210f6921be247886c83f316fc0de886f03f1268628a85210c4d09fe173827e920304b4264815290df1eac13e42b98572219e31e868e90af11cc1f6481f9f46240240dd2c11735205e2e89444902b180c91348119342267c01548098aee079a401c38502791fee06595788feb405c1c390188fc70e2c8d647a38df254d414b475f8b360e02359c6b320520e1c81546b3872a0e2c8b84593aaba0e8a186c7e104c50be683e914f049642d217bc03903721de404742f38a8609cc2dc4275a2ea461c203909084e7147c28b85868383149428e8586836714ac28e85b8827b14a428d85b881f350046f284cd263603e42dc85290a563d7a07cc51b0a3a3d7a061c30701f24b7c31e829480ff4dfc0a740039db63a243af824106420c141838003058e3a8ca1d8da71e0e00e403f8f1f1e6e3b0c71681d5027e031c5e781b080ff000c1638ea31b4e00e4183830528763c1c41b877d0ec23b7c7164003860a0c1c0018ea32876369c783803900fe3cdc3f18e2d1e3e1df43b08ede80ff0c1c18280031d4650ec78383271b4e00e4437875f04820c846c582f91d8607540d887750efa1dec3c487550f7207b40f881f703ea164c0d981c104ea09cc006807f018608fc2fc8f1f05e604f40b3883d061a1acc17a42f385ee023c17986b3031a4a1a0d9c3211d860754182830716f5000e3af824106421e8c3fa8ec303aa09bc0d9850900051fd63d187e3007237ba3f1c75f048206e441b857b289a3c7a3d2c67b0b191e8e3ba87a30f124aec57347a38eea1e743af82410a22089c0628e2c8ebf0c84182830706121d7c3d18edb048e2daa3d1cedb0ebe0b1c744475f860a0c1c751946d28763c1c9538e2c8e7300dc09f80948dc315542be46a18cf24c7a29ac0f5060e1c0c92d8299056a0b543d1433d9666347c2578d18864715842c4407d9c1e00e419186a10bca5444707803906461a8419e8f170dc2372c03e85e50b1a158473c81d51da219ec7c2938704ba392219ec4ef0dc2372c707803906461a847f68f351c0a1d7c7078f5101060e141d3833d01261d343eb94571d2d0cf627484ef016e1794a054323867a3c5c191875f1ea10c8e3708dcb067a3c5c191853f285a3e12191ce0f01061b846e5833d1e2e320479a8323007206d43be8e490a6a003402987a5285a1ce47c247a586b650a412247398a6a0974a0f433d8dc2372c70780390a8206d43be87d300fa3b9419e8f5080fb13a437d84ef0e723e14a458f63080e0fe403e8f751fda19e4a844739883a392219ec7a506791b8670786e11f0a1ce43f18f508fcb02ec5d947e38fc61d7c78b47e39d2e020429f803901761e949d688668e731b847c2853f1c1e00e404187390d42075c73c85610fc63c5c1c786dc8fc7151c3e7c5e50b111ce604183250f9e00e40da87750e721cc2370c6e10f9f13b4277804d009e3de2370ce0f0dc21e941c58f508f4b0e14a4146e19c1e3a5c040948b1ec60c9c37087398a6a3922370c0390e721d4492546dd90ce1f543ab924a8daf0e1c3f18e3e8a6b031c06285348d4309140f081e303b23b446e580111f0a1a84724835b04ba216c329810d1ee91a862f685eb0a6b3adca508f628a0f1c3415588690f824cfc3df44bb89764214202907e89771074203915a8973152ca1c41c3810212e42848507038607ba25cc1b508721dd4286878903dd10e678681b484ff0a8410e86990e0e182c13f886b0d710fae0cf811284ff1e9c3d9827e87c312bc0c593c6876b126c43c436d893a4ec20aec81f1011036618485d30e05035638f932c80470364011845909ca139c06a8cd28047035427384e319aa0db406c843907c61a0406a80230dba139c0ae86d709ca0f841da8ca307d62d0221cc4c31bc90fae69f8d310c0e12d41778c870c4634f436a85e9054a313a1dac3b500450f8606c8023033e0f821f1c71f098213f21f0d23309fe039c365861e826b04d41f543d9857e189a1dac5f70be64ac20a8c12d0326))) (q (q (ReplayFast.packedGroup 6 0x267276cce0f1d8a3b641058edb1dbb16f42e189309db728bc76883c3143d3946195832f0c5a18bc7284ed993ce0f244f54ed187860bf44e78df129a6282a767c3c314553b164fc89fd079e275a761c32d065e1234a2e84849d6f0e9c194832b216e10148544ea5914a0f2c1ea89bb1bc2272a751c6e924b50996296802911422674985819d057a49e413286e924b608fa74bc2af26613a2610b899c9cff37846eb4df186560cbc316862f1be139f627284e3142539e610985b89cd7084c401496186560cbc4b0922713e52266195832f1131399e108899c9cb71fcc4cc4de586560cbc316862f1bc93946509922712d12a2654488309c9b085c45b429f853e5192724c3fd23ad391e1fb90ac957f0cac19683c9180626ea2f8c2ef157d089e2f882269c83064c0a78e1b82e6044a3b9ce1b0ee6271a71ec2fb060222844974e398b7a16fc4fc8db1125d1dce3b98447137d386e3b989bf0892321c4e74773888a1dcc4e04de9871e46ba65bc3d3116d2fe615e929c961b283c1ea88ac92a7286410b88ae927316fc4fe41478312048c0a348cb8d2e1c3435d4863810616540f848538a823b923c6d159204a0e3c8a7477386560cbc969474b82f21c0a113c0cb058e089c3c692aa8a6304ac16b44cb9c0a10f4265922289a300e4041937088a3475420190ae835f06bc194832d06cf32dc8e6838b208d0c7e109899c83df2fe458641af835e0ca40f7919f1c7e1f543bf831f06ce14b428d85b70c4d0d9e8dd885321410c7e194919f065e46c418f91bb080a276a18fc52d0a36189c19791b1065a46a436791b71bb6487a0f7c1af03de0d9c228825904ae134412b82590a5a146c18f44d18d9e432a228c9430b6e232c196832f12a60ba41778939133a1fcc34084d686cf07bc0d78329065a0cbc1b38943119616dc4a982e905de24e44ce87f308a237441efce7723b90d9e12b825904a206bc29680290a362edc84890cb0c4a0aec11d41ef86520cb41b381ef239a38fc3ea877f257a095c85d436786520cbc8ea8e3f0faa1dfc95e8257217d07be0d781ef127e096412b89b70a5a146c268831f8c4e432a0f7c329065a366c0f7825f88c60e8c4f141ef8652477471f87d50efe4af412b90c6835f06bc120832d257a1df43e98cb71c7d06be1948241120a07bc3ba81af037200e482341af83de1d34194832d239a0cac8e285230a7606bc29f91df23c2179482392771bba020c8ba861b29ae04f4643930b070a0e9c6d880931bd227e20f7c329065a47341b385230f12097c29d853f23be47842f29047225e49dc04181ef22ea07cc98594d684bf0ca419691cd06ce0cbc8ea832b238a0c7c1ef930b2216535c2ac91750ee617ac2f891e104be452a1efc78903e6218c89743678b2a44ba0e1c0390385090e121874b0a620d9c70d851b0a46162c1b382bf07bd386e70d89051c5b075c88c4e1b83c624121b3c90506ce2ee23a5c9050e96386c1b381e11ff10d9e1968feb06563fa428d852306cd386e12182b51f911d2e12182b507bf0f7c482832b065a46048be950b261636c4a7643df83be24121b3c5891bc253b2121c32904863f841b389050652078c3a591de86cf0ca449f852d005208ec8a5824b215d090e1218041127e0d9c70d83df048e24140f1874b2371386e020824306ce24140f181df03ae1d2c8c7828322311d2e28d85230b12162c327c20d26162daa1efc51b0a460f7c0f181d722be439c2c4820d26150f7e195864f22a10d9e2968029065608ec1b3915107be193e92a832d22aa1d2c3ea83871c7d0f7e0eb853121cd0d9e49f824704964282121c93f0a5a00a4121823b0c9d090e1218fc90a82010449f864f06560cbc91389c1065a3fac7f78fe90a5a00a418f8283047a3ebc162805313860f7c1ee833b0f961ccc39883671559090e1978fef127e14b4014832b04863eec11d823d244e0b144e089c307ba26fa492c5bf0b7a24946d889d69c331bc4373868a9c27432c20391fa8b271314012832909a2164a262c4c51bb5383e195832d18051ff6196832f0ff93836222953a9c0f13341d1443d81ee10f26f0c32b065a3642450c20b114137466e88de111e938162608dda9c072f3c5e64dfd8516074221ec32b065e116421e49c3865a0cbc4bd87f3138537de0f18f989be325b49138a149bdf489c4af48999132489c4574a3782d249e2517cdef145e1c5451b4def8e1e1c445154ded832e0c72450c209114137866f08a329bd30f2c1ea89fc9bcb233c91388e49bc3125c5134ddb865a0cbca334dd787a20f1c4fc4dd19ba2128c2578a1e9ba323b424a88e89b97372c25a84af1415372e47084a711d937260468b5291430834450476b81b6183c3b54dc5a36646f41ff91a29b77130c6cd49af833e55524d2c63b08ae4fa2450cdb1134a26bc1e688a09b631754195832d01660f026d5c329065e367a6d3d1fd080e43326cfd1f723ba10149024d9b825a4f126c9c15511c136462e483b89b1f02cc9174d8b92c6489c5014d898d2e3a9c3838609103a500a6c3c5ff07d9360615d939a9adb35b45d84bf985de0e42586c391161a2fe26bfc4b5166d35f61718a7a9af709645e64d738d9a1b1c3814d71873e1e126b7d09522f2101c8c54d6d95ae4cc45da4d6b8ace191ca224d69837a43d26b3c2b725cd352e1e48b9c9a8f11643404d4385c6) (ReplayFast.packedGroup 6 0x9fe19781a50b2612c44e78609070a14b428d80250c3e0ca4196827f23ea47941c7838c84ff0cac19792270b26273c0d28385004a134c4018e7d09621c1c34c82fd1bc209fc4fa8a13075a20ec2e1892d1142083c17188b3031a0c4c1578912875b1824383877310be21ac9ed93cb05364a744ce427f8962182438382fd04ca27cc759883f0b862074495886b27962282132c4b10d320ed20d2c9cf0b261c1c34c832b065e099413f8dbb075a276c4f186090936069491389df076b0ed4262c81d0d6d06961d689db0b26099413f89cf0ee636ec4f1895f0c5e13140d243ad84ca192413f43138c121c1c3b983130bd21f0424d88611ca24fc213fc3ab11ad099613283ab139e164c47688e108562674109821111e20f544464265938e09941d58d931b36273c2c9852d0a36009430f82c50052182425383ad047e458c89982c7237d0996196832f004a099426994490dce273c2c989db13ce10ac4ce802904fe0c7e07a80df056e490a13fc32d065e009413284d328921b9c4e7859313b6279c215899d12be09fc06f894284cb26fc24784c704ca273c2c9832b065e271c18f862b27010c7e247831f09c21824383869905fa20ec35bc86b0d6d0c7e21588a106560cb4197831f0fb61aee76e8939124d0c7e18f842b8d3206446be4265875a164c4e787730856099450a8df1143e25b4262ccb702ba0ed2132c3ad04ca10ae73e89cf0b261c1c34c82fd0ee622a45058a071406258c35d812513e210ac3e2883d0b8624a445082e309890eb64e785930e0e1a6417e877306560cbc9138e7d075a22a45058a071406049435d89f1085620f42e1892911420b8c96d442b906a20343dd84f5266a056c1d3842a8d77383c6f08b0c875b0cac19792271cfa273c2c987070d3214b428d80250c3e0bf419686090d7628546f88a1f076a0f743dd91f323da20f41d68e3913f2378451546bb86560cbc91382658d76164c34c852d0a36009430f89cf04ca29ec0c781911cce22ba132c2c505c60b9c13289468d7739f42c9852d0a36009430f82c5139e3c8c35d82e305ce09944a546bb9e4618b430487070d3229ec35d818f032221ac45988a1282a383c49685c313e91926194832d1c0d164e01289d289c70e8c4f744c5854a209221ac43d14390eae01289d3137e14b428d80250c3e273c174860906520cbc96e436d8fb62802146c18926d100964e78773004a38146ed848f051a0db41d58215042226740c482e1055e4b6c6f88a2b085f15dc92743ab851a00946ed848f065e2e5c70282c50ee60844462436d804a1ff40ba832f172e131470288ed11b60cac19683c307762372146c025065e2e5c2628e05051a23b446d83d111190a3601284c51bb6123c70289cf0ee60a341b689e70e22062c47e88310eca4a844a18e431db50db601287fd02ea3814195832d0776375c45b83c311550a3601284c51c0a282c4ed83d1115900962c9871f265a164c98d85b7105e273c247836d112a00944f588db063e0624170842f034b10f44ef402586da123c2c9882f0d3a138c17e89cf06560cb419780251b62228438981a513fa10f41af8eb3143227343dd862d075647a20d2c20d004b0db401285af126100961b6848f004a0b140148593263604e441782fd139e0a344788de51bc223742e1883f078e1c4c446899d034a5002146c89506da123c01282c50052164c98d8139105e273c146899d03120b8421e89c1085f1c4c43c842f104d0a36194832d0d024a740d282111176246c985808d0fea06f415b8970834b4a740d2830309d214b400f80250a46378410b85df016a35cc0c2828d086a192244ac36d091e16dc417869d09c60bf44e78a0f13b622a46f089f11d661eec10689290b8620f41e387131d1222b21b6c48f0b6e20bc4e7832b065a1c3c1b688a9112a16ec2de83b913e122a64e7832b065e362a44ac9db05fa0cac196883f112327c460183d311590db64e7870f091e164c2db931b105e1a7427182fd06560cb4197836d11b63794265883d107e1eec46e88790fb62392265c32b065a16ec2de83b911b90db62ec8593105e273c454899d06da08446ee84cb05ca0f4c44a44cb865a0f4c4488577198d0db62db869d09c60bf41b6870f06560cbc492883d0c5a18bc6f789de86db1eec265836c91530b84247882f0d3a14b4194832f1d524c9c3e287690f764bfc1b6840925b920be2d78a230b6e278c195832d105e300c1e289f4905f278c1e988b28b27164c4178215143e22cc6f083cb13e920be497859311520c7c73f8773260e20bc40e8a2f1d6637847264a2f9cfe273c3b9832b065e276c79189df244e28bc4af4e7f8922124c4ed4e4d939e1dcc4f88f231d8924be454859313ce39344e787131bc227e476885c3041a24ba726c9e7133a39fc72648a98b5a164a44ace431129164e4e588a90b26287c1e489f51c1e0f5445945938b26271a65bc3dd26ad164e4e7877307aa32dc70785930b7a16fc4f889271e4612444508ec592c228be15285908b2728bc1ea8cb70792164a6c5c62d0c5e362a2c9ce0f05fa273c3b989f11e4625843178ffd0b26237265bc9cf06560cb419788ad1e4622bc1e487db115522a676c8cb713ce27ac1ea88a8996f273c195832d065e3b3c7628cb7141e28ac5118f230fb6286265bc3cf196d3b7e1e78a1e9d9f0f147674edba60a)) (q (ReplayFast.packedGroup 6 0xe9c7b58009004a0cb421e89c31376235c4e083b90c5a16ec9fc40298052273c194832d06da0024296851b0c3e0eac1d4832f04be47fa1d4c025065a0cbc6e88dcb1cb5097e12f831d0a5a146c30f83a9074e0eac3b983ff1b560cac196832f0782117a1d5c52d0a36187c012832f087a09fc4e989c32a7e270213fc27f139d0ea6195832f0752105c20291ea87530cac19783b48013097c18e852d0a36187c195832d065e00241d583a90332140c37583b9075a0e9c1dad1ed07fe47ba1d6c0252586260a1d4c02900120eb41d58d9b063a14b428d861f139e0cac196832f076a38f450f849b2a7e47fc50a83a907831f6c4dd43b5805200241d683ab1b360c74296851b0c3e0094195832d065e129c8f791ff074e26ec6f08c0307761f6c4e6816d07aa4b0c44e43ad86520cb427143ab8756002601289cf001218244cc831f825602460c9814e8013097c18e852d0a36187c014831f075a00fc195832f23da1dcc8fd813b065202447fa810d103e4164041803f074e38fc36b82530f961f5428687330ec60d2c00480dc81230cac19791ed009e416404180bb01210eb6296851b0c3e0cbc862831f863e0ccc266831d0a5a146c30f89cf07820ed41ee83ac87831334247832b074e3cec1d48a1f079216c451143a98752119c1ee89d300461dcc195832f0e0e4b84439886b106a20ec3178df107960f249838899133a085c4a9922712e10cce01489b6863f00a4012832d065e0c7a12fc029004a0cb4197833304be0c7c12f8333063a14b428d861f0052273c194832b065e0f0430489ef144e133451983e923860e9c5008e0f1bc223041ea8a3a87d31824195832d065e10241ee8a1d0fb63adc50043c184be0ccc296851b0c3e00a4194832b065a0cbc8e491db076a0f741e089d70fb6277a1e0c52d0a36187c194832f23b60ccc12f832d065647241da83dd099a0eb61d68de113750eb64dd832b065a0cbc70787db115e0eb450a43b580520cac196832f13c627d42668e0f1bc21f6c50f88b3075b0f544e6425f86660c74296851b0c3e00a4194832d065e366c1d591e504be476a1d5c029139e0ca4196836d8c12138a199c31d0a5a146c30f89cf06520cac196832f06660eac1d683b50c1223d4a4a849d23ae471c1ee83a706da28721dac329065e47948ed846311d212d4a4a43ad8a5a146c30f8025139e0ca44cc898b0c12126c8f243ab8a5a146c30f8025139e0ca4195832d065e1fcc3fb8999130618248e443338a5a146c30f89cf06520cbc199827f23b50cce296851b0c3e0094194832b065a0cbc19991c904ca135c3f98983131e383c6f0838d913a0f544c94265804a0992199c025139e0cb4197860913321fcc51384d707ba10d218ec52d0a36187c194832d065e0c748e591d3081242aa18fc4c70fe625fa18ec52d0a36187c196831d065e47cc20390bc863b0cb41978405083a42e2132c43d13820f744e14029804a00a40d2c461138500a60d2852d0a36099430f89cf065a00a418e839520aa0cb41978405209d0c76194832d23a609fe30489d2805309940d280290a5a146c30f8de1139e0ca41c3838b04fe182482642fda56e414c1c3904884ff289c1af8a0084cb16bc014413d8c5e0a9432f40299396200c0148025139e0cac1968265078a0f4c09e8c030422082c46e899d0d7627fc48581892a7904f6195832d027a4b140ba83bb11550996267937d079e263a09ec3d3113900a61c2813d034a00a417e849904ca09fa17ec6a51bb60bf4368871f1dbd0bf60d2937d1bb623a4259851b0d4a4bbc962816905fa26744e7852d06520cb43128e092a4625a415291832061099601492c502d205d40b981a507ba0994189c71f0a050bf6390831d1c121b42132c32b065a0cbc1e78a1508861be41e083c513f100a66ed80251316069424c80250a5a00a4195832f04fe0f741328987244e08fa13fc329065a0cbc8f891d7071e415a132c1a509320094194832d07ba261c1329157239e46ac69f833300150996195832d065e0d7c3ed8982834b09946f089f1042a0692132ca0f06560cb41e28890834b0f1c4564025834a164c13283ab04fe00944708dbb140e127c1c2851b0a5216e417e8de1133a290c4f8427f804a164c4e78707034a099450584ab070a282c3b9827f05fa267213fcd4325724c1a132c9cf0b260694258827f04ca0c4c4ce80251cd50c4e2158df10e0e1dcc21593cb12da21c415283e885fb146c2948e7884cb273c01283ab0b26069413f82fd1b7614b428d861f06260994735899c862712c430487070d320ca4195832d065e18b43178e5112ca049418991c90fb62582132c4b10c121c1c3b993cb10e221849f882a512d210f4132896485fb12c438387731bca233c735899d054a137c9e5427f875609fc17e8d9b11ad0bf61c6827f06560cbc91381a50b2612c44e787070d320eac17e831f1b76239427283ad107616ec195832d0772132c46e88f10b860834463431f84fe0cac1979227034a164c25889cf0c120e1438380250ee600a426e8ec3063e267421593cb142a21c443093db055e245a1c6c27f065e164c4e783ab00520cb46f28dbb289237c4215899d063f1b9c18f427f84da06942c984b1139e18241c287070d3214b428d80250c3e0ca4196827f0c5a3944092831323a60d7c4b08de102790c4e1c384c52669) (q (ReplayFast.packedGroup 6 0x1af43fec49b11bd1fd600481a721aa06a416b8175262a1bcc34983a9058a0c34297851d0a5614943fa9101051a26a43fe899f0fde43ec1af878513451ff61cf83a121f643dc955929725791fd61d484b509462812186c21106191f6e10e90e08d8306a40d3931505ae1bc499146b782d649e2355c51d0a4a1aaa310c84d279d132e2478495122204b40a9430d84261b0435b852f0a3a10dc18681c10c421f6c48f891d11ee182c26547db8a3a14bc31087db0f631ec444947db8352069c6bd8bcf20bd1ec61ea894e8ee706a40d38d668d83274448182130d824a7428e8525003a197c2c387658d0a1a0236bc3d3120d1b0621b830d127a0bc410988d50a3a14ac35dd5430b711ade51886b70d76253435fc43706191aee0d482e705e2263429888ea8d6f24540d3821314521a9c21b8a2d038215dc88146ab886e161a353c9150a5206a40d381bd1ace25aa335c2a325ce25aa32fc1a72a2d0c360d482bd1c860c32327c2b50c9306a40d392e68c6b0afc4d845819a864cec2c043c3878628a2306c8eb05c226322f4d4e310aa5232294c921041614a22e1c45727d916ee0c694ea8a532484294820d1372228c1e689c88b27069c2c1cdf71f1d0f661ec82688b0322c41d4889a8a5b0b8caa3452981661754aa8415d82ba21e2291c1d9207d146e25f932c8a1b46fc126914489eb1a8c36844e38946232a26fc1a90a3a14948a385e50b0d132e0d48bcc875304dc1d443d98a3a14bc1ec87e0898b0b0415e8622890f1b0436986be88e3062c25794b088cf1bc43748a3705b5118e2ea94a8887b19a433a8702886b340459584a319e910ae7cb8d6b24b50fde20c840723110fa661583d514d50f0637c86eb0d0d0eae31c856c86f34c0c43f8e0d1c2501cea09807286db010c03d41af80124d4a039c009035e17240bd84ef0e460604653956b00e60d3c15d82bf24c218ec38181750b5e0db41bc935286db168c16b86ae835f16bc2d881ae8683093442d432f88220fec8eb432b881a102c1fb91da853f127425a84a91ae906be64381af0b9202c4056818109de0a7c337858106b20ee42cf8380853f002464381af015a16ac2d18381053e0db4ab3429f801217240568723058202a405985a307020ee42d58c8709b2176415d80b103960afc14d818102f605b40ba864b09de1c0c14f86a905ae06a411d92610a66004c2a794bf068a044433e832b2aa63e7c834853b03ba51dc328429f8e064a8c1ac41af8b62002414f837907560cbc37886ab0d4e160c15f8723035e1a1c26e8340876b0ba460243ada1f60e2c80a434182ea34c424341af80120a7c1bc83ab065e1aac3538583057e0b0435680b3057602c40e5829b015205d4222810d0cfa137418e92cb00260d0419583b5075a0e44a8b94cd035d0ed626e89bd1e52545ca668d6c875b12a4a8d8591035e0f44528432f853e1724391818109de1c0c31c832e875700242e48723030205d427786a3091a1c0cab5863926190de614f837906d90ea60d4847086f30054054817b02da116c039925127f90db6292832e866706240c3889e865f1724058835907710a7e00485c90e4602cc15d80b105820afc14d80a9015a06040bd84ef06ea0de41d98c8700e60cbc38186390c6e19ac2d585af0a664d9c71d836d0666062c1d4829f07560f4445f869911350eae0138015128220444ee897d13da503c4ae43a9920e0f444474333835225344f288b5011a408a14fc3330e3249b43e087bf0f5221641c6893312a225d414f8a1a871b12bc35e432f801205ec1d98073190e0dd42e4872301660aec05881cb05820afc14d80a90de21a4c35186ad0bca15b42d586b51c760db419786070d0e111408695172a010db644588eb11a6234446488f3119a344c471432f865e27944d58a31031212dc9b4432f865e0cce4cf83d1113d0cbe0c58d3b065b27b41e888be86570cac1968d4f177e2ae45f28c2b195a314c0c382eb2a4e0a7a196c32f065a29741e88be0865f2ebc1e88a56865b0cbc1968d1507a22ada197cc9b07a22a1a196d26d0f821ea4196946517d90cb614f8c4d07a229da195cb4b15ca2d1c57e8ad915e22c4c14f940d10590c7624684870d461372121c17b0225085e10b82ed05d62d4210bcc2f05de2bc2107cbbf15b22e549988bc4835f2dc45d78bb5176242045c940178a8616e2004c773035e002422e89c7002e2afc752401faa323e7a00bc9cb002e2414196801f063a0024195895b114a393c10789bb124602842e181bd03fa1e543c987a90f7a0a0441689c1134a271a00fc99d042e229200bc773002e007c05b807b0486002422e8ea5138d0cb64e5864f00110ca631a8cb6863b0024643831d0012007c00b807b120a271c194843713390ca60048773137e0a6c15482a3127e256c96c80f50452327c4bd930511ad0c7618e890512b60a8c733431d8536002428d85230c7a0c74392948908ba1624347431d8012271c5b5930b1b6226ec10783c913950a8638d94de84ff1f5ca2b42658f621dda12fc70b09e9069630682ab10c9002600485b7066500a631782a127e100961ee842902be4b92004c9bf04be09940148009004a069426b425f84fe00a4004831d0a5a146c30f802506560cb419791ed074e097c26b87f3131e260c6f08c030719097e4e789d30e0e0cac13f852d0a36187c19791ed063a) (ReplayFast.packedGroup 6 0xb8c01b41f583e207dc186852903e608641868e3b0a3a14ac2dc805112f20b8c16f8a2503ea25420fbc91f05c623ea0fac2e30d3a4d2441387c7105a193c4ba41f1861a266a028c12d098e4fea025c00d00160c3402589b311a625dc4d581f10a5207cc2478495095626a44cf812d0b6201420f8c30d13661c2c34c88ff0a5207cc0d3940710e61eec9a489a9025a07c40fa910127f6076410c85e5237907d6186851d034e0054263899f03660d142f28395209507c628e81a7207a405481d8cb503b24e7a025c00d009623cc5188191123e14a40aa8093147216fc28e81a7147232d457f81d921f5047e51284911421012e006870d023e1efc42c804b03e223ac25388de83e31c3408f87bf10b2012c2478154832b14a40f988c3122a12ac2658907032a3bea08fc1a9034e0c44990829b0cd62452025c70d001a002c02586bc823b23bc050c3cf11b1012e186852903e61a5c34c8989131a2344096804b0b62131c028d3fb0431012e0c8870d12fa06cc1e882150b0100de4be83d111350036005830d0a5204ec71d89d100a200dc0b08121023e04744bb88fb110a263473a84af0f7a1e4c14686db0d2a07f40fd81bd037e07c44aa87910c9e00340d58936806f0c34005813b1c76274402880370f8a21cc0254037861a002c09d8e3b13a2014401b87b30f7a21ac025ce7512ee26ac34c870b071900de3dd8769061a002c09d8e3b13a2014429481f30a3a14ac0d380a1110e23fc4bb89ab1d1a4dbc2578f3103d2012c42e8457006e03144d482190b7226b405b8385079251a44d1874d06ea1cc40df90fa814306a473a87bf10b202844c684af28fa181c1348bcf126d028612484af096a2822028c9d1061a002c09d8e3b0a520ccc2378051036607d425180a1131225dc4c88513031216fc57f8981079a15dc44d8fa1132907d629481f30a3a069c292910103b246f410c8fa10b0d028625a89a7094612d409086990a521c340c48e750f8a1ef43df87c30f6621644288e8d26de1ae421281bd03ee07d41d780a10a262882212c385034e43ec126839d06c243da1d7c7ed0e1a14a40d481a7037a07dc0fa80a112de27ec62b84e71d920ebc50b842528290286294870d060207cc0d481a70bb6008c2bb94150e7a086431580e91f420a644b940518a52220c47f88fb12321c340c48e750d3204842df87b504921f143de87bf03d612dc25187ed0f261ecc42c890712223a34289890909ce028476483af20362bfc35c941500a214dc2ab446f86660c3409d8e3b091e11bc34c85c1049223fa2e0c48f061a14a428e81a7036612fc65a828d21f644a44d689a903ee0764384862088df123c186813b1c7625dc4c893270f8a1eec42e8989097e06ca199c30d027638ec19988fb042a0f5e0d383a9803a1794a8b4333861a0ea4199845707ae12d44d343d787ae23fa22bc30d0b622092199c30d042a0cca1ebcb530ece1d6429481a7042a227c04c80bd03ae40521d4c7290492123c996432d834e17942d89517120d092673a87bf10b21c346a14093842a16c4196400b861a14a40d483a9262a0b5c36086930dce046c0b4812b001626cc48f8975144a23cc1518189037a024c1eb824908d90f5e41088270f521f1c140926d062e53ac50d8a310e2628e428284571479092624784970a0628c2049c2c50016247c360897503520b5c09588f306ba14a40de830d034e092486a901525564ad404942498016247c360897503520b5c09588f306ba14a40de830d1366069c1758249201e051404990db0eaa20bc3be92bd21ad0926005830d03520b5c09588f3058a247c360897506ba14a40de81a72556165404287910eaa024c1249010812714742958039012616e44f68215011a22fa005c30d03520b5c09587f510061b04406882311a614a41d488e7037a05a408d93150dce1a4c162800b06ba0f5c28188eb092a20b49389334801706a40d3883111a60bb429488e70352069c41b80390ffa43648728081257614242e0800b05ee11bc2f7879b104d1ff601c81a72556020c3fe90db105e435c95e838f1cad1ff63fe88e6906f239c3c887890eaa1dd441b882f0a3a14ac0d380391e3a024c2dc88d90bca127c88d48378f121dd43c887550a3a14ac0d38039257a3c74049910f0bca16e2417c0150fd5208e294830d03520b5c09587f510061b0440681bd262a1a4c1d482ef1352128c41183d70352069c4178831a022403c80c8595010a09261249000905f0bbc1788529007220942d88093135a1d542df87090efa3c7441b8ca4904b1474295899f0b72023410a889e812714a40f981a7070a16c410c80b728d2024c04190d887af0024297851d0a5614941eb482380120bbc1d489a909460bc429481a905ae04ac40186c1101a06f4162852f0a3a14ac0d3852521b640740408039104a1dd43be87890eaa218c95d885d2226170441187ef0f2e0e142f78092904b069c80e817502d214a40f992bd1e3a443488d85e52852030410c43d987b20982406c95705de2332401c8ff05de230a3fac30d0a52200c3fa81bd1019200e0d482d702564c5434986c10752255c4b3880311991fd60d381a921c20c3440687f51023092c832480d83520b5c09593150d260ea447f89111186200e0c484a326d11fd618683a903524c5434982d702561fd446988e70e1a0a8c18887bf10b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23ec47f891916aa1f143dd871f263a4fac24784c1121a244443c8459121d024e10a821100a2002c9ae81a925de069c00a81f10142123c26087eb0d9e024c4cf89e912fa27844ec8b5505c21f14825905f0ed210740a340a183460c4c0054093801201440f8821100164d7438f81a925de14bc28e852b0a4a1fbc04980a1263a002c0d486cf04d1024e0d38093075a07643f1409d80a2065494e809d016e149410981f5003a197c3b2928883eb002c0ca85b704261b5c48c4195816e0a3204ec0b7013a0a320c8c529024307cc10c40a1814225dc175893681430b84172893a813b14a404c8051253a0a6c35f8213013a0b944a788f70ee607dc0de8ea10f2a1ea41408d471289027600581a925de1afc04e877312a9027600581a925de23ec49b8529034e06f44c280db048e4182028c1a900164bbc02880a1013a263416988ea813b028410880510352002c977809d07aa226c44582e51c86224a04ec0a1006e01440d4800b25de264447782e5013904762bb84371179028601b80a1135a06544d540a1806e01440d4800b25de18342db811d014223ba08ec2e113220f3c4be40a18b6e0282028c00b03f60cb402885af001625bc1e785b712b9014619681a900164bbc028811d024225dc1088213049104860d4800b25de14a409081bd11f504860d4800b25de04844c883cf009625f2090c1a900164bbc2948215113602641a2411d8352002c97785290b7e16bc4c84051801614a402885bf0b5e272204ece43129d01460d481a700a2438410e8121059e0b34294832d03221384180809d023a07f43cc81f502ce1c441998271042643b431a893a83eb1e643cb816704f21b9208ec32d001614a404c85b70b5e04740fa83cf117107d610881f4823b267c10888a6813b06a40d3805121c2087410f8121059e14a40f4832d09c20c0438c9321068a1ef404c809d107618ac0d3800b0b6e16bc08e901500720dc4444949286e3069c7318321001612b41e791011172253c04f8d72868b4c8494181fc80a30cb429481bd001616dc2d78050832306440c7818b11a6084444543338e321c4438a89ad086e28d2196c1fb12d60cb429481a7202a06f448a432d801614a428e81a7002a16dc4f28915037a0e54186c34521ed07ee294851d034e00543b981fb135623ac0c4804b13ca0c3445a8215145216fc38b832d122a2bfc1ca856f068a412a196c04b13ca06a400592ef131a53cc2598a08861b07ec02589e5001616bc1e98a28832b012c0ca41fb8ee6002c29481f303f6002c10a85b72a0626d2146c00b0a5207cc0fdc5af043104860908213024207ec48a891904220f5444741fb824206a400592ef03f62634475828d05a70b94721894c851b069c35390d483f704840d4800b25de08440fd824993220f5444d41fb801614a40d481a7086e390c3b981c10f6207ec0de821d21a507ee4b981f712de15dc89541f7919a0b9449a41218242266a0fac9ad032b0f3c4cf4121801a048417088d4824300340d390d5032a23ac48a8121031207540ec830f0f7a1ecc01b82d314521b6c57f4195834e435429481f30a3a149401b8219009601440ec8f192255014648c83cf120d012e2db800a806f16bc005400d8352002c977897880170034005830d0a5200dc1c2804b00a223fc48f88fb03ee1c3410a8699123216fc0ca8e75031209243de87bf15fe008c3d9941510b2154435c853703f5065648f830d11fe07d448a819503224da2124c4a3049101460258037001a002c1868051027638ec4e8821513360e141468991049212d4506428d9cea1efc42c87bd0f66062438685290b7e2bfc2ba857112f2092425181fb864a1a64746936f0d7217b42ca877106e101464e8800b061a06a402881fb12ee0b9c1ec893a83f70b8c4bc4051806e012c006835d00160c3446a8051051a0cb44bb8989131a1a5c0c881fb26d10cb634c801513360cb49b4848f2aad0cb60c889c480970c3429481f3043216c401bc00b061a00dc19688ff123e24440fb89070096223c0c68ac8865b0034005804b13a20c34196897905c6266a196c52903e608644da835d071617940494037801600dc186899f11fe14a40f9804b113e08641e889ab1bea38ec1eb404b8a3a14ac10a85b8806f147429585b90016003410a80370a3a069c00a85e500960e2c1c383451759024e0d385230759012e049801d065900de48f88fb120e223c386852d0f7e21641c48d42801b002c186852903e6003401b804b11fe234c1468219003a16c4199899e8097012c1868e3b051a07dc29481f3043200742d88093066700242d8852f0a3a14ac29280151cda17943f78593072a0d147ee81e323a1012e199804b11f623440fa8009061a14a40f9852f0a3a14ac0d38525043200742d88df50fde43ec0eb8fd286670c3429481f3034e247c479828d07520862146c51d0a56085435d404b809607d628e852b042a1aec46a41f1842a047e28e85250b11012e186852903e6086446a8009003a1a64386852f0a3a14ac0d385250b6237d43f790fb1fa6075c488888f120e551c24f87c50f764d2201bc00b009607c401b8a3105c6263201bc1f1061a38ec29481f3006e123c0fa821927f604b40fd82e3023d07ee4cb8495131107d6247830d1c7616c4049849309560544512409393da0b8c4be403783e207d410a85b10126) (ReplayFast.packedGroup 6 0x36f2273c41d080e374ca458dc089c7115c73244df8faa1dfc95e44cb8eee1cdc71944c788ae4af204dc09b1ca6026c2088e308973115c27484ed18160afc64e449380663e1a024c2450092078ca2a447388ae4e1a127c53d049d11c6290862488df4d3c2384467a9423a1222bc45708de090414f807d0d9e308c37a85f917cd115e237846708ad11be2378ef904ae394a237c25904ba38aa233c2410cf639cc9ca424f849e3b8222bc4571c4e0944715445784a6095c7604425a90e3cb2211c42324b90fd62258cf287b313b42758ead290e3d1a159c2b316610d365a09244853f0a7c2db834c875f2d1c2258b4e86cb3ab41d38eaa853f0ebc14f8365294d0a7e27484eb053e0f64248849b16bd0f6627584e9053e2d6c2538b5686cb0ebc27484eb06ca51bc5a5436589d213ac1b243d7879632821e1c67925d50ef62258d64869b0d341d7c48f02e205e40a943ad9a1a0f3469643a986e22cf424a8b3486e3125c2578d2a869b0dc4275834d071b0e342548d16871b2cd42488b3286e3520c1c483971bfd0d3627484eb069a2d2c59b849916ad0d3627484eb1d36009c68c43338df21bac2e885cd06661a2a1a2c2af0aee17a2159d4bd161d009643987bb10e2202c01242958566119ca4d82950dce1ada1a0c5e710310cce30e8615037d0cbe9b3823e865b3c043284327a18e484485842c989460b22189c187096e3722186c08d0be10b4e2a2862680c7018c6c242d1815254ac1de881707750b3e384860b05561ae49b1948c826f04dc356941c859b064c96b814e85970ad49cd42c982464b949389274851b484c918956e85031be43758688806300c4038427d8ac655620aec15d065100260048d2084f7002465e42798012532a13bc00916c509c600486b4826b002409a407f801201fa124c0092ac9087e004956683f70024ab941f980121bfa0fbc00905a107d6004857282ff00240bf41f1801236b20f7c00927e5049e0048126814b002405241eb8012173a0f4c0090b890466004811882af00240ab41c1801249f207dc00901f503ce00480f28057002401541bf801214ca0cbc2ef24ea4d8c2434195873e52020c8c5ff08e60fd20b3c5ed0681056e0ec9094824b19244ac411da026076481940ed82ee1d2a075c2ef09c5037e206832e81970c2c0f740af815235c2008c321002102862ff8856813b14f45a24093873a12e2047c6370699014600481f30a5202ba025c1e324b100de38693ca804f12cca99401d83c629e200ac2df29a900360c4948e8017002c2d7804b0126002c00e805101d64cf400a80b7001a00dc09d85290a5e06a401381a7013a4354870901503d200e4047874d0f3a028462b83f521fa20443fd40a180a203ac01b81a7013a012c00a83ad12b9027629481bf003a014400580eb267a005404e80b7001a00dc09d852f0352009c0d381d503b2037c62b80a107ea070426f91b3225640fc19380cb03d200e4a3c40df8a52255c4b785bf0bd102860d38b6a802b003429480a103d2014405b8037003a04ec0d4851d034e005402580df037a438480a821d05ee150418640df8096024e48c8093120d028604e8051001a00dc00e800b0a520c040d481a721aa448474381bd04ee09bc47f8919291a03ac2df87170f7a4cf441d869d12210276108805180a2002c00e81911bda003401b85290352069c48c82bd129e0274050896e813b1dcc0c8405183221dcc005801d0322012c6f6805111f225741e7896b27da0b0401b81a703820434a8b4051803a002c0c88721009603b408e80df001600746f680510536003401b801d001614a40d481a7043a499c87087b7037a1ea4a5283d5121e027448a411d803a002c0c88197120237b400680370a5206a40d38911057a06f43ed894881db003400e800b032237b401b85290352069c44782bd0ee6224c44b80a1837a1f6a01bc03701d6002c00e85b7042a08440d492ef2636028408e82df01da027c090812513f60f0c4f4412593ee27941e489d4824302a43c2411d932225f41e7898c81db253c4a683cf128103ae004800b003a16dc297851d0a56149491487ef09924fea050c9ad133e0f3c4d54093803a002c1e78092813b11649f64093a636245201bc037012606a400592ef113626442db83d312f9024e005801d03221c8406f81910126027448c80a10ee625ba050c5290352069c10e81bd04ae418204ec191001600746f680930a5206a40d38525013a223c3b98897043a06f412c90eb24ee0474874409d803a002c0c881971202024c2db809d0ee60f4c4ae409d801214a404c852f0a4a147429587ef001600746f6829b0602087404e80a101d624744888907024a0f3c3d689150b86243a075c21d0a520c040d481a7037a3a8472c90d321ca1e543cc81eb03d20b240d681ab064a1ea40b3827d01da03ac3198631252902862948099001600746f6829b02b602840de8ea10f5609ea050c4371239027631780a100460272050c5290d3a0b2c0fc8910813b18bc38785290b7e0c0443b87af0f36482c36b40939126253c00585b700a30f4c4a0401d91aa01440d4800b25de14a40d3809d0126226c0ca88b90142048400e888f0cbe0b9444987d9086e225c45e81bd0aee336c86e41218a52024c09081958126084c14640a18a52024c0f986ab0431024e0498215042201440d4800b25de)) (q (ReplayFast.packedGroup 6 0x464a3d7cebb266235623d6d51b072e0e4c5d64389872e0e241c990428d8308a436047ab871a34a468c849d166d0e365a4838c8f431e8456b84a515b11e86254949e8f371acc5cd479987ce187a3b2cb9b0eca2f52239c4732ada06fa356c6ad19611e5e321856c8f2b43bc0ec91788f230e4c1ca90308b97172ca9a478f9a3e083c64d8b331a3a3a5c68c4593860a0612031cb7d00c510d621a859329762cc23c0c53b0c391dcea1686888edb14ec019876c8c3b077430e45238a4640523b8c5150a42187a3b6c1e3108d0e9e2a0923e838b16541d34001838a1e0400043a7810a0e9c61e8d568ecf11ec26b4765837a3102079c0f302251d8e5cd8c8905462dac620404f809e013487c475997362f546448cc903ce31023a6cc1d0b222ff214ecb6f17220a745bf474b97422e7c2238ba480c7018c60a82af17d11cf61f3835b04d11cc6320934c869b10741a6410f82de05f4087471586de49da331c70f0cc51a2e37c86eb0d151a1e10f86868e2312bc58b470389da1aba37fc3e727a11bee21292ca800f001c1ac46f580c2072a376c62f0fb91b9632082248dbb11641aa46d7800e0d52360c2b526991afe1a581d08d7b106429546bb8a56107497146b78b321aa40df46b5967e190c0df46ad969e35749988d648d57101c20e90588d4f033c965469da00e4034202900a8d2b1a5420c841b22f51a568bb841d23291a4620b90928cff35746b284af169d19063228641037d19be13881350915195e54f86568cb7167c112465787a22ac232ac70f0e2233f2329c6530caa470432b91b88cab195432d91ba8cd748448db84192141199e10f86888ca745bc8b6865322d1197e2b48dfc8c9f06ec190835b052213b40df46498de21b9c34443e987d230b231bc22d005518d60c987fe8c6745bc12e90868c631b241f346278a721e3a310c1010309187602685551d5d18360818109030917be9d4868d0a92087a0b1c1230d2e058a2f6d2bf28d117a629f803d29090f9601c83e482e305c460a45e199160f3464a45818c5e16022e2c35b0475162e92d8b6b0aba162a241c4830b89173e2f094628b8b167c1c14481890203b22e1c1bd0e1a0a8c63a83168b83294c1e58b9c83cf0a8c0de81e682731a8c09c4377935e1632045c13506ee022a2cbcc1318120f246084593895e1254594412f826604bc015458781120e022c0c1bd054e48da2bac0a5018115ce0b693588ae30c1c07a81848ac74d9c301455781763f6a053c19b014e06120f3c1e717ae49b22a8c73b297d14f65d38a53174a1cec6a5429584520a5229ac71f098214020cac4b5032914ce0cf80f729a101460f58051040d0186030805d030914be01a83950db914b631d845b0d1514ae295852d218a105c856452d87fe100485a452ba182433a28ec6a50da1143e34c82e907c1068612e81a080c72df45b48c15054a2db2003c00700c509f6003827c8683001c1a0443d800e10f2277c007273102ae00380aa89db001c2cb44eb800e313a274c0071ae5139e003867e89c7001ca3040d9800e036226fc0070a69030e00380c2898f001ca774473800e4172233c0070f41115e00393ba884b001cab543e7800e4bda1ecc0072ab50f0e00395708753001c421436f800e38521b2c0070d210d6e0039376819f001c0674057800e015a102c00704090d2e00392cc85ef001c785429f800e19ba122c0070ccd08960038702830b001c0c241958e0e4efa006c18905d655a4006409b843e1a2a03ed3d90751012629085fb26860a6201fc55f288d001e04d8541000e0e5401d84e2800f37641f380070136101c1ad84ef009209147f6803f1eb61f7c7a0403f813600fc1ca83871bfd00fe03e809b000e101c01f8457066e1f543b181951b1a3d2a0cac457013600fc0038407066e1f543b18d8d0136001c203803f066e1f2c3eb807d048a13bc0248fed1e5e0e9ca2b8e9480fb0f0c122400786b60a7c03e80071dee0bda003c35b0696026c0ca8f7129423afc00387cb1c7d001e062835b09de01241228fed1e820e9c22b87330f3a1f5c6ab80071d020d94112419586b60d2c2778049048a3fb4a458f2d074e0f643e587330fae001c0ca836f1d61001e288850f000d0f661ad834b1c7e026a1b7c0c509de01241228fed1e5a115c399879d1aae0894738836584da4bca1a5c09b070e0f9c17bc4df29163d1a0cac7d709de01241228fed053e01f4275821b032a0bdc27684eb07b2515c1b283a70849001e1b7800706950d6e04d853d007e107419d87d50efe131c04d42f788ce3a4a122c24505ee0764122835b08e6026a26fc29f00fa13ac27781951eb50bde27484ef174a2e741e483cb174e0854529409b80920a7c03e809b00861faa13fc13f05ed026e2738df3013609141c2804919023bfc1f38f05074e115c78e8e8b04fe1dd204dc4df0092026c7888c811dfe0f9c78283a709de04342a18ec7173a16240ea85611cd1139e0248c811dfe0f9c78283a71be613bc1c58cc089bf0a7c03e85b11da912e610a93d287cf0a7c77b807c82f3148428c858882e330442258c0c8137026c0b884450dda13a427686fb0d16327204dc171013612e20b8c29f00fa13a40b8817909d61b3c555404987ce4b5426f92eb0066115c32586850091137e26f8db3053e1db403e44df9b3a365c22b84e709be0a7c03e88531dee) (ReplayFast.packedGroup 6 0x7648ef43df87be39dc228493b84020a6249ccccf19120bbc5904937992e15dc64a49239992164464448b9924622e47898cb2926b33446738b9f19ca32342de834492670bb41758b30921324241ac49318b223232497c89f164924b6a7282eb11810cbe3af832f28710b9e62f82e7197524aea089545182d24a66038c13078a3022164cc0f182e2fec6068aed07ba0b22493cc8d19d20bbc59247798a9216bc2ef85e70f3106e643c8a730aee2c2a041ce7703721de45d68fa50e72020c8e881d9220d247e73b91a12132100c8ce4919a0d2246448f4015802a032c62e492587a63502491cc7d117124869c3889a923f41bc834488d9cee22321ebca8707ae32b235dc6bb123e2b1c1e68d44923f0f241ea8ab4923b1ab46428577041d246e0138b4a92334474aa049179cee46648cd90f7038a449248ad00507164272489c5bf0b7a2b8a488d06d03b246f2482c247229d23662d288d8844f452c8ea91cd044e44ba44dc9051135243e20983f9213d04ae095814e9217242c8248143200d24365858b1c9217051409f90b0919b1bac10341b9919a06e2484d2a304f9241e36486c30dc924165d681d907164742481cd53092a35320b5c17302d524061dd873b0b9a0da2197c519065d221e0ea94e88d7b095c95e46bb959635e41e58d488a570334443441b8d7614ac20d86bc91ff1c9438f862290cf1c9443346898dfa1bbc34448e1a12a092c89d43ab83920eaa240c4811099164ea5585f901a3034406685930471196e60a8b6f0aee304a2cfc65b070109ce2ce859f053e09ca457c71b0d111e0e3c188e1115d23f640783e68cb7167432d48fb969a291c1ea8b4a91eb29345bc83d516ed0eb647a83ac91f32efc5e083d514ad23de69383b091eb2a7c55283cb1a1d23ce6138c2514d20f2453640c98a760322478cced067123be6108c2b079230b2476d47f288a174409048eb96020ec2102c0d91586081241bc3c30d7d023e04781eb106d23a699d8ce091cf0e4c1ea83c914e22a12472cc1f14ce0f5460e48e38a2a36ba239d32908e5233602088cc802f145c00b47f18d321fc2470c7831552106490448df8e36199a46ec71b0da1236e32084e88dcb0c1c37248d98b6620da46bc5a50c82235604f84e891a74b2c1bc46458c8a4d0a28bc51f0a2e1622468d1df2192107490348cf8952129c59848cd807200f480343ad875a2a8a464d4e526022302302c3bf0df21bcc30281f4918f539c66448c587fe47ea461cb95178a0bbc56c48c1a7c22caa45fc2ef18b122f668c8aa107aa346a45dce77233d20de38d883691732c145a882e3162522de5a18a4907962d7245ac1f5077d22ce5cd8ccd0aee332a458c54b073a50da457d1e70836478a456d2a3069522ae9c2827a9153149c56048a796762ce42bb8b88914b229412b8247210522968a3824b21492266141835b113121de9c391de82d705ac0a7427f84ae09fa20fc4b5083d069622481a4804b126c012483b82da090a03fc00b00fd07e600581f88e4312b443b47138dd220ea1b8c4ad06e104f6389813c84ef002c13b422f8d5208ba051c59b0145029e18480a68a3b1c8428e47dd8c021f72451c5a90b42002c0df434b83760d2a272c4e52779134619284d08ed70bc43b548a1893a362244fc18b1a75227606995768c8f191c711489ba20e0e2c80b48998b56002c0d781e90ad912c62588b5e912f211c43b8b4a912b40bc1c591809127335c8bc4891a49207249f2488f84ae096484b488da25e473488581c52389222e445908907fa45ca445c3f90826423a1c9c88b111a0bb41778af287130e5c1c9903685fb0e2417e46bd88061af48ed488d98020bc458c488b96be32ec1758c369113085c441ccb305e22c4a3c8c79111060e5c814488781a20612117c22f2629221656a8bab05de2e4243fc7230d1121e643f887891071e448bb46119106184460082e518bd184630882eb17e9220e58c8611160d21fe5b082ef05c22e3a43ccae118b62b4a43bc4b3096e357a3f8c1890e1a1fc20a5d389029521a638694a310d1218e69a905b072a47721dac3b517dd217600a8d1090b70acc177885785c231ca42acb9117a606f461d46bba5c61aec97e852a908f13c4901884690a713c464e485195da2fec1778c16909b033c2754847867a129c2548b3c908718ec58446b58d6a0892283c2ed0a0d20fea628236907b31fc0cd8061014e49ea41dc1a70de2190417b4837843e1a1c361822486fb02241be483180c249ea417c5f704d120b61b0919e825704b40954825812207e47f8431783120c5a411c2a9055e3052024c60300920fca381cbb903c638b2095c17701da04ac381481983be07547d64817902e07840ef8fd8902f45b40f18fbe8fdb1fb40f081d5220520467ce81d720c90c46389831081470e74051480d819e0fca401c32103ae36a23ffc571011207ba097c305025d1ff60ef81d51f5d0a86124863905411fee0dd81cd06970c841a547f580060e5457346219b6e1fd2093c19b017e049c310400784fa001a3fad21327de0d4a30ec5370c391fbe5d58ba5095e2b523f6d0ed03b245b2097c12f0c191fae7eb81e323791f8e9f38ad88fbf0fc41bc47dd85aa034411f40fb860e03ec015818501a20a623edc5490f311f6609a85868f8708fc13047b784d24c4411f47b5895e2c923d8cfcb03c6))) (q (q (ReplayFast.packedGroup 6 0x2fc03c807701f2321c91993370f920b0c37486eb0dde123c2b8817f09b602bc07d813306f2033c024413397fe2bc46178c290312085c99d40fb8586002c701860305060de407d81332a8a24d2417c60326ce49aa2bfcc1914d60f4c6164387821a1a04047433591360e1c1ca900918d2096c81d41ad901e1cf20d5c2590afe06ac0d69021066a1f543ab8c691c3a437c0ec91348feb419c83b90ab038a42a23f7c259048e458a3acc7590f33096412391608eb346ec12691428d774ac4355c6f10df21bf435a45878b36161a068c0d10475182e184800b170649444a6801328fe3d5c32185150a3e4ac4417851d04d21dc436486a308a5158e9eb840f970625321ebce0324c2502c6538127a7ae3e5c4a6408f811e0adc08382bb02020ad4183800b054201e405f8077024e15c40bf811b07ae16dc2d288b7113e13543ec82fd199a32246648b2105d620e21ebd3910c4615f421a84d7237d0a86005821907ae16cc2db85a50c8222dc1508e091276241a1ebc2190c46239c150ce031bf211420cbc6230d762acc1eb82a111f6182c0cb90a70282410217bc94d1706363a047c08f057a558c15f810d020e0404034800b05360bdc03c820b017e01dca0c840f0ac63cf436785a50fea22cc3ac456384d21474355881a881f07e405f8241070a16dc2da840f0ee2187c73785f325623274a228563111a0e7c1ef440f870a07e403c8241001609a449f852b02fe06140f784d70112555a17bc08f057a0afc08681070202090400582190612103c3cc85491e7a185c36782770d86169436482790d6a0bdc13e8c9d01560bf4446479984320c242db85b50e5e1e64246c5d52815103e134851d06f253849eb92851299023e2078101020e04340478079041602fc03b941900fe12343f788b79826301c1e78c108fdf01fc161800b0fde19ec47586cf0b4a227c45b87f585fa1f643fa8184916f32246648b9b164212a41758910913f339467183cf19851fbe7018d7724c24b04355c37919ca0f3c671448d85360e142db857d091a302c6088bfb182e2bb420a8607113d12362be82c30536123420a867b1a622f9c65385f90d561fbc3a5448d97b2338c6748c43173e323459281bd113e0974832408f881e0434161800b04320c2424685b30b6e1694047821f0cf6173c97988b71de613a417e8c06891b043424688f3916e239e6098c1107aa2992246c9a125a211464a6940a881f084410492530582506408688e70b6e1234108820911ce16942d9831b0606002c45b942f0c4a382436185f708a6114464e8d35081d239e2629391116e196c5f58b6f17a206f488f48b79c0649841bc887799ca2a441ea8ce28ac7247443b44018802475228ec5632875118e013906c84731b4428e8601047102ae2cd8ef30156118a246c48d11c90ef66a983bd1abd114615e821108a205c470184c5285e16dc19388bc88a31aac47a8e7708a120be301882f07e51fbe487904a8d572edc8cf90ff29d112364a28a6e85431aec47988e705e222da14ece771fc904e611486c10de24c5200cc1cd06961a940dd8321039a072c37a834b0032006c09c40358bca084c1508035130e2dac7d9829c880b480497d90c3080a42ca150c987001617942d185ef08ba260c150844504260b343f7427184e2123201ac5e50b6200d234ec69d0d5654bc82649898d6a117a4c3c5b10bca002c10985a30b5625e4a928034930b2e4c5d88bb515ae2ebc1779300930717947d94981908e35fc697497f975622845d1497d961e324464788a1193125ee0cf953892f3190492d46ed97222ea45bf8bab15aa1bb45cf47ef972222143f78bca834b32246618a8d199a33140d28c0692ef12a42c8497586a60d5428f8f9492e740d41ca917a92e32c4c65584a319652146965881e8d2b091c74e425f831e1c2c544825e8d23063c12f457d92662142285c69521121a4484b4087810e0e0201acfb30bb200d4449853b0afa142c0da4035842a176401a8a548c4f137417e403592e200d405d8fc119a63eaa01acf91205200d4313901292e33f3405d90328afb1df43bb87d30e6e15f42aa90ef0672404a4b7c0870309189e2aa90330c4e40a2451c6310d8609f44514637972a16445df4067a95e18dc98a402ba95e4c5411682dd005605cc0ba806692db45e40f18fc092d7083490942c98592302a4b4c42507d9259e45c89bd089a24324b2cc93055e33fa155c82317222dbc1558ba892c7135437d831c921b2c2c486496194a62e741e68ba692bf2eac9a58ba290630d2c418445381ee1ad423986f908a62e624aecb83077d1cae0ce872b24f117062e08ba492b705b49634959949e296a411c823192e0ab45fd49579f22078c81949559cee45d24a9c36f037d1ff63fe950a852f190414b494d8baa25324a8cb9b14a60f445d2494f8176294a4a6c0b3040d252e0ef81d51f6125262088413212d093e84a9179232e093c89d49478a5608f24a2c3d3079e29b242dc4dd261e055242ac85b10a906e643c8a73037215dc4864943969632b41708c7892832fd41718c36921b243463182e9197d220e10b888317fd24ce4998c9905e22c3a498c93119c524fe73b8002881f457412590c68387104c1fe91c3208a44248ec912d00a607640e14327a4220c9c2078e46864f484472483268cd719ac8cf493d881610348104451a216) (ReplayFast.packedGroup 6 0x250c1c48d188263065c1c2882d11724d9c098897084631f8c5df422d871a246c3d541338266102c20691a4826746ec20b919e80a30054033804900a208b41188133046a46fc12e90a2846b05544444133853608c4099882f067a0e1c6fc829925da05549d182cf04690e1e15d871b08de2372167c29b1bf20a641d782eb059d0cf6653923d058508d6656823505be4df463c423187d24a3c477422d80a2005403380490536090415a82bf02aa08b4134851d26264abc19e88b9047a0b7411886f125620ef41d782ef059d0cf60aa800b0b6616dc2d292c518f6250c118844b05ea34541e78d5085eb03dc21f82f38dd208e2167ccb1089632a214ccff70c6e075c88b423d995a2d2c1778d5e8463416c2c890c7027e2c4a116d387234101460aa805081bf25046004051802a037c0de805100ce08c4116882f0722032c09983b4845b06f44de829b04820ad415f851d12ce24349028609045908c600a80df0b6e03ec4178133116d08b682d9131240a16448ae8813058e1dec3dc82f4841f06ec5c1832108821ba423941bda6ce180c0de40df9b3e037c8f283f923fd01468db91bf0822468200ac01502aa106c07d882f1c0601440fcc1f9094a12a42538aef0b6e2bda0fccaf3096a12cc61b85b71839014600a841b01f620bc0de8e0302aa11140338049053602ac0288b1b0b222bac5f782e9079e30142db8bfc837b4c5416b85ff25310146028839281f70ad40fc826881572dec8514051820a16cc2d280510d06237422d86f30dee1a8c4b4405180a2147413482c280a3002c15a8641105e380c977829916ee184493787ea80571eac24c84b316ad0056222806700920a6c00a802b0b6e014408582b502aa09a428e80ab041603eca398ff10de903ee07d81bd071a164465783cf193506f668c8c5316962f940de846281f73fc491a4027a6ce009a055c01500ce00ac2db82b504d21474082810b0462086418488bd01562e0c0ff84e30fba1b443749508815702ac17e4051977e2f041e78bae805708c400a8241088a019c14d815504d200ac179823c80570a6c222820f00920114397814d056a042c0288219005651cc083402b856a002ca8b88b9060a08bc116827b014a138c3ee827d005501462da82b500160c24028820103fe1cf427180fb04f501460059517117208bc1168050847b24740cb938723c508c615f8014832f225c19e41318f5e51d200ac44500ce012414d83fd058601140aa80150b6e0fcc7018df9032e05340984197977e1e8431b4131905e0fcc0aa810b01ea002ca8b951b032e08d41c69367246a04c4242823d015608c410c4235995a0bac5a54231821608d42ba41978d4a1a8c1c68610802b0554222829b041e1ab400a8bff185630bc74b8af0802b0a6c0aa84450d5a1cbc642820f05860c1c0058e031bf20a1c1c3854325ea4fdc1b784df0d26138c00a8219129a065a00ad28f014a08c400a847f079232841678d3888ff32b41678d5e87fb1114033804905361a0c342810b057605546058e0307fa1b44237c6f30dee1a9427743fd841e380c1c38e21020e08040ff852b0b890fce6158c2d079e30621c3d5172a360cbe00a8393042e4d9c3888cb280cf0af403343199fce075c88842398de21be435a41f98a3a106a0e1d213039a1bd4a94856902e605d4240844280cf084403388e68357129424c8c3080cf10dc03382090636084418c8049056e06ac0e182b71152380c11d80f10221070e15b8303038606ae11c8e0280cf08241088319060601242db82b7086e06ac1f4806707e623d42c683870e05019e15b8437182a0fa422288f502aa106c930806703f215dc0a6878283f330d457a8c3908de2fda0d5c437056e16dc104831b04220c641818049038606ac1f9858d0b6e0e141978bbb29f207e2197c387065d0fce95786f4870f24f4a8d41ab842210dc47c858d00920c0c18c8211063608242db82b7086e070c19781ab242607342b493c9193906ae1c281aa865f1d64083870283870a6c22281551c061474083841b11f63e3419781c305e2204412e81d722090cbe5e18bbf10662f120fcd4e923c106ae0d595168387357c55e83d51ac504ce3f7850c820f073437a80fb8fba0d2a069d3672799023e069847e80cf4c5416b86a92532106a024c049011e041c08680670d9e1b2428040678092023c083810d01f60afc5fc82b50482152479e87710c3e39bc1c2954324ee4b442f992ad2562019ca2284ff196a223473b87f503860ff40f9910910aa467207dc8ff253d03e65678adb15ba057456840cf8cc2176a024c10d020e0404047800b00920ad415f82690a3a0de403380cf017e48cc99b87c90dde05fc0fc84da819f2fe415a810d020e491c10c830929c202cc17b852b0ebe14d4197406797f2090400583852a8616dc067820b00f201dca0c9233266e1ba4373839f2562019c47688b9122d033e5fc82190c164f5ca704049821a041c047838700920c2410580cf012205549c19311025a133caa181751152251c1f98e0306f22ffc5358c2f18322fcc614818d05c62b22067c08f070e0124105810d0016033c07d857f190e1634161865b182a23443c180f908921b342d985a50d8e3034a6d86e481f716dc60580f98afa1052067c10d011e0e1c0248e03105e0de41058c871bf22534a704049821a041c080800b0432)) (q (ReplayFast.packedGroup 6 0x11c000820904ba116400a84f9041605341838049008a0b5433882030afa04d406fc94d01bd04d6183800b053607fc14181c70512380c0c281350591080e2db84c109d2080410185d5098e520411e8c0b173e0cd466142d5808e0004104825d08b2082c0a6844500920b54a1a93910afa47040f18fda85ab000412e8459002a13dc27c820b029a0c1c024800b0b66169436384c10c82089410082030baa131c11e94e084bb0aec12e42998166502a12ec0010416097407f8209008e0a82000c29904ba4e3c15d80150532097427b84f9029a011c024800b008a08642ba80b71fe254ac412801b06aa00049c8857d2382469c5748fda80030c1c136800b0b6616dc2d286c709824b143208225106224a42eb880f0a9e0fb4a968c6700020b9449a429988b20a6200fd517003e302c67482f116490b3e6098a6507a6301a14cc2b7008e00540248298853f0a6c11e8930853b2fec2c88c108533086405b814d088a123c14d928f0532484c216823912610a66913882f1c06165a12ec2bb08bd08f648c823c84b7191c0de923c847b41a42028f9f009a0cb2000d0691f3e01340eb8000847341a420288811f3d08d618c825b1f49011e15e8046843b087416393191f6d08767dc81d721c5083e3878580815f0a746fb9319017602042f685090b2a14bc8e84047802a011c11a839f015e086491894e0826733441e68a90815f558c00a82350092547c2d385b50b6e04cc023821d041e0f0469e80af2a29083e0248ff129ba083c9f5952b0dce0b7411c420f8e5e135c64e94f9056a4d9c45c820e846b08d4023821a846b04cc02380150092002c14d951f250208f42d986c70d9a027c11a829f08ad08f626e84db1a7a54ac9b38239917224d211ac48f0b66169436386cd013e1f2435a8687193a24c2118ca87148e0b8453f4133808e00540248445026616dc1cf821d099a547c110c2192462502a10ec29b091e2c94646893119d2249c0c484bf11d104ce02380490266547c10d4133808e0054247829b0266136c9b388b9164a323467487f118d504ce02381330437339466183d3152104ce00a86cd0d8e16942d9814d04820124005820b02664a047f8809f035a19c4355845f02164a3c1d484c1290225a440d8921173d06b618385b311ad011e15f804682674a0446a4047808e0ad4134851d06f101b69eb940a808f05340248047056a01b2023c047009204cc1348fdf250a14740c993830f6e22a42fe95432a1104ce0a6844504d23f7c28e8f9f080a078c3764047829a0054024800b0b661694366821b008a48341348047099e132422f8603056a064c08280910d563e7c83484051232110c9c187b700fe05dc02681330aaa0d440d681f30871086e00a86cd0d8e002c0dd834b064209e47ef873d0402073210bcb83039e1b92036c24104d214747cf90690266124a023c241002a01242d985a50d8e1b34036821906120ad490682690a3a3e7c34e804706de4a22023c4050266078c78e84930efa41a43a480470d7d01b6120800b016e082c04f86e50216483413480190a3a3e7c834804d00da1d143bb81d70361070689f824d2349059e0c282d5128d04ce2a0853f0a76479a06aca9d1a0a0f3466e40ab953a0f4c6824051915a49ea00ac155002a4cdc0a6801510da02ac0288015009203540998883088a26bc6fc9517172a2f1456c8bc316e606242834133801616cc38f86d10de21bcc37b869f03821a9423383630ada006c36e952b129a086206ac0ab00a20054024824101aa26bc15a851d124e03ee6738ce5173e03ec2bb813281ab035400a40ab802a21b4222805100920a6c0558269241a380c5ff8b73185a2bc461782171f1a06240f1951d0dbe1b6c9278869182a059c342914683f333a459284a319c104ce8d191b3071255d207dc7eb04424682055c051002a16dc38f86d125de1a8c1348e0317fe30b45788c1917e630a438b82e1094253cc1ca91a080a30054436805101f620bc20d405180a209a420d8e03037a24ac0558131982e12d457640dfaa2e2582069c2b3096a019e42b8c9880a3005438f86d10de61bdc351819f0a0211644b4841a804f0bdc10c401582aa04c40fc882f0436037c028801500ce012414d8133004e08c4197821d067a08d40698971120649b43e087a92786314424a8c54846b0aec14182391fa90876197821c804f04c40fc882f01be014400a8067009216dc01387a1071a4d9c35193cd246a23741838283247a05a40ba89470b0a214c3814027969608d40138d1883f3055406f813100a2005403381330eb207e419784f3043b0a6c6568d5b1abe2d2ca4684a30f7a35543d9936718f21a64746847f043a357415d8c5283f3014409880df026600543ac80670b6e4bbc2798234826730ac57884ad095e30642db8c2e81bf04c4028801500ce037c417832b0266105c2004133865623148f040df826608f40fc85310326054c096825d0b6e037c24884a7186509760d58c1b0922307211ec7990816103448240df81be0b9c17682df190504c6028801500ce0124005829b04820ad415f815501f609a428e9313255e09740cb867f0b6a169c11e82f5047204c212ec5b7258a48d41c6823484730ef425783ae841f200c00582390882083c9499516847b08c40cb8cad1ab608f45a583451d7616f42df8d551a662f941ba82f6846b) (q (ReplayFast.packedGroup 6 0x58e2518162835306a4327432d85fe1392195c8912515076e40f840503b641a20a1c327028a050c8014327a10e45ac0a0902686371c7c26084f48633161c4b7875e85cf0b9c3d8425584aa46fa144c289111e18ca180c6e90d550bde01d873485eb4d0c92d42e792da0e644ab42e1a43a45aa150c6b705b90a26129825104aa429a12dd0bd071640320ded4ad04b506ae15081ab2a860b220d5c2a1190e0b242db800107420e74150854b265a0d0c37381ab0afa4e440de91bf236a429c242840303f106ae000854b05920a841d09337088a0d0c2c685b7073a0ad401381ab0dda538414480d5096a1faa0d5c5b70512035408881ab05de0b7e1e68c8a85ab4ccc5208a8105c2292a164d34100010af681e80bb1fad0ace0c087010f090a86000854b067e0e74110429f8aae410214ec05906d90a660ba87d9077507de918921303ed0a265228b2d079a2c8a0e2c38b0389091e9c6852127b9034e12380d284b3135c1d1424784b2091c3c6428599ca15dc67342778eba1b5a138c71f2639097657c93511629096e69784a11ae909361c294390c4d08f636186c908ad037e06f921707a60f3c54b41998afa24ac0cc84cd258508e620a8e03181507b616381ec846b12cc2528b2a845b24ac9c892dc844f0fc4134421da42a231c1e794fc841f2fc45fd82e115d900ae1c6802b0459080e60b8bfb18224cc457641f787760ee4058918c815b0eb432b80ac83874ac437e82f480bf0c1c1a9862107b236dc1aa852100be059a0e0d2ad27a1068e142828702ce03b40c240678566019c0d188be83572a0c1778a4483470b1417482b28223325468282ef165903ee2de85bf1622244c1778be281af341c1788b2e8197035c1c880cb10b9035e06583b50721034e81181c1071e068c1269140815f294c5d383d5174902b64928aaf078a2ac204fd3830f6d020e16f8b02803307d400c4049877e02b43af40458dd615b2000c083086e01240008083013e19f42a480d3196a035c4d08d31190e011400580fb032602ba07dc00b09ae4abc13840d7857e020a069c0010106027c33e8607053638bc15f8d3117ce4ab4495815501a60c9c33540d399c632344978ce8813f0004041867d009219ec005809f0d9e38bc2db8cc9118e342c0fd8a8d2502236204fc0010d86020c33b800b0b4a00241a586cf0b6e19ec02487ad0cfa38bc6bb408380020124041809f1e7a169c26285490c3e4ab43b892890c46090479e83851cde382407d800b01a632d4088929f01ad044645d8e77044d03ee1c2872f008a090400580d3196a13ec057c1f70221027e04180010a92002c2db85a50d9e1b0c364809f0606084427e80af10c6037e90c8cca815f114c64e409f800215247048049015e027a06bc6bb193902be2f986170a42373c3188203041d027e00086c901061b3c36185b70092002c13c8155069613f42c68d770e06546c5ac84f31655020e000809f0c460af4000809f0092152470486231cde1dc479e83852512187c95680d70482373c1f380fb2656011400580d3196a13e405782190402037c0418b8481f70114005810b015e123410c40d78e5e13dc12080d382aa03ec45c80d30372369c06b40fb923e03ea06bc90b056502bea6e8ff101ae15d2041ce77241a020c10e853b015d027e00086c90d861b3c2d285b70a923824024800b1b9e1c5404f862502ae14842fb86310406083c10481c310da0adc22f9509039a04141a88455008a19bc17e81ab11662292107c2190402071a101c2111fe220f40e3409f8d921b0c36785a50a92002c04f932d08be0af435a82770431027e98e809f1311071e6d082c283870c0c10488fc8357239447a83e90356546a023c32707bd00661a78796802b0d2c13c4001802a006434082110002011c47940198002011c00c820b0586321c2b1940a820f2cbc2248b26803300540249521043100560008047002a123c0248445029a0064104820b058611741eb82030532165c100895c803f11d426340198386117422c801509ee042c0a684450002011c02482390606084400c820f1c0620bc08381c7265612fc00f8ba916ca2dfc5cf8ba717422b545d18bab060216fc317870f27f1083e32d8b6f182a304c5e88beb041e303200cc5b72636006411a4239838611740008047058506f60de882f1256380c82094271fb5080e14d829f105e380c14e41c383860124022810b0002011c00a800b04060c0c108831b086e216c22f88e70b6a169c3558e03105e502ca84834f06a209ec03f835b09ae0edc9b3883e8407070c085814d088a00040238015091e012410c80c11b8e3fc4a0986f5047a0a7a0e1c0150d9a16dc085814d088a0004023848f00920a6c11c8303042210dc22f88e70386080a11cc219126222dc05b8e03105e08e47108106847b06f44178e0316de5024a8b41c7838e0b3a11ac2cf0407380c41781c79036071c52983d3174d071ea8b8583072a08d20d1cde9208104d62a18c6080030aec000804901ea04d40cf8110826b04d4104804701ea082c1504135856e04d400080490432068c07a8110826b04d415d858c826b012410c951f008e000412d8219002a123c024829b05764a3c64e859712621d646fc8703174a24b44644001808e0004104825d08b2005427c820b026a1334261931b1152086c1f682bb27224b74988892a826b) (ReplayFast.packedGroup 6 0x304a92826d024a030e0d682aa81834e843cd40a3803e007422f80f7011e09dc07d408fa7424bc200fc01d0416007c37e86ef2502023c05180c10006212433c832103aa38940d08ed68147082c00f808f003a08542c68848811f082c00f9281060a1c040c083070606111410a80b70146116c22e8b9f0a7a023c314947e818350a43b940a38416007c1838303088a028c9ae86ec8147085400e820b003e4a0403c8701016e117c5cf853d085a3e0400180891c4a101c7654089860e0c0ca92401f842a007c07d807700f2040c05f800b025e05fc0448179018102260cd801f08b603ec05f81030146002c0bf84c700f201dc097860d08ba007408c80f9020a022406194188113002c10881db0b6e135c1d1859b01120e0c2da87ed116a185406540f9a88a03e428a8342823303ec05f81030146002c0bf807900ee04bc00f845d003a066c0ae81c10232030e061832f0b6e096208cc211283204620e0c45d042a50b4140873b2a29057605f800b00f201dc097845b042200747cb81198b6e22e43f640f99f2e076c33a85b71211028e07d80bf0206007c22e845b04220074051800b173e040c03c8077088a04bc0bf808e8147085405b842b0f4614f2047c15d075603e45c282a2803f084400e819b042a163407d807700f2040c05f808f08b24d7400f800b025e05fc26380a3023204142028d6f0ee24d0c033952505f6496c64b8b2f1a06341c5ee8cf119f218ac2df81c085f70abc4be41c185f61c5c9fc4119a6ba028c03c8077017e002c09782150b1a084400e80a9126e06e408c80510c0e188c0e095250daa0daa0e0c189061e1efc42c81c1093a232caa541c199f215dc67b40518836076c27b8050823300741a1851526861fb2051c07900ee02fc005812f042a1634108801d050a22e48b6802399ce0abc646401f811e4d7422c80fb017e040c03c8077042a084408c80230382007c3f0812f02fe21e41fc401f88b202fc30682150b1a066c0518405003e1e0a051c0bf0422002c10a80a908b2040c03c8077025e05fc43c80a28383002c5e18b9516ce2b645de8bc111862f14097870f031216fc316932528822e2a051cba912fe2e82047c0fb0206084400e845f051a0fa4a928215088a007410880fb017e040c005845f051a0fa408c82770b1a023c05181c11ade17dc20641c1815224dc4bb83ac814716341429095206643d4a98813f22d9023e10a8445003a084407d80bf0206002c0bf845f051a0fa408c827700f201dc097860d0b1a0e14051881f085a180c0478267180607042cb40a3842a16341088285212a40cc87a95310282028a13bc01d0206117c14683e9017e002c03c8077025e0844222821504ee54945cf858d1ade02a45c282d7974a0a8e9808b9084ef01e403b812f0c1a040c10a80b7085a023c206853d1806203a08cc0fb020b01e47c040fb803a53d2067c6750cd213b408c83510ba21b0c21e40c18b6e156c13d92a309cd029e0f081df1fc9028e4988c430546323200ec20b003a0b0415f82bb0d0a11740868445033608549478ff11b9e1bd410a94e51182165c1759517118253945cf93011749007610a801d014619b400040a3821a082c947801d0c0e08542c6829b088a0844000854b018216dc704861f02ea0604311877105ae1b5447e81cd0e0a0ff40dc8a73121a03ec067401d820a100410a858d021a066c10880a708b20004060934128463e040518277070a16dc98e80130dce0b7424583ef003a019c1c8401d842a02dc14280a903723e341db801d0a76078c81c8bb3224d0ede12080db2722429a054cad5165e15dc59640a78422041420080a7042a163408684450336000406093410742060405485b7082224b4a7288c10b2e0bbc15a83b7175510462c694e5118210449ef43bd83360ef2208c28526020eb2200c10d1fe103060cd80c087f32e845d18ba907f22b52142c285173d0a3605f941b034e01dc0bf828d03a22e0c2908569081a110a146d41b034e066c92484010a560cbc146440d833605fc4064401902a4922076c6cb0d8a03b2006cb6f17222b545cf800d17450ff6a8b86ec87f322845d542a180160a820aecbc715be2e045e48b8d093a05721f9d17707ee424a1f6c6790b190e261c487b087d34a2c5b5845e87bf145423843d9a98e2c3a0b8cc150cb62fac6068b6f17a205c432a858087af5114476851f0a4a1f620e0c289226e23840e085b7114d0ef610a83bc875b0eb45d2434da2f2465c8c5834d21290f3e0ea910e869b031c1a643c988f20df21e0cf97040e2534a5b42779fe24a0413b43bda51a08721d7c3af28550ede10a928d1fe21bd45ac88c087230e448e043b5828212f21d8cb9d174e2b544af8b9a875f075488d43adaa2633f21d5cba3092e2b5212ec80b04b90ea62019172837b1c9c93c40d98012087c06c40158d921b0c2d285490e6225e42fc8014808b1ba4022407d837a01f459b8b5f093e2d5a0d4c1a90e610e6610f887e87273e740f190a48723429495391b285ef0ce41ca82f6871b29cc4de83d505a90dfe1bf826a8713077c0f08ffa870f07848b342e18bca17ba12ac2e104a209521b8d0a520ea3e74802853b0fc90d8e3a4940486a734dc55d83cd1ac10d4679e83b10cea19a427641c18382032a0dec37103790d161288694867b174c1d543358112120a197c19b0ffd))))) (q (q (q (ReplayFast.packedGroup 6 0x12e29d803303ba013402582590c990566838804d02b2403212cc77707a63422127c0bb0c3908b61168c0a80cb1524032856b06b210c41ab92c9034e19d427681bf0bea2cfc2ea9212849b3e5c4a695490781055e37486f10df2055a11ec3090606083e006821883df003400d40f98a9203e411e41e783c21e52068c35b01a1073601c946880ef1bc4374834b00ed07062d782c8835b4acc691883683472a4466183d119c50126024948083430bcc21d417f999e32241768e7682c3200464e40318b1a41ac01a400582fe43ac0189165000a3ef4026902502b302ec0254005800a00e48124005a04a001490d817f21d600c48b281d90a76497c3be87d306720582029c39501760e9a01fc00d24a100c60bf90eb210a00c40ac8fbd001a50a48a78541082612ec8b0810d007e44f4133915303aa094c425855900a629943ba8841078e39820acc17f21d6075c0268159070a06840d1914e834305641c2817f21d601340eb9085073a45640d0902482b305640bf90eb009a075c0d183952049068e2a08844834302ec03540318062179409a4159a87e453a035c03d07ca1d3c3a2806a806317940d0914f0346454c84294291f7a00c489e826704a62dba018c17f21d6014c8428ebd029a00c43a187331aae2ab48ac83a504e60e74049837b07c605620d1c17f21d6075ca148fbc8343421401e817f21d6150419d87d50efe068489e81a303ae00147de41a3807a150419d87d50efe49920d0c1d5109505fe0bf81a122ca15841069510834306840bf820d041608240d541a1a27a098c90d9424833714ec0f184cb0ca105fe0bc9165034e484c8a9817f1f7a4d0ca0c85150a3e001439841858a76132c932417f8a7605f60f1945e82f315842f2951082e70e7419f407b801a01ea0b8c5b100010016842810d22c240948a48e03027e00140b0d537229d001620986bd24720012010c59f004213aa0abc225087a4e5c0ab415d806a08620a4c5b7268104be2db80de824b003406f40bd831a02f208fc5470645046601c8e5d1dd902e60b080b90291045ea1581e1075d03460d180d0820b1b3c3ed40f98e3a151436185a10bba18c44a940f382464be2077c4e101e632e45458b1f187e31940c782ff26a203bc3b740f381e622e416a84a704bd03ce38586b907c2097443840f19a02324c38680670d7221d43e393212a8e2a5a061c5e11505030667e8591192902fe01d846526e502961378f388147332c546808b879a330200dc013003601ea03fc5af000101e61a7844080ef0a2c0e6404780c2197a00fc54b000100765978c9719f217c468340178b1a145c08f85430ab6005c10f84e8801b007403c8077001a066c03f401daa3e00360cd801d001a05f40828112801b082c00f801d03360034a148658801b03040068215003e163410880bf033605e403c811f003a030c05280a30d4e0d240f78077048234f413585450c3622d4126808b008e5452061c0f1022502fe00f80c1268a08542c68b6b003a34f408f81790ade066c05f80a306921a9c061854505a622d42db821c818701a41bc80c3173d003600f80c1268a08542c68b6b003a34f408f817900d215bc14d81012ac6494c33d80bf02fe10341bc800d0187338c5ec8c4303ce3232060c01d0336030407c40758db2197200fc20b020a007c0618079003a066c03a800b01e600743468021256652bc30a819b1b021f0a045c4d70116137203ac0c300f23e0400e80c300f2041400f82150422066c03a800b01e6008408982cb01ee5064a928db5022e222c13a4117973e2f641428d69188501d60828075003d03ee1498645269901d61088241003a066c10a8113059603dca92826707e21f7c14288930699007e10880c3020a007403a868d0336046408980f50b264acca0c817305b6041400e819b022603dc69e801f0fda2b545cf874b05ad01d610881050186046403a801d0336044c07a806301ee01a410a86230b261f2408b8171193a238484880db015101d600e819b022603d407b80f102e601e403482151f02018c03a82370fbe4b1407d4075849e196c142807512920be208cc0bf0185041606181050181045e5cf8c8d17b20a1467181e7188503ee5cf8c8d17b22c941428ce9188606242e140f9a9ba045a061c01d2a41030610a8000814703dc2068cea811f0b4c3628244811315f463b801e81073a3c44e92d280fb09f41ac402380fa546a00fc20f07b20bac041401d803a007c011817d011e4a0403c8701042a022422d845d1aee08742a88349109102262c680891da644e44594023803e028c03c80770046117422d8215017e18341eb800b043a0a642e685508147008c22e801f0779014610a8d768047082c0608459003a084400f80a301f64e84081807900ee08542c6819b017e002c0c2812f02fe131c07c837d0232008ca9280c309b6014498e87710dd20bd2061c01d042a007c22c807700f203e41be81190422030c1384119a74216343598cc3116635ba07cc3d705a215442ce82988183084400e80a301f6040c22f828d07d2007c9d0800b017e05fc26a802b189243cc3c887648147007c00e80a30422111406086ed003a007c05180c104221164a7a807700f2040c0cd80bf030a0f5c10a826d0f460494097817f10f21cec1d840c184221164a7a807700f2040c0cd80bf030a0f5c13889010792) (ReplayFast.packedGroup 6 0xb4328877d0eaa00cc0638dd51c8a021471b80951c51031e001866d005a19443be8755070a00cc0638eb51bc60504a188e82818f19443ba87f9000619b4063839d00061534705879f00261bdc0bb8dfb0916349470084031bd5031e062824b0ca21df43b0853b000615343cf80130cda00cc190804d0dee05dc26880851e9a122c0a08d2501ca100c7a14085873a000a016c0330642075c11e8e4b1d72384412580c503621df43b0802d1efa050406e402d8742000a002c0051f02000a002c14f000651c4016800300861764042818106e60012042c23d064237547258d99049e0322002c0c70006010c044802d06420214002824b018a06dc3bb87370dc2000c021823d064238446e68f53009a1342063c23d0a76513a002c23d0642378c6d28eb9049e0012042c0030086004c007823d06420c14183943d046e08fc04282410a4203841ab804d018e3d4c0cd8f24818f0c8426880c71d2207147954089847a0c840ec81d71b9902160018043005a08f41908d951c2e38446ea8dfb1bbe380429b80890b2a17ac042414f8006010c6e740e180061d4c6df4089818a031c6f1943d1c01000e001823d011203840b88321060e0c2457383950ec903864248ed31bce0104326877d0fa609ca044c23d053621242bd800301123bd402081b50eea1e740a7823d1dea094414d8849000650f47b280e11c95053e1288e9905360c8475c887b04de0b1c288822281130a6c11880b702ba022414d83070606053c1308062829f0a6c183830300c60c14183827104d50226118829b016e057411e884900060c140b78177060e1a24573803b029e09c4325829b02ee0c0c130808904c908c6118823d05362124001816f02ee0c1c181800d029e2564a1e8849060a0c1c18186892866090430d82d51c5203847744231847a2b9c001803b053621241838303001a09d4222826114be192c22e823104c909d614d86ef060e1bf4181868f12b1057619081bb06120c0c0ae4231868a0c140b78177060609840a78611046229845319305147d09961908e9f0c9a099415842738a720ce2138c5f9003608fa11ec5e50479097e36286cb069509762a482e103d210f20adc15b20c5096e38b8316810b0c9404293b2842f15dc5d54211801a028c40093d283fb1e4c3d3920a83db311c14a8c6e83cb16fc0fe40758da601d20efc00d182a321c47341dd8a421b540e841c18086097a0dec03d0bd2507c1b1877c81e7127407940478dfa011a041c4590105059e37b816682fb16dc07840798c8601e200fc5ab003d05e6143889882db069c10b41678c02059a0acc3d3078e33620a1c5c90971048638787091a0d04060a18327206204fc84940f1838203c206cc71b01b2237a078c00d0b5e037c38f80ef265a321c3f4845929ee0692077c21304220b2494e80de819f324c04bc3d5192900ae28a8343020205642e8878502ea0ee41a7855f02421494290851f0a2a00ac00080cf11c60e8c04b868d0cce13dc32483a309ae006c9d540978202321c01585d10f0a00040bd816d0226040401585150a3e174415981210772159c3c281590002033c471856b0746135c2928607091e05ec14b816d037a025c1a78347088a10f433a869324c60e3407892db01dd033e2e883b90ace157c159852511b216dc06788ae805716c415985d102020ee41a7855f0bce149428a851f0f0a0484039815902fa05d42b58521190e05e42f385ef07321114451821300364b2c4c2831d0056045a0bcc5d107720d3c3c2817502420acc0bc417d8ba21e140ba83b9069e159c09082b30a2a0e14a1b82fd09d2238c2f381798036321c4b141598ba2504c3c241199302065a080c1010ba21e140bd816d07720d3c08c845f0225046608085d10f0a05d41dc834f02420acc290844f00fe006c227810d053600040b8809104261de44698c9d06ce1e3a080c1010a2a0d0c1d185150ba21e140bd8343020205c40b6811909ee044a08cc5d1020214543c2816d02420d0c0b885b124621f9a080c5d10f0a05b41dc856702420acc91885210a3e14540ac811902f2040430f826a82f31c7c274850282b3084c43684e90b7104662e8878502da0f7c28a812107720d0c0bd856b2462149428f8101052e0a2460380630d65040608685050d020862064c101216a032412e8fa90232425c0ef8101216a0774a7441198202032400041018202003408c900d02f2253c7d44119820205e47d485470192075c19190708203403400681011f524e841d090cf02fa096c85e90d10a7605648538145023105f608088b11f5105660808fa921a2076414e90708203434480681010a76079405d93168203425c0ac853b0ca2429c83c877501021e24080817d216d0406909928503e607b400240c981923ea408085e503c64342080d00d01923ea410a894e8193040402d90b7019209b62d893a08203040485b82590191040610a810104da0db485a426da9d205e486881d912d641c2080c26d070a4e82064d0b5008205e4868853b0bb204040648e32820317640bc90d1216a154c1a3853b03c2076484b907100b2197c1368e3f0f9a1cdc2bc864b021a0404865844102c109b60ee90b484bf016403d425d83ba0cc40bc90d129d20784000909684b3010c03d4179a85242d40bc81dd872a40320bcd429216a05e483881dd110e425a0eec5e50001)) (q (ReplayFast.packedGroup 6 0x42420a9c3f307ee0ea2038c03d1b8601c2096cc8b078e2a0a071c12d151e2a5454e8a4506be0bbc071412d878e2c8c66a830d19b903c6909951a81df1c7c36784fc80db20a41dc404b88b64b2a017d003005e01b47cd402f81de422401790950a8e02ec2f283230292418c049804d03ae4234a64838b29220f92017c04b017600bc0f1876d0f02422c831921312d6082c52c404b81de422405d85d90a96054c846839d0126166c078839700962ba4849906321161b34096415383c614ec1c587e520e503be0368f9b20e6400c04085410a5d02fe364815280db01b4a9b908880db400c8398081002e425429d908700da0e1405f8e3f1cee04043e582e5073e1e24955908c80db4e8484482652742422407780f102fe421a00bc00d00da179406f801706ed01b600685b1026a163421b8c8700da0862132c3952005092e12584dc829712dc0a58e7484bb026443642498d8a1b2c0a9402188fa0082001c2490b4216a4290800311bd087e10f818082d305a470d424f81ee044a076c0ed0ecd092e98484d6848f4cb422f42459c3e043410a86790a8a1a84739801b01c2171c2ae83df0b160d943e1423f8d9e05520f4c00b03d107ae0f9852903d507c67d980ae80c301840e840dda74203720d9c1b31a022cac25a8ce28367233c3da8ce880071b0c00141a5925614c42be41518bca04160828151001607c2082c1b311c604120a8c1510d860572082c1f10a8a4a2408281be82e715340b941418a720cea082c59902b9040e9c8814119bd024673680912a86116422e800d047e040c07781a482070244082810d253a064caa18091020a040c1189543012204149d0845d047e043415586b2847f0244082810d2a86027c98d823904d5041604f954326820004166408b82b2022c66540dd820a079a048c0911c8208fc06e80008487064c121423f8122550c9d04091a55e024211ec6e9253d058e0c38162844b16dc16441d98f8e551a0eac6392a21056e07b924c82a3002c07c4141991a2a444328ce6823b00aca228d90820b0034086833103aa111400d9247021208f40ad814101de0544082811d0a66330c20c8922820b4f5c05b80a308ba11649b684f70bbe0764082822520d2330a0a8c0ef043203742d789390fd90506086823d248e075487a8e3f0f961ccc0a0917f155a355c1d2878b23090506086815b0662075408e842d1ade330a08ec10d023a0754a3f9445047e147c0158117070210640a08151166508f60ea823c847f51fca22851f00560da41d981ce847b03bc3b1950683ab04341c293a103ce0e5408ec1d50239079e3ca81e7079d07560ea81e1203d000e001825c82af000c0ab40f9800603e2082c0030209068600181a0835b000c0d640218006008203ec00300f9005e0018016811f000c047423980060d42118c003063108b60018830844b000c37d422380061a9a0bcc00302f1087600186b48423000c39e40078006001a0fcc0030dfd073e001860c839b000c35f41c180061bd20dbc0030c6901860018060836b000c1a041b1800610f20cdc00309d9060600184e882ef000c263416f800610920b6c00307cd05ae001835a80af000c02b415d800609120a9c0030449053e100953482671ca428d412d8d3605b2087c0030e3a1a8c1b740e19ce6178a069c00d015d03465f38648813f000c2d882150b46064c070812d021e02dc73685e70bbe11644b48c87020a0dec2d5833f01ba16bc109816b2826327c98880d10006064c04a873d013d034600181a501a2034c116412d832603842f385af0b624a7ca2e809081bb179c2d185b101ba4a7c05b810f8122504c914837281bb000c10a819301c209b400d85e70bbe16bc2d585b1042604340489413262204b406e837f109a04142338e0304590386070815281cb16ac2d8833e81c316c42d1817524520dcc9d380b681bb117426940c7926e2e4205bc4b904390266a118000812b067c916403f808600fa039c45d0c3d01be1348238806700cc852900500de3e74328877d0fa601cc139909880e7152c0018033214a01bc7ce86510eee1cdc3be87490eea1ccc1c9853b200a00e4005837116ea0e5c48a804b2136428c2cd90651706073c4b588db196901be01990a50a76401401c907500de4264021803f213601cc0da87750fae22c484e89151ca901ce0379099006642940ec81c120c901be0018033214a14ec80290750102002c198839511e253a473b817d016e07840ec8241210e419400d810d000205c400f8059048e179c2e5896b0422380c37f83e700e622d2019d005006642641ca85e50a8600048438323110e4192019c5e52846428ca148f9d0a960c8c832804d1022401401980bb072e01bc3a38751039a41d2044c149012502162d8802d810a08240164085aa862c949978ce9010a39d46464085805a022467280850a263382044c7bf10b21f143dd8c87001a048c251933506ba48c41a98707010a32bc17793ce810b0034099402d805a4cbcaa1800d19d22f645928ce5013216fc0c381330a2607e467081230d2e02146468927267502166438ce70e0e351c66f832d271e310a016c00d1521001600186cf06a1000e0019537021e00b40028f37000608f4a16866d011237346dc8d991b4a36541c2853b049606dc3be87551b46366404087391b5100b60028f37000619b41d080030cda) (ReplayFast.packedGroup 6 0x3e5c195923c81371c9c04d40538bca014a064cc870b1901fe374863d048d00a664b82ef165d0046643801110de00a2008c0eb190e11840648c9919e631cc6838b310c5a112403f857d01b63414008825b01d30abc5d5401187ba1f043e287bd10161eec3c98329085203cc625816501d21a4c15a822900220b640dd81e517bd036e0cf80da80ff32646438d07001a2a740cf846100fe341406dd36d0b62136a03fc4490c5a063403f8baa819303ac643800d09360324a59810705de036c5498cf10c1206b206dc2451d4d032600680c9148a2c3c5978b2716061824a0b8aed02722bec1948d830279032600680c91d4e036c4138c9715361f1c38682ef2a8d03ae22c823d241d036e753882110160ca440e886b0c122284075857d00ce04e461d40c9991e33c40c482ef033900a600686811a8e1114064869700522a4c6788b27030e2fe438381230ed63032014c3dd01b6057c0918b2f0c5a2fe42148aed100e4e3c42f802915f5036e1ee92e51042202c19480db271e2bea06dc3dd25ca20844058329100a107c5fc938f17d503265988bf92722305c31180db0191006e00d94188213157c97a40fb8d1a305207cc71b0c3614b2076c847032e0462023c10b08b213dc050822302ea011a068c091192502e625b927505de4e2a04cc21302aa026405f8003059902d654e8d0107aa3412032c1d910e9011e023806480c71464031408f8b5e089200ac525002901fe157842e80cb0814116404b888a0582016c1870171006e07a80fa8033023c9ca40158a2a0062008c2290525000e0868109000649e439682130029000e0868003051200b4001810d04d6000c086800b0036168c2d5804b10460042025c5e5073100b61358b6e8037000c086801104d600340bb845d05550046a9b810d001a006c00180110b62019422c802d0096142a032c10d002b00340018176802354dc086802f001a491c00180650022005428581a2802b0434222848f002901963c886b312e6166c71a92a722e60e548164011aa6e043400180110a16330a008c4592a6e003400d810d0006001c008881f10a206442fd81b51151012e25f83ef103d005613582890e990046144826b1831000e0018011021a152422e813a80231b3c364932c8007004433a8003021a152409d4011802a0434008800d0e82114410c4003802216dc0014015802216c412f401180b2152408680dd046204240068e1f285a006c00a86750cd206c422e804b086e01ec06882410256019426e801127ea25440d180671b8a01fc0f0879080cb04242a48059021a037411880150cea19a403d8e1f03620344095819b001a11740329247285a03e41cf81f701da073c05a80ed03fe073a07cc00d248e01641d180f9066a073c0ff80b481f30dd49eb86af0d82072a00ac0590a92005413440dd834e148403181d0802b16dc00a40ad815a433485983ff218502b6a7f84191b4d01fe73b83872345005636180590d92073400593a100fe0052031c5270bf21cc2001c6cf0006003411f810d27c6002c07c85af002a02b42fc861700c6037408080a9114a2b32056c00b0b5e03e436486cf0a9209e40058247265a0064056400380161b0c2a4867d0c2619e40d8800303ea07aca9a80dd2a19004607085490472043413281bb0b9601642d1871304d21c8c12980110d5e0344360820d283109a631181dd0c3d099611c825f821a038406e821512a1094e00581b10731093e00684f101be16bc12783d1199e129c661424f849e12ac54e424f954e129c550414788d6051c20480ea833b18240ce4245a4e239d2118c1eb231908ae01c8413005d065e39084b1032d082e0b68be683db08ac13c41e38a8600c20ebcc87027d071623e9508835b06340cec70d0866232a0bfd2132a520efa087d5370fda412c291839502e2043ca9b904b21fe00cc2098cc282ef0a2413588e6827f0034a05413b86fe188a087c10d0fd9038612283ec81af00cc1299136817f3904395929d086e035c05f80390b1a46e40f080d2817f067494e8437017d035e0ce92790dd2093c21b872b01ae4a749f18c9d00720034070804d809a2a6a070c00d01c2043c1ea8a53153a291415382e914ea1b0453e410f9a0a2e9c59682e9054e07b2070cba51656340415382e9188a1b0463640d7886e4f8c06b819d0e564a749f1800d11ce003412780e105e22cac52283d5165903865d58d01055a0fd401c40d781ae305205fc24f1939022633c86a101c23494087858c810f19e4a1f86a10abe15743b8932f2a11020612f877080f71b0c05f405b8536206440b85610bca544440b404da7aa340a003c00d0b6e16bc00387e901bd001e0be85b70b4a16bca1186b306d24b1406f85a50b6e0da42d9800b0d9a1b1c367831b033e1164a408231010e001c07a8177077e1814135883e808716dc2d78124807340bc8918081007201347e48089231e14ec8b4804300f6016c02c917d21e2543c0e2864d23021df445887d304e645d2021c04d1f92010c8ba802f027e0bda082c725035902260268fc9011250a48ba4089866217942a0902f224645a42c68395010210dc0be895505ee04ec499406b990e502a029c1050b0a184c454404d82fe463c2f2902f00d21cfc19190f10ffa0134029808922e9013681780bb009a460444a806b005d05fe81780bb224645a429d808104fe))) (q (q (ReplayFast.packedGroup 6 0x2e9c0cf94b51a060c2c157820f0166009c08d93d70ae2103a013c00d153202341c28189061602e46828ce50966516ca798c1318de4d9c96281390b0e009a015c4370b1900a6000929c8043004c68182af174d007e00f80210536397c00680130b1a00745c8802b1f66328c645401f803e0034009801d0185007ea92829b016617540108533003d0086010800d0026007404b8a82804325945d2401f88560efa00ec01d001a004c02682af015d0076048800d0092549414d82ab004200741578bab15aa221473a87c50ed21d6c0148b9b096e0234016801f017900a60488ad51cea1efc42c8085096a065401b8697170e2e8c360935f045212fc03f8052803b06340488d0700522cbc38683150f8a1efc3b487bb10b200746668085096a012c0a38cf880970034099851315890076683870d031a024401483150f8a1da4597808d0626007409b8c70809300349978021009233341e980131a0501261578b9b07a600d60098ba68043294c1578a9a802700842f3929f0bbe000401085b10026013c05b40218bca16c42d78215042600d404f805100ce4d9c01040358426004c2d885af042a17640008003013e205c5cd8b911756294c56a808d029640fc0c290388067061c0c68b0e8043004c2e480491b21004e009800312d6000407280348027168c2d5800101b616c40098021006604744ad8372806751fc1aa94590069008640085e5013e179c2ef85a30b56000406d8215001616c42d781c302de03b426e81af022e0d3c2e040138bce177c2d185b10b56002c00981c30602008410e40138b4616ac00080db001620042f2809f05c2084c2d885af12ea0ecc9a0824b01da012c43181171309003e007812f265e4d02007c0930016152c000800f0026502c0bb83430bf207d403b40138a960d0c0098001022a11741bf40138a96003ca4e854b0686508c00082890025003e0729423001a000400782670112239ca9b800d0002003c1338089002721b4000815515da29942be81011f1a0a7c15e803300b614fc09881bc801f003c00082610bbe179c0b685af17cd003e0008261268216dc2a594230c4605549b58013001e0d0c01c806a81130004043c0d704a2095c017407d801a0b3a035d2d9022a15cc96b806b08b6508c4d7800d03ae0efc7cb81f080d7116ca1189af001a1bac379828100fa36d4244806b0502002c9eb81fb03a610d408b80ae80bb4f5c02e40778ae61e12038c1c9035101be5c292c5110901b618887c110c204f2029c4fd09fe1ba442740398a8a00e42af87ce809f20ec1df4039a89a008c2a285cf10760efca25800d0bca01aa018c153005d00ae64a83cd1505008e01580e10cf2151400080308033014c00c802b022900661c28fc11f2200641d1803b1f9616c40f186790072102c011833680574dac04380130111008e3e587330a8a0c8c7d580310b9e162433c815d0abe00e47e1842324ba3f1c210847d1b0d00661c28fc10a8a39dc12080310b9e19cc0b680188013002498f401f80d225ea00ac1590145000604780150056024400f800100da01bc31194230f3e0d0c3d2836b0ee21314120800f004607741ac822f00e2019c7ec80332a2e013a038c0a903723e345ac8033009f013c038406f802a0004015806d284619f4717406d802a00ac006825d0355014649c8067025a4d9c0714015805620040018014805701b4015805080db007c00681710b6e16c41ce83a1281602bc918806d00de00fc0788155036501bea0581f7015e0eec3fb80b1244a10d41b6951a8057003406f85e5001a037c2d185af016e007c0058213013e0284923806f021e019c2be9367045e1d7c01581be80df003406f85af028602dc109810d013e01dc10685e700ba0ad415d82830afa07e403740a1801a005406f407780ee00349a085b1035501de0b9800d268216c4110405180a2254202fc05f2a22156c28b86390ac206049f182190b6e052477982fd02f9017e9f1800b043216942d988df0d860362023d31b025e16b40aa931b016e172400585a90b42087a011c19f08b24ff200ac5e5002a16bc04f8213008e008c15a82bf088a1bb200ac5e5002a16c402f40238b620054011805f900202da011c5b1002a179c02382b50b5e027c109810b00464cb405b4023841a136c9b380672a2e1fec23d81c0802b011c15f82b50b5616bc2d8809f0426002c2e485e7041a084402e81af002a008c996929f2846111403984db044e4d9c3769517123222e2011c5b10045011e02385e700ed011e2d882130bce011c05085b1016e084c15d85a3001616ac32081c70e5208340cf929f08b2017c2ef8178808f084c04f85b10b5e01dc05082bb05360034ab78283016e4cb494f80eb0c46508c22284db0dc624ac081939125ba177c0b7804681430b0c64380b680ef16c410980770586321c01140778b9216ac2d185af0b62027c109800d00160aec07a86e50c8201dc0e3817902d606bc00a8023033e4cb494f81670142111426d83b30fe6032ca8b943480ef16bc2e482bb03f2168c2d5800b0dca16c404f8213053607dc4b58283077e0124701934708ee111499682028047172410685af013e084c0068951004615f4a8b81f700ee25ac02e81b5077e012415d81c5268d008e0068951056a0174a8b806726ce1364011405d839601740bf406d826a01b206dd2131706) (ReplayFast.packedGroup 6 0x12c0008037017d012e009820f0026049c09f4037886e117a015c00104c60072011c94d041d007600e8029003a008c00e80130056004c054800101a6011c0458063005a3ecc0fb839f04aa00dc0d94023886e188a00ec02d0026007402580a90046004c036800900fe0bb40238001102e034a025c01d00c2188a00ec01d00a2004c0254051802602c200ec0630026007403c8c17015201f45fd818d0a26303c24d8199267500760168445003a023c22e8933002600240d9806d01664b6c38b860f090e0194028408f803a0184038c04700e101fe68083d500d501c600082cc803b00749c88013001204840318c9900ee033c00a83d31912144c64892e110e61da404889330b1e2c3a00ed391003a01c400080910326011ca784071800224cc8b740638026000403180b500e201fc311808f014a3e2c006408f802600a409f40718026075a031c0130b6e013e027800880c31174016405f8026000402f402d805a004c2c68063005a150c0098323008e0184000868b0a2e026c107895b040d018e01680610026000403181d50251018ea25802d800202fc01680458026083a016c061008a000490d806100021a3460a802d008e1a04009800917f60aac03c818d00d253ac3e08787079a30244a681bb10122dba016c061001e000434680450412486c01681a505562dbc00382e702f9018600080bf00c216dc077808a80c3188c01c8013041e018c00980610171018e0008d230e4a082a030c0130002018404588a911ee05444334061808a00042a485a7012501160478071008a018c11d85210002067c030408f808a018c000823b008e08dc95485190a420a82038c04500c608ec300823700e214642908001008e4aa4150407180261a040cf820f05ba05d4466923280c34b44954806080c70334000811500020fac0234045808a067c031828f0002044a031c00100e23a8c0314071833e0112031d2330089013600980630119011604580130002169c2da808f008a0c8c92d4045811616dc022801300021a34038809900c60234119892b0ca6013204cc04724d101c6000808b0b6a169c04c40458116004c0008549007217e42db81832566348c1e182b9011a018c9458045049a083a031c1c9041d011e0018013000202fc1078047002602e2023c071016e00e404585b50b4e000c0008b6b00c6011c06d833d011901c60018001017e022c2db85b50b4e004c39780bd0132053c0388046817b000c00080bf0026083c05cc563027d02de000826b00020a24051c01301510126024803c8117004c092406d819e01da02ecb8300b9014e152806c809f022c05183c500a5003600680c280970034027400b8016012a010c00d004101c60058070816b0034aa7404d801a013204dc00b0135017e006805e80c7002c03140b3801a02d2058c00d10ed028e00680a2815f002c0ab40ab80160682054c00d11cd029600680d481430034055409f80160c0204cc00b12f1025e00689608127002c398408f80161902046c00b04f5022600581f480ff00345624079801a299203bc00d150501ae0068a9c80b700345294053801a2a3a028c00d152d013e042821a809715249e881f500f5011e006804a806700047df805b001e3f44a7483951f250016009800480430c44187818d153500560c780d10065002600a8c87002a0004672800b19fa01440068053192a502c0108d050e36011c5968977088a111c67780f7108601e42968517001100860288cfd00a6325493687bf10b21f143dd8835001a502c06f8a9919ca0f4400084a70d2211142238cef02b62cb4010804f1826183c243405199fa00540008ce5001a014418f804718de34142538053192a0b8c96d8445088e090c0b481b719dd014600a843700a1014e21b801480a333f46728b2d0952003454c818f192a1c6406f940b07a2008496d8315088a111c3e28cef0f76013c60982a9174d013e0058001002a329c41d83db01f20ccc682862908d633da010c17d022100566728d0300422cb40278c95002a33f422684a912ee4c14967952518de04e46094015809e003400a801f043100560108b2d009e325400a8ccb1a060004672853319de18b42249453265e3412027c02919ca340c0108b2d19fa113402880531826390c68286090a1e31bc14a804e80a7340c02882ad174d0146000805127c63412028c0291a0633943048021165a33f4226818b10fa20cc28792410c56304c63786c1188d00866818ce5001a024454c8cfd089a0f2c66c8021013233f467280c1094e12441278d0526c233da027cc47054e2e9a010c09900423252024c00d0092004c0008219253a02ba025c0130002086400180be809300340ff8201009600340ff820100260124a86404ba7ae0124000800b0ad62e0c0f6804b0a9209aa025c013287207da024c001001616d42d38049077e15ac5c180db247622aa024c01312c100f600680011f66004c00080af253a08644a68960806f0004001922a801f004c006800e805b098c32980fa804f142c6da80308037009c006802d0036099c90d88e72a9e14cc651402d800605dc04285330fbd009e2c6802d004e00340bb80850a660fc40ed402d804e003405780850a66000c3ef402784ce009c90d81e70cb6479c8bc90b3221e453401e80c50149009e1c2921b1ced0056006838501be003454c8385002a)) (q (ReplayFast.packedGroup 5 0x4cb2011c0ad03c200c2010d231008900460118d01190e012c64c801101d2341a008c04d009632640118d0101222cc403580090b761f0440580210066321c6678d07010a144c67d849d0a6633cc22483dd0c5a109c1a38010809b013c683804b193201ac004829b0b761f143dd87c110c2008c6808091166201345ef8051079a33740199231199e0d741ba808519f61274091846d08d21b6403a83fb0cc501460278d07042e0022027c023190e3402026c04b03e60112025c0091756012c026829b056e0b046258d07024218bc2bb93910cba082442f81fd17bd01360118d010096305c5d58ce9009a321c683404d8012192c15685772abe512c31191968097008c5fc8d008047008c0354007803a001c02f82aa80470f5400440138026008a021c01300d90036009800c8013004c004403d8026077a01dc013023d00de00980c68067004c050402f80260532010c0130149004600882c50cca019c41387c7004100b612484dc804f08ac007c02b001e006e00980c88033000c01e400f8016003c009801900b207bc016804f03ae04fc042801b0a66009c01b8081011900b601585331f2e4f5c025401983ce025c0148022801f54dc005c00b001e3f02005c00b072a3e42005c00b000e39ec00e400b803209040058fcf1f96105c198879106c1006600e800b1f9e3f2c20b802b09e20cc43588f910f2202743e8882b076a00ba005c00b048215247c8802d00323f2c0218fc5071e39da00cc019083200ba016cf9100560cc498d80071f961e4401981450b6e2c82005c0190a9200b4057801d000e01247e5800b07fe17dc7e3401980323f3429c803b1f96152400380431f8a3e4477287cb0fae0e3c7da945706c20e941208062807700647e685391f223b343ea875700760cc424787911f6a3874019401f8026007c107404ba53a083a024c049009619a403d404b8c32184c04481e903ad012630d802c8017002c0314047800253da00ac18d00290066a2680188087004c65a40078002001a014c029005500f6340802a806f146406e402b802600f42a18c61006e013422d8037007a150c0458013009a169c04f800106464a2c01c802b2a1100f603880430366011c025803d0116004c000804907120e7c0fb813e809b00dc0458013009a03fc2d385b500a200e40158135015501460238037009a03fc07e817b002600f40e8856b0aca0efc09f404d806e022c026956d088218fc046404d8116013400085a70b6a036a026c04d0212011c01e404d8026000402681350d1900ae021851d0055013601b863b008e012c00080390c2a1a3c393803d011655bc026805c8097022c2db801c806f) (q (ReplayFast.packedGroup 4 0xc0008019003e07bc019816905ba002c02c81050055002e5b5800a802700ac003801c802300a4022400b801600f2006c0a712d9002600480428017530c0234009990e00240268077002a3234003801100121c240488b0f0036324434b81230ed6009464b8609001602ec006816300ce004c09c805c8037144c006400b990e325c00480070e1e002c00d809100ee004400a802f161e012c64485131922323434b81230ed639da005c03728963e9c003802100160cc46468031080e3fcc2a48e6e804300dca258ff9033e0082017c2df00ed00869fe94b28037002c0cf80e7033e002ca2580370036096401f805500ae067c1a1942d01061464a598223240e47e495390c88037000400580372896477c29994b28017000c00580070022323425a8091161d002e005845d006d002e0278b910016003400d8fe507360082005cfe31ff600bc01d894b0015013e004804d9912012e1e98076808f09840438024807b0a241358025804a0022019d2b300723862012c03d00f2028c1e9870f0c96001c023954d180e004460685130c5a303c0198bfb0d0211146059391004a4b82023c64b2a9a0f4c6038513181e00cc6a38bfa8067001c008830b012215f457684a3272206b2018cfa71fca10747ff400780024f8c018871f000e4cb2018c71f008e) (ReplayFast.packedGroup 3 0x2011c00385f900060012003c001007900160028bdb00924dea001c001000a000c13585f90a9a00ac003807302290016009800528960afc002803904d500160008013000604541358241001a002428e800b270e39dc011838500090026006826b0c0e0044104800325ae0b3401a844500122dfc02d806f07aa014c5d2845d1751003613582410022000c006800b1f66080414882cd012a4e1c73b8385005a08d41c4400d84521114008820900060b3404a950480170034001c0170026090403480010016003c95e877d0fa6000c0209537004e0d840a088928017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31150 : (runProg 6 (evenMask 217) (s31150,get4 s31150 0) p31150).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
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
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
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
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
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
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h18 h36 h40 h74 h76 h82 h84 h86 h88 h100 h104 h106 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u118 (R u88 (R u86 Z1106 86) 88) 118)
  have u94 := (R u118 (R u88 (R u86 Z1117 86) 88) 118)
  have u70 := (R u118 (R u88 (R u86 Z1118 86) 88) 118)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s31150 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3704,(R (R Z6885 u70 70) u74 74),(R u1 Z3 1)⟩,⟨(R u88 Z1162 88),Z4648,Z7841,(R u88 Z1162 88)⟩,⟨Z2142,Z5538,Z2142,Z2142⟩,⟨(R u113 Z2956 113),(R Z6078 u70 70),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3886,(R Z7102 u74 74),(R u1 Z200 1)⟩,⟨Z1366,Z4848,Z1366,Z1366⟩,⟨Z2340,Z5701,Z2340,Z2340⟩,⟨Z3115,Z6292,Z3115,Z3115⟩⟩,⟨⟨(R u76 Z599 76),(R Z4212 u84 84),(R Z7349 u94 94),(R u76 Z599 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5127,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2503,(R (R Z5785 u36 36) u100 100),Z2503,Z2503⟩,⟨(R u127 Z3261 127),Z6538,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4482,Z7662,(R u79 Z754 79)⟩,⟨Z1922,(R Z5243 u84 84),Z1922,Z1922⟩,⟨Z2678,(R Z5883 u74 74),Z2678,Z2678⟩,⟨Z3498,Z6692,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3737,(R Z6931 u70 70),(R u65 Z28 65)⟩,⟨(R Z1256 u17 17),Z4698,(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z2189,(R Z5559 u106 106),Z2189,Z2189⟩,⟨Z3013,(R Z6118 u74 74),Z3013,Z3013⟩⟩,⟨⟨(R u15 Z320 15),Z4008,(R (R Z7123 u74 74) u94 94),(R u15 Z320 15)⟩,⟨Z1398,(R Z4869 u106 106),Z1398,Z1398⟩,⟨Z2357,(R Z5725 u106 106),Z2357,Z2357⟩,⟨(R u127 Z3152 127),(R Z6408 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4330 u36 36) u100 100),(R (R Z7412 u85 85) u94 94),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5148 u36 36) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2531 113),Z5802,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3294 127),Z6567,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z792 79),Z4520,(R Z7693 u94 94),(R u79 Z792 79)⟩,⟨(R u118 Z1967 118),(R (R (R Z5271 u36 36) u84 84) u100 100),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u118 Z2781 118),Z5968,(R u118 Z2781 118),(R u118 Z2781 118)⟩,⟨Z3559,(R Z6740 u74 74),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3774,(R (R Z6991 u70 70) u94 94),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1288,Z4756,Z1288,Z1288⟩,⟨Z2240,(R (R Z5608 u36 36) u100 100),Z2240,Z2240⟩,⟨(R u127 Z3057 127),(R Z6151 u74 74),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4048,(R Z7159 u74 74),(R (R Z401 u70 70) u104 104)⟩,⟨(R u76 Z1439 76),Z4893,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2377,(R (R Z5753 u36 36) u100 100),Z2377,Z2377⟩,⟨(R Z3203 u54 54),(R Z6452 u94 94),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z689,Z4386,(R Z7580 u94 94),Z689⟩,⟨(R (R Z1760 u100 100) u106 106),Z5166,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z5832,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3328,Z6600,Z3328,Z3328⟩⟩,⟨⟨Z934,(R (R Z4568 u36 36) u100 100),(R Z7731 u94 94),Z934⟩,⟨Z2029,(R (R Z5295 u84 84) u106 106),Z2029,Z2029⟩,⟨(R u63 Z2821 63),Z6008,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3616,Z6819,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3860,(R Z7055 u74 74),(R u65 Z128 65)⟩,⟨(R (R (R Z1335 u74 74) u82 82) u94 94),Z4814,(R (R (R Z1335 u74 74) u82 82) u94 94),(R (R (R Z1335 u74 74) u82 82) u94 94)⟩,⟨Z2295,Z5660,Z2295,Z2295⟩,⟨Z3095,(R Z6250 u94 94),Z3095,Z3095⟩⟩,⟨⟨(R Z482 u12 12),(R Z4164 u106 106),(R Z7321 u94 94),(R Z482 u12 12)⟩,⟨Z1503,(R Z5072 u84 84),Z1503,Z1503⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R Z5769 u36 36) u100 100) u106 106),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3242 63),(R Z6498 u94 94),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4440,Z7626,(R u15 Z732 15)⟩,⟨Z1874,Z5191,Z1874,Z1874⟩,⟨(R u113 Z2624 113),(R Z5850 u106 106),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3418,Z6659,Z3418,Z3418⟩⟩,⟨⟨(R u18 Z985 18),Z4602,Z7762,(R u18 Z985 18)⟩,⟨Z2104,(R Z5474 u106 106),Z2104,Z2104⟩,⟨(R u88 Z2892 88),(R (R Z6043 u70 70) u85 85),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3651,Z6843,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3718,(R (R Z6893 u70 70) u74 74),(R u1 Z9 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z4658 u106 106),Z7850,(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2146,(R (R Z5543 u36 36) u100 100),Z2146,Z2146⟩,⟨Z2977,(R Z6084 u70 70),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z238 65),Z3939,(R Z7108 u74 74),(R u65 Z238 65)⟩,⟨Z1375,Z4857,Z1375,Z1375⟩,⟨Z2344,(R (R Z5708 u36 36) u100 100),Z2344,Z2344⟩,⟨Z3119,(R Z6310 u85 85),Z3119,Z3119⟩⟩,⟨⟨(R u76 Z609 76),(R Z4222 u84 84),Z7356,(R u76 Z609 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5135,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2510 49),(R Z5789 u106 106),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3266 63),Z6547,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4494,Z7674,(R u15 Z761 15)⟩,⟨(R u40 Z1926 40),(R Z5249 u84 84),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z5911 u94 94),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3517,Z6707,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3745,(R Z6972 u70 70),(R u65 Z32 65)⟩,⟨Z1262,Z4710,Z1262,Z1262⟩,⟨Z2212,(R Z5567 u106 106),Z2212,Z2212⟩,⟨(R Z3017 u106 106),(R (R Z6126 u74 74) u94 94),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u79 Z335 79),Z4016,(R Z7128 u74 74),(R u79 Z335 79)⟩,⟨Z1405,(R Z4876 u106 106),Z1405,Z1405⟩,⟨Z2361,(R Z5732 u106 106),Z2361,Z2361⟩,⟨(R u127 Z3163 127),Z6414,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4344 u106 106),(R (R Z7436 u85 85) u94 94),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5152 u36 36) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2535 113),Z5807,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3298 127),Z6572,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4534,(R Z7707 u94 94),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 Z1980 40),(R (R (R Z5275 u36 36) u84 84) u100 100),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u118 Z2790 118),(R Z5986 u94 94),(R u118 Z2790 118),(R u118 Z2790 118)⟩,⟨Z3575,(R Z6747 u74 74),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3800,(R Z6997 u70 70),(R u1 Z89 1)⟩,⟨Z1294,Z4765,Z1294,Z1294⟩,⟨Z2245,(R (R Z5615 u36 36) u100 100),Z2245,Z2245⟩,⟨Z3068,(R Z6156 u74 74),Z3068,Z3068⟩⟩,⟨⟨(R u1 Z424 1),Z4134,(R Z7164 u74 74),(R u1 Z424 1)⟩,⟨Z1455,Z4901,Z1455,Z1455⟩,⟨Z2384,(R (R Z5757 u36 36) u100 100),Z2384,Z2384⟩,⟨(R u118 Z3214 118),Z6460,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨Z695,Z4402,(R Z7587 u94 94),Z695⟩,⟨(R Z1786 u36 36),(R Z5173 u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u118 (R u113 Z2572 113) 118),Z5836,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3357,Z6611,Z3357,Z3357⟩⟩,⟨⟨Z961,(R (R Z4578 u36 36) u100 100),Z7740,Z961⟩,⟨(R u40 Z2038 40),(R Z5303 u84 84),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u127 Z2840 127),Z6015,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3620,Z6824,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z141,Z3868,(R Z7062 u74 74),Z141⟩,⟨(R (R (R Z1339 u74 74) u82 82) u94 94),Z4818,(R (R (R Z1339 u74 74) u82 82) u94 94),(R (R (R Z1339 u74 74) u82 82) u94 94)⟩,⟨Z2317,(R (R Z5664 u36 36) u100 100),Z2317,Z2317⟩,⟨Z3100,Z6256,Z3100,Z3100⟩⟩,⟨⟨Z512,Z4172,Z7329,Z512⟩,⟨Z1510,Z5103,Z1510,Z1510⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R (R Z5773 u36 36) u100 100) u106 106),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3249 127),(R Z6510 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4452,(R Z7638 u94 94),(R u79 Z742 79)⟩,⟨Z1887,(R Z5222 u84 84),Z1887,Z1887⟩,⟨(R u113 Z2635 113),Z5855,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3456,Z6664,Z3456,Z3456⟩⟩,⟨⟨Z1037,Z4610,Z7770,Z1037⟩,⟨Z2109,Z5510,Z2109,Z2109⟩,⟨Z2912,(R Z6056 u70 70),Z2912,Z2912⟩,⟨Z3666,Z6851,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3725,(R Z6919 u70 70),(R u65 Z20 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z4670 u106 106),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2150,(R (R Z5547 u36 36) u100 100),Z2150,Z2150⟩,⟨Z2989,(R Z6090 u70 70),Z2989,Z2989⟩⟩,⟨⟨Z269,(R Z3984 u84 84),(R Z7113 u74 74),Z269⟩,⟨Z1382,(R (R (R Z4861 u36 36) u100 100) u106 106),Z1382,Z1382⟩,⟨Z2349,(R (R Z5712 u36 36) u100 100),Z2349,Z2349⟩,⟨Z3123,(R Z6326 u85 85),Z3123,Z3123⟩⟩,⟨⟨(R u76 (R Z613 u74 74) 76),(R Z4234 u84 84),Z7361,(R u76 (R Z613 u74 74) 76)⟩,⟨(R Z1628 u24 24),Z5140,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2518 49),Z5794,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3270 63),Z6552,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4502,Z7681,(R u15 Z768 15)⟩,⟨Z1933,(R (R (R Z5258 u36 36) u84 84) u100 100),Z1933,Z1933⟩,⟨(R u49 Z2712 49),Z5943,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3524,(R Z6719 u70 70),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3759,(R Z6978 u70 70),(R u1 Z37 1)⟩,⟨Z1273,Z4718,Z1273,Z1273⟩,⟨Z2223,Z5577,Z2223,Z2223⟩,⟨(R u63 Z3031 63),(R Z6132 u74 74),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4030,(R Z7133 u74 74),(R u79 Z344 79)⟩,⟨(R Z1418 u12 12),Z4880,(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2365,(R Z5736 u106 106),Z2365,Z2365⟩,⟨Z3177,Z6428,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z657 79),Z4360,(R Z7479 u85 85),(R u79 Z657 79)⟩,⟨Z1712,(R (R Z5156 u36 36) u100 100),Z1712,Z1712⟩,⟨(R u113 Z2539 113),(R Z5817 u106 106),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3317,Z6586,Z3317,Z3317⟩⟩,⟨⟨(R (R u18 (R Z885 u17 17) 18) u22 22),Z4546,(R Z7718 u94 94),(R (R u18 (R Z885 u17 17) 18) u22 22)⟩,⟨Z2015,(R Z5281 u84 84),Z2015,Z2015⟩,⟨(R u118 (R u86 Z2795 86) 118),Z5991,(R u118 (R u86 Z2795 86) 118),(R u118 (R u86 Z2795 86) 118)⟩,⟨Z3582,Z6775,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3829,(R Z7011 u70 70),(R u1 Z103 1)⟩,⟨(R u18 Z1299 18),(R Z4773 u84 84),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z5633 u106 106),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z3082,(R Z6167 u74 74),Z3082,Z3082⟩⟩,⟨⟨(R u65 Z449 65),Z4142,(R Z7171 u74 74),(R u65 Z449 65)⟩,⟨Z1470,(R Z5061 u84 84),Z1470,Z1470⟩,⟨Z2394,(R (R (R Z5761 u36 36) u100 100) u106 106),Z2394,Z2394⟩,⟨(R Z3226 u94 94),Z6480,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R (R Z719 u70 70) u74 74),Z4418,Z7600,(R (R Z719 u70 70) u74 74)⟩,⟨Z1809,(R Z5177 u106 106),Z1809,Z1809⟩,⟨(R u49 Z2596 49),(R Z5840 u106 106),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3375,Z6616,Z3375,Z3375⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z4586 u36 36) u100 100),Z7745,(R Z967 u84 84)⟩,⟨(R u40 Z2045 40),(R (R Z5421 u36 36) u100 100),(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R u127 Z2849 127),Z6027,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3637,(R Z6829 u94 94),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3876,(R Z7067 u74 74),(R (R Z165 u12 12) u36 36)⟩,⟨Z1344,Z4825,Z1344,Z1344⟩,⟨Z2326,(R (R Z5670 u36 36) u100 100),Z2326,Z2326⟩,⟨Z3107,Z6272,Z3107,Z3107⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4180,Z7338,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1519,(R Z5108 u106 106),Z1519,Z1519⟩,⟨Z2454,(R (R Z5777 u36 36) u100 100),Z2454,Z2454⟩,⟨(R u127 Z3253 127),(R Z6516 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4460,Z7644,(R u79 Z746 79)⟩,⟨Z1896,(R Z5226 u84 84),Z1896,Z1896⟩,⟨Z2654,Z5860,Z2654,Z2654⟩,⟨Z3465,Z6672,Z3465,Z3465⟩⟩,⟨⟨(R (R Z1048 u17 17) u22 22),(R Z4624 u106 106),Z7804,(R (R Z1048 u17 17) u22 22)⟩,⟨(R Z2133 u106 106),(R (R Z5522 u36 36) u100 100),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u49 Z2932 49),(R Z6063 u70 70),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3690,Z6870,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3730,(R Z6924 u70 70),(R u65 Z24 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4684,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2154,(R Z5552 u106 106),Z2154,Z2154⟩,⟨Z3002,(R Z6099 u70 70),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z308 15),Z4000,(R (R Z7118 u74 74) u94 94),(R u15 Z308 15)⟩,⟨Z1393,(R (R Z4865 u36 36) u100 100),Z1393,Z1393⟩,⟨Z2353,(R (R Z5716 u36 36) u100 100),Z2353,Z2353⟩,⟨(R u63 Z3128 63),(R Z6338 u85 85),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u76 (R Z617 u74 74) 76),(R Z4242 u84 84),Z7389,(R u76 (R Z617 u74 74) 76)⟩,⟨(R u88 Z1649 88),Z5144,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2527 113),(R Z5798 u106 106),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3274 63),Z6558,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z788 79),Z4512,(R Z7688 u94 94),(R u79 Z788 79)⟩,⟨Z1942,(R Z5267 u84 84),Z1942,Z1942⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z5958 u74 74),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3542,(R Z6728 u70 70),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3764,(R (R Z6983 u70 70) u94 94),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1283,Z4726,Z1283,Z1283⟩,⟨Z2230,Z5585,Z2230,Z2230⟩,⟨(R u127 Z3049 127),(R Z6139 u74 74),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u40 Z357 40),Z4038,(R Z7146 u74 74),(R u40 Z357 40)⟩,⟨Z1427,(R Z4885 u106 106),Z1427,Z1427⟩,⟨Z2369,Z5742,Z2369,Z2369⟩,⟨(R Z3199 u54 54),Z6438,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z669,Z4376,Z7573,Z669⟩,⟨(R Z1735 u36 36),Z5162,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2544 49),(R Z5822 u106 106),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3321,Z6592,Z3321,Z3321⟩⟩,⟨⟨(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R Z4558 u36 36) u100 100),(R Z7724 u94 94),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨(R Z2024 u104 104),(R Z5289 u84 84),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u118 Z2800 118),Z5998,(R u118 Z2800 118),(R u118 Z2800 118)⟩,⟨Z3602,Z6808,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3847,(R Z7026 u70 70),(R u65 Z117 65)⟩,⟨(R u18 Z1306 18),(R Z4781 u84 84),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R u76 Z2275 76),(R (R Z5653 u36 36) u100 100),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3088,Z6243,Z3088,Z3088⟩⟩,⟨⟨Z465,Z4154,(R Z7299 u85 85),Z465⟩,⟨(R (R Z1495 u85 85) u94 94),(R (R Z5066 u84 84) u106 106),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2398,(R (R Z5765 u36 36) u100 100),Z2398,Z2398⟩,⟨(R u63 Z3237 63),Z6491,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4430 u36 36) u100 100),Z7611,(R u15 Z726 15)⟩,⟨(R Z1815 u100 100),Z5184,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2610 49),(R Z5846 u106 106),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3395,Z6627,Z3395,Z3395⟩⟩,⟨⟨(R u18 Z974 18),(R Z4594 u106 106),Z7756,(R u18 Z974 18)⟩,⟨(R u40 (R Z2052 u36 36) 40),(R (R (R Z5466 u36 36) u100 100) u106 106),(R u40 (R Z2052 u36 36) 40),(R u40 (R Z2052 u36 36) 40)⟩,⟨Z2859,(R (R Z6032 u70 70) u74 74),Z2859,Z2859⟩,⟨Z3644,(R Z6836 u94 94),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3881,(R (R Z7081 u74 74) u85 85),(R u76 Z178 76)⟩,⟨Z1357,Z4836,Z1357,Z1357⟩,⟨Z2330,(R Z5689 u106 106),Z2330,Z2330⟩,⟨Z3111,Z6280,Z3111,Z3111⟩⟩,⟨⟨(R u79 Z550 79),(R Z4202 u84 84),(R Z7344 u94 94),(R u79 Z550 79)⟩,⟨Z1553,Z5116,Z1553,Z1553⟩,⟨Z2493,(R (R Z5781 u36 36) u100 100),Z2493,Z2493⟩,⟨(R u127 Z3257 127),(R Z6532 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4474 u36 36) u100 100),Z7649,(R u79 Z750 79)⟩,⟨Z1911,(R Z5232 u84 84),Z1911,Z1911⟩,⟨(R Z2668 u36 36),Z5870,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3491,Z6680,Z3491,Z3491⟩⟩,⟨⟨(R Z1151 u24 24),Z4636,Z7834,(R Z1151 u24 24)⟩,⟨Z2138,Z5531,Z2138,Z2138⟩,⟨(R u113 Z2947 113),(R Z6068 u70 70),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3697,Z6875,Z3697,Z3697⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3706,(R (R Z6889 u70 70) u74 74),(R u1 Z4 1)⟩,⟨(R u88 Z1165 88),(R Z4652 u106 106),Z7843,(R u88 Z1165 88)⟩,⟨Z2143,Z5539,Z2143,Z2143⟩,⟨(R u113 Z2958 113),(R Z6079 u70 70),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z201 1),(R Z3907 u84 84),(R Z7104 u74 74),(R u1 Z201 1)⟩,⟨Z1369,(R (R Z4849 u36 36) u100 100),Z1369,Z1369⟩,⟨Z2341,Z5704,Z2341,Z2341⟩,⟨Z3116,(R Z6298 u85 85),Z3116,Z3116⟩⟩,⟨⟨(R u76 Z600 76),(R (R (R Z4214 u36 36) u84 84) u100 100),(R Z7350 u94 94),(R u76 Z600 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5128 u36 36) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2504 u104 104),(R (R Z5786 u36 36) u100 100),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3263 127),Z6539,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4484,Z7663,(R u79 Z755 79)⟩,⟨Z1923,(R Z5245 u84 84),Z1923,Z1923⟩,⟨Z2684,Z5890,Z2684,Z2684⟩,⟨Z3500,Z6699,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3738,(R (R Z6960 u70 70) u94 94),(R u65 Z29 65)⟩,⟨(R Z1257 u17 17),Z4700,(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨Z2191,Z5561,Z2191,Z2191⟩,⟨(R Z3014 u106 106),(R Z6120 u74 74),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4010 u36 36) u100 100),(R (R Z7124 u74 74) u94 94),(R u79 Z328 79)⟩,⟨Z1399,Z4872,Z1399,Z1399⟩,⟨Z2358,Z5726,Z2358,Z2358⟩,⟨(R u127 Z3153 127),Z6410,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4332 u36 36) u100 100),(R Z7429 u85 85),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5149 u36 36) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2532 113),Z5803,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3295 127),Z6568,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z793 79),Z4522,(R Z7694 u94 94),(R u79 Z793 79)⟩,⟨(R (R Z1972 u70 70) u104 104),(R (R (R Z5272 u36 36) u84 84) u100 100),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u118 (R u86 Z2783 86) 118),(R Z5970 u85 85),(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩,⟨Z3560,(R Z6742 u74 74),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3793,(R Z6993 u70 70),(R u65 Z65 65)⟩,⟨(R u18 Z1290 18),Z4757,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2241,(R (R (R Z5610 u36 36) u100 100) u106 106),Z2241,Z2241⟩,⟨(R u127 Z3061 127),(R Z6152 u74 74),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z406,(R Z4122 u84 84),(R Z7160 u74 74),Z406⟩,⟨(R Z1442 u84 84),Z4898,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2378,(R (R (R Z5754 u36 36) u100 100) u106 106),Z2378,Z2378⟩,⟨(R u118 Z3208 118),Z6454,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨Z690,Z4388,(R Z7583 u94 94),Z690⟩,⟨(R (R Z1762 u100 100) u106 106),Z5169,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z5833,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3351,Z6606,Z3351,Z3351⟩⟩,⟨⟨(R Z940 u17 17),(R (R Z4572 u36 36) u100 100),Z7735,(R Z940 u17 17)⟩,⟨(R u40 Z2032 40),(R (R Z5296 u84 84) u106 106),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u63 Z2826 63),Z6010,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3617,Z6820,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3861,(R Z7056 u74 74),(R u65 Z129 65)⟩,⟨(R (R Z1336 u82 82) u94 94),Z4815,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2300,Z5661,Z2300,Z2300⟩,⟨Z3096,(R Z6252 u94 94),Z3096,Z3096⟩⟩,⟨⟨(R Z483 u12 12),Z4166,Z7322,(R Z483 u12 12)⟩,⟨Z1504,Z5094,Z1504,Z1504⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z5770 u36 36) u100 100) u106 106),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3244 63),(R Z6499 u94 94),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4444 u106 106),Z7629,(R u15 Z734 15)⟩,⟨Z1879,Z5192,Z1879,Z1879⟩,⟨(R u113 Z2632 113),(R Z5851 u106 106),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3420,Z6660,Z3420,Z3420⟩⟩,⟨⟨(R u18 Z986 18),Z4604,Z7763,(R u18 Z986 18)⟩,⟨Z2105,Z5487,Z2105,Z2105⟩,⟨(R u118 Z2896 118),(R Z6050 u70 70),(R u118 Z2896 118),(R u118 Z2896 118)⟩,⟨Z3661,Z6844,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3719,(R (R Z6895 u70 70) u74 74),(R u1 Z12 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z4660 u106 106),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2147,(R (R (R Z5544 u36 36) u100 100) u106 106),Z2147,Z2147⟩,⟨Z2978,(R Z6086 u70 70),Z2978,Z2978⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z3978,(R Z7109 u74 74),(R (R Z244 u70 70) u85 85)⟩,⟨Z1376,Z4858,Z1376,Z1376⟩,⟨Z2345,(R (R Z5709 u36 36) u100 100),Z2345,Z2345⟩,⟨Z3120,(R Z6312 u85 85),Z3120,Z3120⟩⟩,⟨⟨(R u76 Z610 76),(R Z4224 u84 84),Z7357,(R u76 Z610 76)⟩,⟨Z1606,Z5136,Z1606,Z1606⟩,⟨(R u49 Z2511 49),Z5790,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3267 63),Z6548,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4496,Z7675,(R u15 Z762 15)⟩,⟨(R u40 Z1928 40),(R (R Z5251 u84 84) u106 106),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R (R Z2697 u84 84) u100 100),Z5915,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3519,Z6708,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3746,(R Z6974 u70 70),(R u65 Z34 65)⟩,⟨Z1265,Z4712,Z1265,Z1265⟩,⟨Z2214,(R Z5568 u106 106),Z2214,Z2214⟩,⟨Z3018,(R (R Z6128 u74 74) u94 94),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z340 79),Z4020,(R Z7129 u74 74),(R u79 Z340 79)⟩,⟨Z1407,Z4877,Z1407,Z1407⟩,⟨Z2362,(R Z5733 u106 106),Z2362,Z2362⟩,⟨(R u127 Z3164 127),Z6416,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4348,(R (R Z7441 u85 85) u94 94),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5153 u36 36) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2536 113),Z5810,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3299 127),Z6578,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u18 Z878 18),Z4538,(R Z7708 u94 94),(R u18 Z878 18)⟩,⟨(R u40 Z1983 40),(R (R (R Z5276 u36 36) u84 84) u100 100),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u118 (R u86 Z2792 86) 118),(R Z5987 u94 94),(R u118 (R u86 Z2792 86) 118),(R u118 (R u86 Z2792 86) 118)⟩,⟨Z3577,Z6767,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3823,(R Z6998 u70 70),(R u1 Z90 1)⟩,⟨(R u18 Z1296 18),Z4767,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2248,(R (R Z5616 u36 36) u100 100),Z2248,Z2248⟩,⟨Z3071,(R Z6158 u74 74),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z426 1),Z4136,(R Z7166 u74 74),(R u1 Z426 1)⟩,⟨Z1456,Z4902,Z1456,Z1456⟩,⟨Z2388,(R (R Z5758 u36 36) u100 100),Z2388,Z2388⟩,⟨Z3215,Z6470,Z3215,Z3215⟩⟩,⟨⟨Z696,Z4404,Z7592,Z696⟩,⟨(R Z1788 u36 36),(R Z5174 u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z5837,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3359,Z6612,Z3359,Z3359⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z4580 u36 36) u100 100),Z7742,(R Z964 u84 84)⟩,⟨(R u40 Z2039 40),(R Z5307 u84 84),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u127 Z2841 127),Z6016,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3632,Z6825,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3873,(R Z7063 u74 74),(R Z162 u12 12)⟩,⟨(R (R (R Z1340 u74 74) u82 82) u94 94),(R Z4819 u106 106),(R (R (R Z1340 u74 74) u82 82) u94 94),(R (R (R Z1340 u74 74) u82 82) u94 94)⟩,⟨Z2318,(R (R (R Z5665 u36 36) u100 100) u106 106),Z2318,Z2318⟩,⟨Z3101,Z6260,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z524 15),Z4174,Z7331,(R u15 Z524 15)⟩,⟨Z1512,Z5104,Z1512,Z1512⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5774 u36 36) u100 100),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3250 127),(R Z6511 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4454,(R Z7639 u94 94),(R u79 Z743 79)⟩,⟨Z1892,(R Z5223 u84 84),Z1892,Z1892⟩,⟨(R u113 Z2636 113),Z5856,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3458,Z6669,Z3458,Z3458⟩⟩,⟨⟨Z1038,Z4612,Z7783,Z1038⟩,⟨Z2121,(R (R Z5511 u36 36) u100 100),Z2121,Z2121⟩,⟨(R u49 Z2920 49),(R (R Z6058 u70 70) u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3668,Z6858,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3726,(R Z6920 u70 70),(R u65 Z21 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z4676,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2151,(R (R Z5548 u36 36) u100 100),Z2151,Z2151⟩,⟨Z2992,(R Z6091 u70 70),Z2992,Z2992⟩⟩,⟨⟨(R Z270 u22 22),Z3994,(R Z7114 u74 74),(R Z270 u22 22)⟩,⟨Z1388,(R (R Z4862 u36 36) u100 100),Z1388,Z1388⟩,⟨Z2350,(R (R Z5713 u36 36) u100 100),Z2350,Z2350⟩,⟨Z3124,(R Z6328 u85 85),Z3124,Z3124⟩⟩,⟨⟨(R u76 (R Z614 u74 74) 76),(R Z4236 u84 84),Z7373,(R u76 (R Z614 u74 74) 76)⟩,⟨Z1629,(R Z5141 u106 106),Z1629,Z1629⟩,⟨(R u49 (R Z2524 u17 17) 49),Z5795,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u63 Z3271 63),Z6554,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4504,Z7682,(R u79 (R u76 Z785 76) 79)⟩,⟨(R u40 Z1935 40),(R Z5259 u84 84),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u49 Z2718 49),Z5951,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3536,(R (R Z6720 u70 70) u94 94),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3760,(R Z6979 u70 70),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1274,Z4720,Z1274,Z1274⟩,⟨Z2224,Z5580,Z2224,Z2224⟩,⟨(R u63 Z3036 63),(R Z6134 u74 74),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4032,(R Z7134 u74 74),(R u79 Z346 79)⟩,⟨Z1421,Z4881,Z1421,Z1421⟩,⟨Z2366,(R Z5737 u106 106),Z2366,Z2366⟩,⟨Z3190,Z6432,Z3190,Z3190⟩⟩,⟨⟨(R u79 Z658 79),Z4366,(R Z7485 u85 85),(R u79 Z658 79)⟩,⟨Z1729,(R Z5158 u106 106),Z1729,Z1729⟩,⟨(R u113 Z2540 113),(R Z5819 u106 106),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3318,Z6587,Z3318,Z3318⟩⟩,⟨⟨(R (R u18 (R Z886 u17 17) 18) u22 22),Z4550,(R Z7720 u94 94),(R (R u18 (R Z886 u17 17) 18) u22 22)⟩,⟨Z2016,(R Z5282 u84 84),Z2016,Z2016⟩,⟨(R u118 (R u86 Z2797 86) 118),Z5992,(R u118 (R u86 Z2797 86) 118),(R u118 (R u86 Z2797 86) 118)⟩,⟨Z3589,Z6776,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3830,(R Z7012 u70 70),(R u1 Z104 1)⟩,⟨(R u18 Z1302 18),(R (R (R Z4774 u36 36) u84 84) u100 100),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z5634 u106 106),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨Z3085,(R Z6168 u74 74),Z3085,Z3085⟩⟩,⟨⟨(R u65 Z450 65),Z4146,(R Z7294 u85 85),(R u65 Z450 65)⟩,⟨Z1471,(R Z5062 u84 84),Z1471,Z1471⟩,⟨(R Z2395 u106 106),(R (R Z5762 u36 36) u100 100),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u63 Z3232 63),Z6482,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z4420,Z7604,(R (R Z721 u70 70) u94 94)⟩,⟨(R Z1812 u100 100),Z5178,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2597 49),(R Z5842 u106 106),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3376,Z6618,Z3376,Z3376⟩⟩,⟨⟨Z969,(R (R Z4588 u36 36) u100 100),Z7747,Z969⟩,⟨(R u40 Z2046 40),(R (R Z5454 u36 36) u100 100),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u127 Z2850 127),Z6028,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3639,(R Z6831 u94 94),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3878,(R (R Z7070 u74 74) u85 85),(R (R Z166 u12 12) u36 36)⟩,⟨Z1349,Z4827,Z1349,Z1349⟩,⟨Z2327,(R (R Z5671 u36 36) u100 100),Z2327,Z2327⟩,⟨Z3108,Z6274,Z3108,Z3108⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4186,Z7339,(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1521 u22 22),Z5111,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u40 Z2465 40),(R (R Z5778 u36 36) u100 100),(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨(R u127 Z3254 127),(R Z6520 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4462,Z7646,(R u79 Z747 79)⟩,⟨Z1897,(R (R Z5228 u84 84) u106 106),Z1897,Z1897⟩,⟨Z2656,Z5861,Z2656,Z2656⟩,⟨Z3467,Z6675,Z3467,Z3467⟩⟩,⟨⟨Z1129,Z4628,Z7807,Z1129⟩,⟨(R Z2134 u106 106),(R Z5525 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2940 113),(R Z6064 u70 70),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3691,Z6871,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3732,(R Z6927 u70 70),(R u65 Z25 65)⟩,⟨Z1235,Z4690,Z1235,Z1235⟩,⟨Z2155,Z5554,Z2155,Z2155⟩,⟨Z3004,(R Z6106 u74 74),Z3004,Z3004⟩⟩,⟨⟨(R u15 Z315 15),Z4002,(R (R Z7119 u74 74) u94 94),(R u15 Z315 15)⟩,⟨Z1394,(R (R Z4866 u36 36) u100 100),Z1394,Z1394⟩,⟨Z2354,(R Z5718 u106 106),Z2354,Z2354⟩,⟨(R u63 Z3136 63),(R Z6340 u85 85),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z618,(R Z4244 u84 84),Z7392,Z618⟩,⟨(R u88 Z1650 88),Z5145,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2528 113),(R Z5799 u106 106),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3291 127),Z6559,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z4514 u36 36) u100 100),(R Z7689 u94 94),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1955,(R (R (R Z5268 u36 36) u84 84) u100 100),Z1955,Z1955⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z5959 u74 74),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3543,(R Z6736 u74 74),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3765,(R (R Z6984 u70 70) u94 94),(R u1 Z42 1)⟩,⟨Z1285,Z4728,Z1285,Z1285⟩,⟨Z2236,(R (R Z5598 u36 36) u100 100),Z2236,Z2236⟩,⟨(R u127 Z3050 127),(R Z6140 u74 74),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u40 Z366 40),Z4040,(R Z7147 u74 74),(R u40 Z366 40)⟩,⟨(R u76 Z1430 76),(R Z4887 u106 106),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2370,Z5749,Z2370,Z2370⟩,⟨Z3200,Z6440,Z3200,Z3200⟩⟩,⟨⟨Z671,Z4378,Z7575,Z671⟩,⟨(R Z1736 u36 36),Z5163,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z5824,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3324,Z6597,Z3324,Z3324⟩⟩,⟨⟨Z917,(R (R Z4560 u36 36) u100 100),(R Z7726 u94 94),Z917⟩,⟨(R Z2025 u104 104),(R Z5291 u84 84),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2806,Z5999,Z2806,Z2806⟩,⟨Z3613,Z6813,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3849,(R Z7027 u70 70),(R u65 Z118 65)⟩,⟨Z1307,(R Z4782 u84 84),Z1307,Z1307⟩,⟨(R u76 Z2278 76),Z5655,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3091,Z6244,Z3091,Z3091⟩⟩,⟨⟨Z478,Z4156,(R Z7303 u85 85),Z478⟩,⟨(R Z1496 u94 94),(R Z5067 u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2399 u106 106),(R (R Z5766 u36 36) u100 100),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u63 Z3238 63),(R Z6494 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4432 u36 36) u100 100),Z7622,(R u15 Z727 15)⟩,⟨Z1817,Z5186,Z1817,Z1817⟩,⟨(R u113 Z2621 113),(R Z5847 u106 106),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3397,Z6628,Z3397,Z3397⟩⟩,⟨⟨Z979,(R Z4596 u106 106),Z7758,Z979⟩,⟨Z2083,(R (R Z5469 u36 36) u100 100),Z2083,Z2083⟩,⟨(R (R Z2881 u24 24) u54 54),(R Z6038 u70 70),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩,⟨Z3645,(R Z6838 u94 94),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3882,(R (R Z7096 u74 74) u94 94),(R (R Z190 u84 84) u100 100)⟩,⟨Z1362,Z4838,Z1362,Z1362⟩,⟨Z2331,(R Z5691 u106 106),Z2331,Z2331⟩,⟨Z3112,Z6282,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z555 79),(R Z4206 u84 84),(R Z7345 u94 94),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5117 u36 36) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2496,(R (R Z5782 u36 36) u100 100),Z2496,Z2496⟩,⟨(R u127 Z3258 127),Z6534,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4476 u36 36) u100 100),Z7651,(R u79 Z751 79)⟩,⟨Z1918,(R Z5235 u84 84),Z1918,Z1918⟩,⟨Z2669,Z5875,Z2669,Z2669⟩,⟨Z3493,Z6687,Z3493,Z3493⟩⟩,⟨⟨(R Z1153 u24 24),Z4638,Z7836,(R Z1153 u24 24)⟩,⟨Z2139,(R (R Z5532 u36 36) u100 100),Z2139,Z2139⟩,⟨(R u113 Z2952 113),(R Z6070 u70 70),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3699,Z6878,Z3699,Z3699⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3710,(R (R (R Z6890 u70 70) u74 74) u94 94),(R u1 Z5 1)⟩,⟨Z1174,(R Z4654 u106 106),Z7845,Z1174⟩,⟨Z2144,Z5541,Z2144,Z2144⟩,⟨Z2961,(R Z6080 u70 70),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z213 1),Z3927,(R Z7106 u74 74),(R u1 Z213 1)⟩,⟨Z1370,Z4851,Z1370,Z1370⟩,⟨Z2342,Z5706,Z2342,Z2342⟩,⟨Z3117,(R Z6300 u85 85),Z3117,Z3117⟩⟩,⟨⟨(R u76 Z601 76),(R (R (R Z4216 u36 36) u84 84) u100 100),(R Z7352 u94 94),(R u76 Z601 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5131 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2505 u104 104),(R (R Z5787 u36 36) u100 100),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3264,Z6540,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z757 79),(R Z4486 u106 106),Z7664,(R u79 Z757 79)⟩,⟨Z1924,(R Z5247 u84 84),Z1924,Z1924⟩,⟨(R Z2694 u100 100),Z5902,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3506,Z6700,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3739,(R Z6970 u70 70),(R u65 Z30 65)⟩,⟨(R Z1259 u17 17),Z4706,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2209,Z5562,Z2209,Z2209⟩,⟨(R Z3015 u106 106),(R Z6122 u74 74),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4012 u36 36) u100 100),(R (R Z7125 u74 74) u94 94),(R u79 Z331 79)⟩,⟨Z1401,Z4873,Z1401,Z1401⟩,⟨Z2359,Z5730,Z2359,Z2359⟩,⟨(R u127 Z3154 127),Z6411,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4336,(R (R Z7434 u85 85) u94 94),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5150 u36 36) u100 100) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2533 113),Z5805,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3296 127),Z6570,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z794 79),Z4524,(R Z7696 u94 94),(R u79 Z794 79)⟩,⟨Z1977,(R (R (R Z5273 u36 36) u84 84) u100 100),Z1977,Z1977⟩,⟨(R u118 (R u86 Z2788 86) 118),Z5978,(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩,⟨Z3561,(R Z6744 u74 74),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R (R (R Z87 u70 70) u74 74) u82 82),Z3794,(R Z6995 u70 70),(R (R (R Z87 u70 70) u74 74) u82 82)⟩,⟨Z1291,(R (R Z4758 u36 36) u100 100),Z1291,Z1291⟩,⟨Z2242,(R (R Z5613 u36 36) u100 100),Z2242,Z2242⟩,⟨(R u127 Z3062 127),(R Z6154 u74 74),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4124 u84 84),(R Z7162 u74 74),(R u1 Z414 1)⟩,⟨Z1447,Z4899,Z1447,Z1447⟩,⟨Z2382,(R (R Z5755 u36 36) u100 100),Z2382,Z2382⟩,⟨Z3209,Z6455,Z3209,Z3209⟩⟩,⟨⟨Z691,Z4398,(R Z7584 u94 94),Z691⟩,⟨(R Z1763 u106 106),Z5170,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2569 113),Z5834,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3352,Z6607,Z3352,Z3352⟩⟩,⟨⟨(R Z941 u17 17),(R (R Z4574 u36 36) u100 100),Z7736,(R Z941 u17 17)⟩,⟨(R u40 Z2033 40),(R (R Z5297 u84 84) u106 106),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u127 Z2834 127),Z6011,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3618,Z6821,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3864,(R (R Z7057 u74 74) u94 94),(R u65 Z130 65)⟩,⟨(R (R Z1337 u74 74) u94 94),(R (R Z4816 u36 36) u100 100),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2303,Z5662,Z2303,Z2303⟩,⟨Z3097,Z6254,Z3097,Z3097⟩⟩,⟨⟨Z484,Z4168,Z7324,Z484⟩,⟨Z1506,(R Z5095 u106 106),Z1506,Z1506⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z5771 u36 36) u100 100) u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3247 63),(R Z6500 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4448,Z7631,(R u15 Z735 15)⟩,⟨Z1885,(R (R (R Z5212 u36 36) u84 84) u100 100),Z1885,Z1885⟩,⟨(R u113 Z2633 113),(R Z5852 u106 106),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3452,Z6662,Z3452,Z3452⟩⟩,⟨⟨Z990,Z4606,Z7765,Z990⟩,⟨Z2107,(R Z5490 u106 106),Z2107,Z2107⟩,⟨(R u118 (R u88 Z2898 88) 118),(R Z6052 u70 70),(R u118 (R u88 Z2898 88) 118),(R u118 (R u88 Z2898 88) 118)⟩,⟨Z3663,Z6845,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3722,(R (R Z6900 u70 70) u74 74),(R (R u1 Z18 1) u17 17)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z4662 u106 106),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2148,(R (R Z5545 u36 36) u100 100),Z2148,Z2148⟩,⟨Z2981,(R Z6087 u70 70),Z2981,Z2981⟩⟩,⟨⟨Z262,Z3980,(R Z7110 u74 74),Z262⟩,⟨Z1377,(R (R Z4859 u36 36) u100 100),Z1377,Z1377⟩,⟨Z2347,(R (R (R Z5710 u36 36) u100 100) u106 106),Z2347,Z2347⟩,⟨Z3121,(R Z6314 u85 85),Z3121,Z3121⟩⟩,⟨⟨(R u76 Z611 76),(R (R Z4226 u84 84) u106 106),Z7358,(R u76 Z611 76)⟩,⟨Z1619,Z5137,Z1619,Z1619⟩,⟨(R u49 Z2514 49),Z5792,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3268 63),Z6550,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4498,Z7677,(R u15 Z766 15)⟩,⟨Z1929,(R Z5254 u84 84),Z1929,Z1929⟩,⟨(R (R Z2698 u84 84) u100 100),Z5918,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3521,(R (R Z6713 u70 70) u74 74),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z35,Z3756,(R Z6976 u70 70),Z35⟩,⟨Z1267,Z4714,Z1267,Z1267⟩,⟨Z2217,(R Z5569 u106 106),Z2217,Z2217⟩,⟨(R u63 Z3024 63),(R Z6130 u74 74),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4024 u106 106),(R Z7131 u74 74),(R u79 Z341 79)⟩,⟨Z1409,Z4878,Z1409,Z1409⟩,⟨Z2363,(R Z5734 u106 106),Z2363,Z2363⟩,⟨(R u127 Z3166 127),Z6420,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4352,(R Z7447 u85 85),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5154 u36 36) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2537 113),Z5811,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3300 127),Z6580,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u18 Z879 18),Z4542,(R Z7709 u94 94),(R u18 Z879 18)⟩,⟨Z1989,(R Z5277 u84 84),Z1989,Z1989⟩,⟨(R u118 Z2793 118),(R Z5988 u94 94),(R u118 Z2793 118),(R u118 Z2793 118)⟩,⟨Z3578,(R Z6768 u94 94),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3827,(R Z7000 u70 70),(R u1 Z91 1)⟩,⟨(R u18 Z1297 18),(R Z4770 u84 84),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2254,(R Z5618 u106 106),Z2254,Z2254⟩,⟨Z3073,(R Z6159 u74 74),Z3073,Z3073⟩⟩,⟨⟨(R u65 Z446 65),Z4138,(R Z7167 u74 74),(R u65 Z446 65)⟩,⟨Z1464,(R Z5059 u84 84),Z1464,Z1464⟩,⟨Z2389,(R (R Z5759 u36 36) u100 100),Z2389,Z2389⟩,⟨(R u118 Z3217 118),Z6472,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨Z697,Z4406,Z7594,Z697⟩,⟨(R Z1789 u36 36),(R Z5175 u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2575 113),(R Z5838 u106 106),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3372,Z6614,Z3372,Z3372⟩⟩,⟨⟨(R Z965 u84 84),(R (R Z4582 u36 36) u100 100),Z7743,(R Z965 u84 84)⟩,⟨(R u40 Z2040 40),(R Z5312 u84 84),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u127 Z2846 127),Z6018,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3633,Z6826,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3874,(R Z7064 u74 74),(R (R Z163 u12 12) u36 36)⟩,⟨Z1341,Z4822,Z1341,Z1341⟩,⟨Z2319,(R (R Z5668 u36 36) u100 100),Z2319,Z2319⟩,⟨Z3105,Z6264,Z3105,Z3105⟩⟩,⟨⟨(R u15 Z529 15),Z4176,(R Z7332 u94 94),(R u15 Z529 15)⟩,⟨Z1513,(R (R Z5105 u36 36) u100 100),Z1513,Z1513⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5775 u36 36) u100 100),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3251 127),(R Z6512 u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4456,(R Z7640 u94 94),(R u79 Z744 79)⟩,⟨Z1893,(R Z5224 u84 84),Z1893,Z1893⟩,⟨Z2645,Z5858,Z2645,Z2645⟩,⟨Z3460,Z6670,Z3460,Z3460⟩⟩,⟨⟨(R (R Z1044 u17 17) u22 22),Z4618,Z7786,(R (R Z1044 u17 17) u22 22)⟩,⟨(R Z2130 u106 106),(R Z5514 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u49 Z2921 49),(R (R Z6059 u70 70) u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3686,Z6862,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3727,(R (R Z6921 u70 70) u94 94),(R u65 Z22 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z4680,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2152,(R (R Z5549 u36 36) u100 100),Z2152,Z2152⟩,⟨Z2995,(R Z6092 u70 70),Z2995,Z2995⟩⟩,⟨⟨(R Z272 u22 22),Z3996,(R Z7115 u74 74),(R Z272 u22 22)⟩,⟨Z1390,(R (R Z4863 u36 36) u100 100),Z1390,Z1390⟩,⟨Z2351,(R (R Z5714 u36 36) u100 100),Z2351,Z2351⟩,⟨(R u63 Z3126 63),(R Z6332 u85 85),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u76 (R Z615 u74 74) 76),(R Z4238 u84 84),Z7387,(R u76 (R Z615 u74 74) 76)⟩,⟨(R Z1630 u24 24),Z5142,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2525 113),(R Z5796 u106 106),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3272 63),Z6555,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z786 79),Z4506,Z7684,(R u79 Z786 79)⟩,⟨(R u40 Z1937 40),(R (R Z5261 u84 84) u106 106),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u49 Z2719 49),(R Z5954 u70 70),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3539,(R Z6721 u70 70),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3762,(R Z6981 u70 70),(R u1 Z39 1)⟩,⟨Z1277,Z4722,Z1277,Z1277⟩,⟨Z2225,Z5581,Z2225,Z2225⟩,⟨(R u63 Z3037 63),(R Z6136 u74 74),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z349,Z4034,(R Z7136 u74 74),Z349⟩,⟨(R u76 Z1423 76),Z4882,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2367,Z5738,Z2367,Z2367⟩,⟨Z3196,Z6434,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z659 79),Z4370,(R Z7487 u85 85),(R u79 Z659 79)⟩,⟨(R Z1733 u36 36),Z5160,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2541,(R Z5820 u106 106),Z2541,Z2541⟩,⟨Z3319,Z6588,Z3319,Z3319⟩⟩,⟨⟨(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R Z4554 u36 36) u100 100),(R Z7722 u94 94),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨Z2019,(R Z5284 u84 84),Z2019,Z2019⟩,⟨(R u118 (R u86 Z2798 86) 118),Z5994,(R u118 (R u86 Z2798 86) 118),(R u118 (R u86 Z2798 86) 118)⟩,⟨Z3591,(R Z6781 u85 85),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3832,(R Z7015 u70 70),(R u65 Z115 65)⟩,⟨(R u18 Z1303 18),(R Z4775 u84 84),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R (R Z2267 u12 12) u36 36),(R Z5637 u106 106),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨Z3086,(R Z6234 u85 85),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4150 u36 36) u100 100),(R (R Z7296 u85 85) u94 94),(R u65 Z452 65)⟩,⟨Z1492,(R (R (R Z5063 u36 36) u84 84) u100 100),Z1492,Z1492⟩,⟨(R Z2396 u106 106),(R (R Z5763 u36 36) u100 100),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u63 Z3233 63),Z6484,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R (R Z722 u70 70) u74 74) u94 94),Z4422,Z7607,(R (R (R Z722 u70 70) u74 74) u94 94)⟩,⟨(R Z1813 u100 100),Z5179,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2598 49),(R Z5843 u106 106),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3378,Z6619,Z3378,Z3378⟩⟩,⟨⟨(R u18 Z972 18),Z4590,Z7754,(R u18 Z972 18)⟩,⟨(R u40 Z2050 40),(R (R Z5464 u36 36) u100 100),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u127 Z2852 127),(R (R Z6030 u70 70) u74 74),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3641,(R Z6834 u94 94),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3879,(R (R (R Z7071 u74 74) u85 85) u94 94),(R (R Z167 u12 12) u36 36)⟩,⟨Z1350,(R (R Z4828 u36 36) u100 100),Z1350,Z1350⟩,⟨Z2328,Z5677,Z2328,Z2328⟩,⟨Z3109,Z6276,Z3109,Z3109⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4188,Z7340,(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1522 u22 22),Z5112,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2477,(R (R Z5779 u36 36) u100 100),Z2477,Z2477⟩,⟨(R u127 Z3255 127),(R Z6522 u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4466,Z7647,(R u79 Z748 79)⟩,⟨Z1899,(R Z5229 u84 84),Z1899,Z1899⟩,⟨Z2660,Z5865,Z2660,Z2660⟩,⟨Z3488,Z6676,Z3488,Z3488⟩⟩,⟨⟨Z1141,Z4632,Z7814,Z1141⟩,⟨Z2135,Z5528,Z2135,Z2135⟩,⟨(R u113 Z2943 113),(R Z6066 u70 70),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3692,Z6873,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3733,(R Z6928 u70 70),(R u65 Z26 65)⟩,⟨Z1236,Z4692,Z1236,Z1236⟩,⟨Z2156,Z5555,Z2156,Z2156⟩,⟨Z3006,(R Z6108 u74 74),Z3006,Z3006⟩⟩,⟨⟨(R u15 Z317 15),Z4004,(R (R Z7120 u74 74) u94 94),(R u15 Z317 15)⟩,⟨Z1395,(R (R Z4867 u36 36) u100 100),Z1395,Z1395⟩,⟨Z2355,Z5722,Z2355,Z2355⟩,⟨(R u63 Z3140 63),Z6402,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4246 u84 84),Z7394,(R u15 Z619 15)⟩,⟨(R Z1655 u94 94),Z5146,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2529 113),(R Z5800 u106 106),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3292 127),Z6560,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z4516 u36 36) u100 100),(R Z7691 u94 94),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u118 Z1956 118),(R (R (R Z5269 u36 36) u84 84) u100 100),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u113 Z2738 113),(R Z5960 u74 74),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3553,(R (R Z6737 u74 74) u94 94),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3771,(R (R Z6988 u70 70) u94 94),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1286,Z4730,Z1286,Z1286⟩,⟨Z2237,Z5606,Z2237,Z2237⟩,⟨(R u127 Z3051 127),(R Z6147 u74 74),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z374 u24 24),Z4042,(R Z7151 u74 74),(R Z374 u24 24)⟩,⟨(R u76 Z1432 76),(R Z4888 u106 106),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2374,Z5751,Z2374,Z2374⟩,⟨(R Z3201 u54 54),Z6446,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z685,(R (R Z4382 u36 36) u100 100),Z7577,Z685⟩,⟨Z1737,Z5164,Z1737,Z1737⟩,⟨(R u49 Z2549 49),Z5826,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3325,Z6598,Z3325,Z3325⟩⟩,⟨⟨Z922,(R (R (R Z4562 u36 36) u100 100) u106 106),(R Z7727 u94 94),Z922⟩,⟨(R Z2027 u104 104),(R (R Z5292 u84 84) u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z2814 63),Z6000,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3614,Z6817,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3854,(R Z7033 u70 70),(R u65 Z126 65)⟩,⟨(R u18 Z1308 18),(R Z4806 u106 106),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R u76 Z2287 76),(R Z5656 u106 106),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3093,Z6246,Z3093,Z3093⟩⟩,⟨⟨(R Z480 u12 12),Z4160,(R Z7304 u85 85),(R Z480 u12 12)⟩,⟨(R (R Z1497 u85 85) u94 94),(R Z5068 u84 84),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R Z2400 u106 106),(R (R Z5767 u36 36) u100 100),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u63 Z3239 63),(R Z6495 u94 94),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4434,Z7623,(R u15 Z730 15)⟩,⟨Z1871,Z5187,Z1871,Z1871⟩,⟨(R u113 Z2622 113),(R Z5848 u106 106),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3412,Z6655,Z3412,Z3412⟩⟩,⟨⟨Z980,Z4598,Z7759,Z980⟩,⟨Z2084,(R (R Z5471 u36 36) u100 100),Z2084,Z2084⟩,⟨(R u118 Z2886 118),(R Z6040 u70 70),(R u118 Z2886 118),(R u118 Z2886 118)⟩,⟨Z3647,Z6840,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z194,Z3884,(R Z7097 u74 74),Z194⟩,⟨Z1363,(R (R Z4839 u36 36) u100 100),Z1363,Z1363⟩,⟨Z2338,(R Z5692 u106 106),Z2338,Z2338⟩,⟨Z3113,Z6290,Z3113,Z3113⟩⟩,⟨⟨(R u79 Z556 79),(R Z4208 u84 84),(R Z7347 u94 94),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5120 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2501 u104 104),(R (R Z5783 u36 36) u100 100),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3259 127),Z6535,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4478,Z7655,(R u79 Z752 79)⟩,⟨Z1919,(R Z5236 u84 84),Z1919,Z1919⟩,⟨(R Z2670 u36 36),(R Z5879 u70 70),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3495,Z6690,Z3495,Z3495⟩⟩,⟨⟨(R Z1154 u24 24),Z4640,Z7837,(R Z1154 u24 24)⟩,⟨Z2140,Z5533,Z2140,Z2140⟩,⟨(R u113 Z2953 113),(R Z6071 u70 70),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3701,Z6880,Z3701,Z3701⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3716,(R (R Z6891 u70 70) u74 74),(R u1 Z8 1)⟩,⟨(R Z1181 u85 85),(R Z4656 u106 106),Z7847,(R Z1181 u85 85)⟩,⟨Z2145,(R (R Z5542 u36 36) u100 100),Z2145,Z2145⟩,⟨Z2965,(R Z6083 u70 70),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z233 65),Z3931,(R (R Z7107 u74 74) u94 94),(R u65 Z233 65)⟩,⟨Z1371,(R Z4852 u106 106),Z1371,Z1371⟩,⟨Z2343,Z5707,Z2343,Z2343⟩,⟨Z3118,(R (R Z6307 u85 85) u94 94),Z3118,Z3118⟩⟩,⟨⟨(R u76 Z608 76),(R Z4218 u84 84),Z7354,(R u76 Z608 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5134,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2509 49),(R (R Z5788 u36 36) u100 100),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3265 63),Z6546,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4492,Z7673,(R u15 Z760 15)⟩,⟨(R u40 Z1925 40),(R (R (R Z5248 u36 36) u84 84) u100 100),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R Z2695 u84 84),Z5903,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3510,Z6706,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3741,(R (R Z6971 u70 70) u94 94),(R u65 Z31 65)⟩,⟨(R Z1260 u17 17),Z4708,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2210,Z5563,Z2210,Z2210⟩,⟨(R Z3016 u106 106),(R Z6124 u74 74),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u79 Z334 79),Z4014,(R (R Z7127 u74 74) u94 94),(R u79 Z334 79)⟩,⟨Z1403,Z4875,Z1403,Z1403⟩,⟨Z2360,Z5731,Z2360,Z2360⟩,⟨(R u127 Z3162 127),Z6412,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4340,(R (R Z7435 u85 85) u94 94),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5151 u36 36) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2534 113),Z5806,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3297 127),Z6571,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4526 u106 106),(R Z7704 u94 94),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u40 Z1978 40),(R (R (R Z5274 u36 36) u84 84) u100 100),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u118 (R u86 Z2789 86) 118),Z5982,(R u118 (R u86 Z2789 86) 118),(R u118 (R u86 Z2789 86) 118)⟩,⟨Z3572,(R Z6745 u74 74),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z88,Z3799,(R Z6996 u70 70),Z88⟩,⟨(R u18 Z1293 18),(R Z4761 u106 106),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2243,(R (R Z5614 u36 36) u100 100),Z2243,Z2243⟩,⟨(R u127 Z3063 127),(R Z6155 u74 74),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4132,(R Z7163 u74 74),(R u1 Z415 1)⟩,⟨Z1452,Z4900,Z1452,Z1452⟩,⟨Z2383,(R (R Z5756 u36 36) u100 100),Z2383,Z2383⟩,⟨(R u118 Z3211 118),Z6456,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨Z694,Z4400,(R Z7585 u94 94),Z694⟩,⟨Z1765,(R Z5172 u106 106),Z1765,Z1765⟩,⟨(R u113 Z2570 113),Z5835,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3353,Z6608,Z3353,Z3353⟩⟩,⟨⟨Z960,(R (R Z4576 u36 36) u100 100),Z7737,Z960⟩,⟨(R u40 Z2034 40),(R Z5299 u84 84),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u127 Z2837 127),Z6014,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3619,Z6823,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z139,Z3866,(R Z7058 u74 74),Z139⟩,⟨(R (R Z1338 u74 74) u82 82),Z4817,(R (R Z1338 u74 74) u82 82),(R (R Z1338 u74 74) u82 82)⟩,⟨Z2312,(R (R Z5663 u36 36) u100 100),Z2312,Z2312⟩,⟨Z3099,Z6255,Z3099,Z3099⟩⟩,⟨⟨(R Z485 u12 12),Z4170,Z7327,(R Z485 u12 12)⟩,⟨Z1507,Z5102,Z1507,Z1507⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z5772 u36 36) u100 100) u106 106),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3248 127),(R Z6503 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4450,(R Z7633 u94 94),(R u15 Z741 15)⟩,⟨Z1886,(R (R Z5215 u84 84) u106 106),Z1886,Z1886⟩,⟨(R u113 Z2634 113),Z5853,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3455,Z6663,Z3455,Z3455⟩⟩,⟨⟨(R Z995 u24 24),Z4608,Z7767,(R Z995 u24 24)⟩,⟨Z2108,Z5509,Z2108,Z2108⟩,⟨(R u118 (R u88 Z2900 88) 118),(R Z6054 u70 70),(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩,⟨Z3665,Z6847,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3724,(R (R Z6917 u70 70) u85 85),(R u65 Z19 65)⟩,⟨(R u88 Z1218 88),(R Z4664 u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2149,(R (R Z5546 u36 36) u100 100),Z2149,Z2149⟩,⟨Z2984,(R Z6088 u70 70),Z2984,Z2984⟩⟩,⟨⟨(R Z268 u22 22),(R Z3982 u84 84),(R Z7112 u74 74),(R Z268 u22 22)⟩,⟨Z1381,(R (R Z4860 u36 36) u100 100),Z1381,Z1381⟩,⟨Z2348,(R (R Z5711 u36 36) u100 100),Z2348,Z2348⟩,⟨Z3122,(R Z6316 u85 85),Z3122,Z3122⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),(R Z4230 u84 84),Z7359,(R u76 (R Z612 u74 74) 76)⟩,⟨(R Z1627 u24 24),(R (R Z5138 u36 36) u100 100),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2515 49),Z5793,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3269 63),Z6551,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4500,Z7679,(R u15 Z767 15)⟩,⟨Z1931,(R Z5257 u84 84),Z1931,Z1931⟩,⟨(R (R Z2699 u84 84) u100 100),Z5931,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3522,(R Z6715 u70 70),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3758,(R Z6977 u70 70),(R u1 Z36 1)⟩,⟨Z1268,Z4716,Z1268,Z1268⟩,⟨Z2218,(R Z5571 u106 106),Z2218,Z2218⟩,⟨(R u63 Z3025 63),(R Z6131 u74 74),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4028,(R Z7132 u74 74),(R u79 Z343 79)⟩,⟨Z1412,Z4879,Z1412,Z1412⟩,⟨Z2364,(R Z5735 u106 106),Z2364,Z2364⟩,⟨Z3175,Z6426,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z656 79),Z4356,(R Z7448 u85 85),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5155 u36 36) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2538 113),Z5813,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3316,Z6584,Z3316,Z3316⟩⟩,⟨⟨(R u18 Z880 18),Z4544,(R Z7711 u94 94),(R u18 Z880 18)⟩,⟨Z2003,(R (R Z5278 u84 84) u106 106),Z2003,Z2003⟩,⟨(R u118 (R u86 Z2794 86) 118),Z5990,(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩,⟨Z3579,Z6774,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3828,(R Z7010 u70 70),(R u1 Z92 1)⟩,⟨Z1298,(R Z4771 u84 84),Z1298,Z1298⟩,⟨(R Z2263 u36 36),Z5626,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3079,(R Z6160 u74 74),Z3079,Z3079⟩⟩,⟨⟨(R u65 Z447 65),Z4140,(R Z7169 u74 74),(R u65 Z447 65)⟩,⟨Z1465,(R Z5060 u84 84),Z1465,Z1465⟩,⟨Z2390,(R (R Z5760 u36 36) u100 100),Z2390,Z2390⟩,⟨(R u118 Z3220 118),Z6479,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R (R (R Z718 u70 70) u74 74) u94 94),Z4410,Z7596,(R (R (R Z718 u70 70) u74 74) u94 94)⟩,⟨Z1808,(R Z5176 u106 106),Z1808,Z1808⟩,⟨Z2594,(R Z5839 u106 106),Z2594,Z2594⟩,⟨Z3373,Z6615,Z3373,Z3373⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z4584 u36 36) u100 100),Z7744,(R Z966 u84 84)⟩,⟨(R u40 Z2044 40),Z5419,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u127 Z2847 127),Z6026,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3635,Z6828,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3875,(R Z7065 u74 74),(R Z164 u36 36)⟩,⟨Z1343,Z4823,Z1343,Z1343⟩,⟨Z2321,(R (R Z5669 u36 36) u100 100),Z2321,Z2321⟩,⟨Z3106,Z6270,Z3106,Z3106⟩⟩,⟨⟨(R u15 Z531 15),Z4178,Z7333,(R u15 Z531 15)⟩,⟨Z1516,Z5106,Z1516,Z1516⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5776 u36 36) u100 100),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3252 127),(R Z6515 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4458,(R Z7642 u94 94),(R u79 Z745 79)⟩,⟨Z1894,(R (R (R Z5225 u36 36) u84 84) u100 100),Z1894,Z1894⟩,⟨Z2647,Z5859,Z2647,Z2647⟩,⟨Z3463,Z6671,Z3463,Z3463⟩⟩,⟨⟨(R (R Z1046 u17 17) u22 22),Z4620,Z7793,(R (R Z1046 u17 17) u22 22)⟩,⟨(R Z2131 u106 106),Z5521,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u49 Z2927 49),(R Z6062 u70 70),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3689,Z6869,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3729,(R Z6922 u70 70),(R u65 Z23 65)⟩,⟨(R u88 Z1228 88),Z4682,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2153,(R (R Z5550 u36 36) u100 100),Z2153,Z2153⟩,⟨Z2998,(R Z6098 u70 70),Z2998,Z2998⟩⟩,⟨⟨Z300,Z3998,(R Z7117 u74 74),Z300⟩,⟨Z1392,(R (R Z4864 u36 36) u100 100),Z1392,Z1392⟩,⟨Z2352,(R (R Z5715 u36 36) u100 100),Z2352,Z2352⟩,⟨(R u63 Z3127 63),(R Z6336 u85 85),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u76 Z616 76),(R Z4240 u84 84),Z7388,(R u76 Z616 76)⟩,⟨(R Z1631 u24 24),Z5143,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2526 113),(R Z5797 u106 106),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3273 63),Z6556,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z787 79),Z4510,Z7686,(R u79 Z787 79)⟩,⟨(R u40 Z1939 40),(R Z5266 u84 84),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z5956 u70 70),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3540,(R Z6727 u70 70),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3763,(R (R Z6982 u70 70) u94 94),(R u1 Z40 1)⟩,⟨Z1282,Z4724,Z1282,Z1282⟩,⟨Z2229,Z5583,Z2229,Z2229⟩,⟨(R u127 Z3045 127),(R Z6138 u74 74),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z353,Z4036,(R Z7144 u74 74),Z353⟩,⟨(R u76 Z1426 76),(R Z4883 u106 106),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2368,Z5739,Z2368,Z2368⟩,⟨(R Z3198 u54 54),Z6436,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u79 Z660 79),Z4374,(R Z7567 u94 94),(R u79 Z660 79)⟩,⟨(R Z1734 u36 36),Z5161,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2543 49),(R Z5821 u106 106),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3320,Z6590,Z3320,Z3320⟩⟩,⟨⟨(R u18 (R Z888 u17 17) 18),(R (R Z4556 u36 36) u100 100),(R Z7723 u94 94),(R u18 (R Z888 u17 17) 18)⟩,⟨Z2022,(R Z5288 u84 84),Z2022,Z2022⟩,⟨(R u118 (R u86 Z2799 86) 118),Z5996,(R u118 (R u86 Z2799 86) 118),(R u118 (R u86 Z2799 86) 118)⟩,⟨Z3593,(R Z6783 u85 85),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3843,(R Z7023 u70 70),(R u65 Z116 65)⟩,⟨(R u18 Z1305 18),(R (R Z4777 u84 84) u106 106),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2274,Z5638,Z2274,Z2274⟩,⟨Z3087,Z6242,Z3087,Z3087⟩⟩,⟨⟨(R Z455 u74 74),(R (R Z4152 u36 36) u100 100),(R Z7297 u85 85),(R Z455 u74 74)⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z5064 u84 84),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R Z2397 u106 106),(R (R Z5764 u36 36) u100 100),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3235 63),Z6490,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R (R (R Z723 u70 70) u74 74) u94 94),Z4426,Z7608,(R (R (R Z723 u70 70) u74 74) u94 94)⟩,⟨(R Z1814 u100 100),Z5183,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2609 49),(R Z5845 u106 106),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3380,Z6620,Z3380,Z3380⟩⟩,⟨⟨(R u18 Z973 18),Z4592,Z7755,(R u18 Z973 18)⟩,⟨(R u40 (R Z2051 u36 36) 40),(R (R Z5465 u36 36) u100 100),(R u40 (R Z2051 u36 36) 40),(R u40 (R Z2051 u36 36) 40)⟩,⟨Z2855,(R (R Z6031 u70 70) u74 74),Z2855,Z2855⟩,⟨Z3642,(R Z6835 u94 94),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3880,(R (R Z7072 u74 74) u85 85),(R u76 Z172 76)⟩,⟨Z1356,(R Z4831 u106 106),Z1356,Z1356⟩,⟨Z2329,Z5678,Z2329,Z2329⟩,⟨Z3110,Z6278,Z3110,Z3110⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4198 u84 84),(R Z7343 u94 94),(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1525 u22 22),Z5114,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2492,(R (R Z5780 u36 36) u100 100),Z2492,Z2492⟩,⟨(R u127 Z3256 127),(R Z6524 u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4470,Z7648,(R u79 Z749 79)⟩,⟨Z1906,(R Z5231 u84 84),Z1906,Z1906⟩,⟨Z2665,Z5869,Z2665,Z2665⟩,⟨Z3489,Z6679,Z3489,Z3489⟩⟩,⟨⟨Z1142,Z4634,Z7833,Z1142⟩,⟨Z2137,Z5529,Z2137,Z2137⟩,⟨(R u113 Z2946 113),(R Z6067 u70 70),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3696,Z6874,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3735,(R Z6929 u70 70),(R u65 Z27 65)⟩,⟨Z1247,Z4696,Z1247,Z1247⟩,⟨Z2159,Z5556,Z2159,Z2159⟩,⟨(R Z3012 u106 106),(R (R Z6112 u74 74) u85 85),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z318 15),Z4006,(R (R Z7122 u74 74) u94 94),(R u15 Z318 15)⟩,⟨Z1396,Z4868,Z1396,Z1396⟩,⟨Z2356,Z5723,Z2356,Z2356⟩,⟨(R u127 Z3151 127),(R Z6406 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4250 u84 84),Z7396,(R u15 Z620 15)⟩,⟨Z1659,Z5147,Z1659,Z1659⟩,⟨(R u113 Z2530 113),(R Z5801 u106 106),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3293 127),Z6566,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4518,(R Z7692 u94 94),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u118 Z1958 118),(R (R (R (R Z5270 u36 36) u84 84) u100 100) u106 106),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u113 Z2743 113),Z5966,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3557,(R Z6738 u74 74),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3773,(R (R Z6989 u70 70) u94 94),(R u1 Z44 1)⟩,⟨Z1287,Z4754,Z1287,Z1287⟩,⟨Z2238,Z5607,Z2238,Z2238⟩,⟨(R u127 Z3056 127),(R Z6148 u74 74),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u88 Z385 88),Z4046,(R Z7158 u74 74),(R u88 Z385 88)⟩,⟨(R u76 Z1436 76),Z4892,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2376,Z5752,Z2376,Z2376⟩,⟨(R Z3202 u54 54),Z6448,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨Z688,(R (R Z4384 u36 36) u100 100),(R Z7578 u94 94),Z688⟩,⟨(R (R Z1759 u100 100) u106 106),(R Z5165 u106 106),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z5827,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3326,Z6599,Z3326,Z3326⟩⟩,⟨⟨Z923,(R (R (R Z4564 u36 36) u100 100) u106 106),(R Z7729 u94 94),Z923⟩,⟨(R Z2028 u104 104),(R (R Z5294 u84 84) u106 106),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z2815 63),Z6006,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3615,(R Z6818 u94 94),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3858,(R Z7035 u70 70),(R u65 Z127 65)⟩,⟨Z1318,Z4813,Z1318,Z1318⟩,⟨(R (R Z2289 u100 100) u106 106),Z5659,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z3094,Z6248,Z3094,Z3094⟩⟩,⟨⟨(R Z481 u12 12),(R Z4162 u106 106),(R Z7306 u85 85),(R Z481 u12 12)⟩,⟨Z1501,(R Z5069 u84 84),Z1501,Z1501⟩,⟨Z2401,(R (R (R Z5768 u36 36) u100 100) u106 106),Z2401,Z2401⟩,⟨(R u63 Z3241 63),(R Z6496 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4436,Z7624,(R u15 Z731 15)⟩,⟨Z1873,Z5189,Z1873,Z1873⟩,⟨(R u113 Z2623 113),(R Z5849 u106 106),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3417,Z6656,Z3417,Z3417⟩⟩,⟨⟨(R u18 Z984 18),Z4600,Z7760,(R u18 Z984 18)⟩,⟨Z2096,(R (R Z5472 u36 36) u100 100),Z2096,Z2096⟩,⟨(R u118 (R u88 Z2889 88) 118),(R (R Z6042 u70 70) u85 85),(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩,⟨Z3649,Z6842,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3885,(R Z7101 u74 74),(R u1 Z199 1)⟩,⟨Z1364,(R Z4842 u106 106),Z1364,Z1364⟩,⟨Z2339,Z5693,Z2339,Z2339⟩,⟨Z3114,Z6291,Z3114,Z3114⟩⟩,⟨⟨(R u79 Z557 79),(R Z4210 u84 84),(R Z7348 u94 94),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5122,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2502 u104 104),(R (R Z5784 u36 36) u100 100),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3260 127),Z6536,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4480,Z7657,(R u79 Z753 79)⟩,⟨Z1920,(R (R (R Z5237 u36 36) u84 84) u100 100),Z1920,Z1920⟩,⟨(R Z2671 u36 36),(R Z5882 u74 74),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3496,Z6691,Z3496,Z3496⟩⟩,⟨⟨(R u88 Z1161 88),Z4644,Z7839,(R u88 Z1161 88)⟩,⟨Z2141,(R Z5535 u106 106),Z2141,Z2141⟩,⟨(R u113 Z2955 113),(R Z6072 u70 70),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3703,Z6882,Z3703,Z3703⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31150 ok31150)
