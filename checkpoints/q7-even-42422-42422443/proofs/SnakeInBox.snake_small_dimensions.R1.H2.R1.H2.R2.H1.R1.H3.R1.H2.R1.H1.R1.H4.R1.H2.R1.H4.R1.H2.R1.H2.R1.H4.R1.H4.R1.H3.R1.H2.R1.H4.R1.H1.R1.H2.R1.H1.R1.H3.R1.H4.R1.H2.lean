import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s40282 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326217) (lf 9002812842170206535722) (lf 57349)) (node (lf 8043618171440365453450) (lf 1080971125167358006) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 33539064504349) (lf 918844280247222316) (lf 33539064504349) (lf 33539064504349)) (node (lf 8389369947) (lf 1099000917913403462) (lf 8389369947) (lf 8389369947))) (node (node (lf 4899151881) (lf 3440955) (lf 9002956961756329164850) (lf 4899151881)) (node (lf 1319057) (lf 1116971880478507024) (lf 1319057) (lf 1319057)) (node (lf 8486466154191170060422) (lf 963869284625989684) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911015) (lf 7231970428395444469768) (lf 16040911015) (lf 16040911015))) (node (node (lf 5301723147) (lf 3506545) (lf 1098981670956761148) (lf 5301723147)) (node (lf 11745419407) (lf 7379481339386699038744) (lf 11745419407) (lf 11745419407)) (node (lf 12249052440094493458444) (lf 1117005965608026190) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 7718199347) (lf 9002839847275296391180) (lf 7718199347) (lf 7718199347))) (node (node (lf 99516071190661) (lf 89620399226904) (lf 99516071190661) (lf 99516071190661)) (node (lf 1098981675319574676) (lf 85770228826140) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 16443482309) (lf 1004406082137194534) (lf 16443482309) (lf 16443482309)) (node (lf 1153058410315284664) (lf 846758100785922068) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 1204363) (lf 3326229) (lf 846770195413827626) (lf 1204363)) (node (lf 103914386186381) (lf 1080973874818842696) (lf 103914386186381) (lf 103914386186381)) (node (lf 516143) (lf 1080981565829988396) (lf 516143) (lf 516143)) (node (lf 6241853521) (lf 122610311200856) (lf 6241853521) (lf 6241853521))) (node (node (lf 1006739467) (lf 3457353) (lf 8117450199120411656248) (lf 1006739467)) (node (lf 100617059360903) (lf 8043681215233716191248) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933166948361) (lf 1116992771468492854) (lf 48933166948361) (lf 48933166948361)) (node (lf 1958123) (lf 74773770665992) (lf 1958123) (lf 1958123))) (node (node (lf 82209907356971112272592904) (lf 3219847) (lf 9002956971651933814852) (lf 82209907356971112272592904)) (node (lf 63225878470707) (lf 7600878297068635340824) (lf 63225878470707) (lf 63225878470707)) (node (lf 43435743043599) (lf 134155384815679) (lf 43435743043599) (lf 43435743043599)) (node (lf 66528306044981) (lf 76971720179724) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 14429659287) (lf 89620667662364) (lf 14429659287) (lf 14429659287)) (node (lf 1107986675685277862) (lf 7527172387765978988572) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 47834326425623) (lf 122606955724842) (lf 47834326425623) (lf 47834326425623)) (node (lf 1130536563082215610) (lf 81370840498196) (lf 1130536563082215610) (lf 1130536563082215610)))) (node (node (node (lf 565253) (lf 3473695) (lf 93465468403754) (lf 565253)) (node (lf 8117414157133615890572) (lf 1080983770423492698) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1613893) (lf 7896125293534955274286) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 630578721601978376) (lf 1892581) (lf 1892581))) (node (node (lf 1155085) (lf 3342675) (lf 101162049732664) (lf 1155085)) (node (lf 7046897673) (lf 8855401004873196158992) (lf 7046897673) (lf 7046897673)) (node (lf 58829979623499) (lf 8855365006862502707272) (lf 58829979623499) (lf 58829979623499)) (node (lf 1957999) (lf 6272640659568023879692) (lf 1957999) (lf 1957999))) (node (node (lf 5570224147) (lf 878287698908119056) (lf 115455700910160) (lf 5570224147)) (node (lf 1482805) (lf 9150485864056349065240) (lf 1482805) (lf 1482805)) (node (lf 7583965263) (lf 1004384090159480844) (lf 7583965263) (lf 7583965263)) (node (lf 113038991888536552793096246) (lf 6567806583544469602324) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 84628054144109948558278664) (lf 136352529055788) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 101717107974297) (lf 9150512887853136592924) (lf 101717107974297) (lf 101717107974297)) (node (lf 66526426882121) (lf 1004411580903374904) (lf 66526426882121) (lf 66526426882121)) (node (lf 2105595) (lf 6936804525309719674918) (lf 2105595) (lf 2105595)))) (node (node (node (lf 10134560903) (lf 3457325) (lf 846774593460338738) (lf 10134560903)) (node (lf 1826971) (lf 7379400270195359711248) (lf 1826971) (lf 1826971)) (node (lf 47833655336967) (lf 8043681235024925491252) (lf 47833655336967) (lf 47833655336967)) (node (lf 1876069) (lf 8117315064743311228936) (lf 1876069) (lf 1876069))) (node (node (lf 86321394720907) (lf 3514795) (lf 9002893916859104002108) (lf 86321394720907)) (node (lf 1053937981793255562) (lf 9150287705672744402968) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8043708269824413548682) (lf 9150512914241415659596) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1974385) (lf 8117333081340843999244) (lf 1974385) (lf 1974385))) (node (node (lf 15944596496389) (lf 89620398571544) (lf 15944596496389) (lf 15944596496389)) (node (lf 7852171285) (lf 9150566928849641881624) (lf 7852171285) (lf 7852171285)) (node (lf 12470512453668972421186) (lf 1004396185324437524) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 70926621122665) (lf 7231952420594004721684) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 828750302635278472) (lf 95668451377198) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 103916399648923) (lf 837768490630152236) (lf 103916399648923) (lf 103916399648923)) (node (lf 12765696388745191374874) (lf 1099000917242314812) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1056889) (lf 7453367402570055188518) (lf 1056889) (lf 1056889))))) (node (node (node (node (lf 155655) (lf 3326221) (lf 7453313361573549899818) (lf 155655)) (node (lf 51129505521677) (lf 918841538850160698) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723570860061) (lf 1117002666804314156) (lf 68723570860061) (lf 68723570860061)) (node (lf 8389369933) (lf 122609103339594) (lf 8389369933) (lf 8389369933))) (node (node (lf 110511187370119) (lf 3350935) (lf 990889781536456754) (lf 110511187370119)) (node (lf 434221) (lf 7527082309176361648144) (lf 434221) (lf 434221)) (node (lf 48933166964805) (lf 1116991671956865076) (lf 48933166964805) (lf 48933166964805)) (node (lf 1108016365720617126) (lf 846751503716155400) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 9731956871) (lf 3277173) (lf 7453376426261984362564) (lf 9731956871)) (node (lf 1071952929991475342) (lf 783709906368053272) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14832738507) (lf 1117010363654537302) (lf 14832738507) (lf 14832738507)) (node (lf 16443662515) (lf 7748479264659274694668) (lf 16443662515) (lf 16443662515))) (node (node (lf 10537312389) (lf 878297595318222876) (lf 10537312389) (lf 10537312389)) (node (lf 93696104730989123407855654) (lf 7379508363183486566428) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134155184259268) (lf 122606687223846) (lf 134155184259268) (lf 134155184259268)) (node (lf 140754200461496) (lf 882786897804951572) (lf 140754200461496) (lf 140754200461496)))) (node (node (node (lf 1597587) (lf 3473689) (lf 882798991359115306) (lf 1597587)) (node (lf 121506840682645) (lf 963882483530252364) (lf 121506840682645) (lf 121506840682645)) (node (lf 1515681) (lf 1117024657037197356) (lf 1515681) (lf 1515681)) (node (lf 1585337443753328720) (lf 1099000919389798492) (lf 1585337443753328720) (lf 1585337443753328720))) (node (node (lf 5033287691) (lf 3293515) (lf 891813887195267128) (lf 5033287691)) (node (lf 1035923583015338118) (lf 7600977371862391160848) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729796874249) (lf 9150503897146556252218) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943819) (lf 1098953083654569992) (lf 16040943819) (lf 16040943819))) (node (node (lf 79724190736521) (lf 3416479) (lf 108857557385286) (lf 79724190736521)) (node (lf 11289920815357227327506) (lf 819738703387082776) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 131405532717255) (lf 1004400582565707784) (lf 131405532717255) (lf 131405532717255)) (node (lf 13724936103172250566708) (lf 9002956940865608237068) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 14429642887) (lf 100066497314860) (lf 14429642887) (lf 14429642887)) (node (lf 1515577) (lf 8855337961075482624028) (lf 1515577) (lf 1515577)) (node (lf 12618104419557713690646) (lf 1004406082942500914) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 14020102025499227619388) (lf 1098959680724336660) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 10000375941) (lf 3195173) (lf 7305739413381651562546) (lf 10000375941)) (node (lf 221207) (lf 131954482577520) (lf 221207) (lf 221207)) (node (lf 11953940559313576148996) (lf 9150666020136072118318) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1876131) (lf 6936642379230459625480) (lf 1876131) (lf 1876131))) (node (node (lf 24740957888523) (lf 3277145) (lf 945857083797553208) (lf 24740957888523)) (node (lf 58827026571307) (lf 9150666003643397701648) (lf 58827026571307) (lf 58827026571307)) (node (lf 99739700883462732043010058) (lf 8855401035659521736776) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449960495) (lf 7231871351402665394188) (lf 7449960495) (lf 7449960495))) (node (node (lf 10134659219) (lf 878301992559493136) (lf 120953259130960) (lf 10134659219)) (node (lf 4094074931) (lf 8043699234030272217112) (lf 4094074931) (lf 4094074931)) (node (lf 62127843418185) (lf 1004403881369075724) (lf 62127843418185) (lf 62127843418185)) (node (lf 16712130743) (lf 765693307493105684) (lf 16712130743) (lf 16712130743))) (node (node (lf 84628054252200188107194376) (lf 819750800632234030) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 136901614297241) (lf 8855419025868775440412) (lf 136901614297241) (lf 136901614297241)) (node (lf 5973286937) (lf 122607895248952) (lf 5973286937) (lf 5973286937)) (node (lf 2056439) (lf 828753596270444582) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13355835527) (lf 3506479) (lf 7748515314347014651954) (lf 13355835527)) (node (lf 999887088542466190) (lf 8043483056850111528976) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 98531217821732469624815622) (lf 7600977391653600460852) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564549) (lf 7231889363602151653384) (lf 7852564549) (lf 7852564549))) (node (node (lf 112709673787525) (lf 3260771) (lf 891816087292264508) (lf 112709673787525)) (node (lf 3020251149) (lf 819738698689380376) (lf 3020251149) (lf 3020251149)) (node (lf 1679437) (lf 9150548943038434689100) (lf 1679437) (lf 1679437)) (node (lf 1657386792662138960) (lf 7305712370893166362636) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10182836929063844724740) (lf 878300893584719896) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 134702591025331) (lf 1116976278794076184) (lf 134702591025331) (lf 134702591025331)) (node (lf 14698602707) (lf 1004410478975811604) (lf 14698602707) (lf 14698602707)) (node (lf 66528305946681) (lf 7748461254658811691028) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 6107144219) (lf 900827139937992756) (lf 6107144219) (lf 6107144219)) (node (lf 138001394393243) (lf 963869282075574316) (lf 138001394393243) (lf 138001394393243)) (node (lf 121510733373595) (lf 945863679390810175) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105585) (lf 891803992664358950) (lf 2105585) (lf 2105585))))) (node (node (node (node (lf 1138821) (lf 3457297) (lf 8117396148228301717546) (lf 1138821)) (node (lf 51131384569869) (lf 102265521143866) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570745373) (lf 981896874993221676) (lf 68723570745373) (lf 68723570745373)) (node (lf 14832853197) (lf 122610311200848) (lf 14832853197) (lf 14832853197))) (node (node (lf 110511187435657) (lf 3227973) (lf 846777890921480248) (lf 110511187435657)) (node (lf 827445) (lf 8855247882485865283600) (lf 827445) (lf 827445)) (node (lf 57729796874311) (lf 8855337975369133785142) (lf 57729796874311) (lf 57729796874311)) (node (lf 8121098345) (lf 882780299661443080) (lf 8121098345) (lf 8121098345))) (node (node (lf 13892706443) (lf 3277175) (lf 891820485338775620) (lf 13892706443)) (node (lf 1974417) (lf 7527082313574408159256) (lf 1974417) (lf 1974417)) (node (lf 13758931085) (lf 122604673818632) (lf 13758931085) (lf 13758931085)) (node (lf 16846315699) (lf 9002857861673805905932) (lf 16846315699) (lf 16846315699))) (node (node (lf 1237015) (lf 878301993364799516) (lf 1237015) (lf 1237015)) (node (lf 101717107957911) (lf 9150395794262824747036) (lf 101717107957911) (lf 101717107957911)) (node (lf 1098999269451923604) (lf 122606687420454) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 8255332443) (lf 7748542319452104507412) (lf 8255332443) (lf 8255332443)))) (node (node (node (lf 1409359877) (lf 3375389) (lf 909820588586516522) (lf 1409359877)) (node (lf 121506572181645) (lf 963883583041880142) (lf 121506572181645) (lf 121506572181645)) (node (lf 565315) (lf 7527082325669036064814) (lf 565315) (lf 565315)) (node (lf 1585337443484827680) (lf 6272523563778688778248) (lf 1585337443484827680) (lf 1585337443484827680))) (node (node (lf 11476770955) (lf 3440975) (lf 7748542339243313807416) (lf 11476770955)) (node (lf 319497) (lf 9150503874056812068880) (lf 319497) (lf 319497)) (node (lf 13490503876) (lf 1116994970491748410) (lf 13490503876) (lf 13490503876)) (node (lf 15772246187) (lf 7231790286609372577804) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731940489) (lf 3359103) (lf 1098987168515031110) (lf 9731940489)) (node (lf 102816485367955) (lf 8855274908481676066840) (lf 102816485367955) (lf 102816485367955)) (node (lf 999912930287337614) (lf 1004411577682149384) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16712114357) (lf 990868890815528972) (lf 16712114357) (lf 16712114357))) (node (node (lf 48929945346069) (lf 113262784528428) (lf 48929945346069) (lf 48929945346069)) (node (lf 3825655833) (lf 7896125283639350624284) (lf 3825655833) (lf 3825655833)) (node (lf 1108007568553951430) (lf 122607492530226) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1056887) (lf 765703203097755686) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1105927) (lf 3326245) (lf 828760193877082162) (lf 1105927)) (node (lf 516111) (lf 6641512492847125954576) (lf 516111) (lf 516111)) (node (lf 112713432342661) (lf 7896026217641687826484) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892515) (lf 9002677715489687502856) (lf 1892515) (lf 1892515))) (node (node (lf 24740957921293) (lf 3490139) (lf 990893080071340088) (lf 24740957921293)) (node (lf 10994520702001000833034) (lf 6641530511643681980440) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 120410416455883) (lf 9150566955237920948296) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175194319) (lf 9002758782482003574796) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013723795) (lf 963877532305375248) (lf 120953259130968) (lf 12013723795)) (node (lf 64324987412501) (lf 7896134288639582126104) (lf 64324987412501) (lf 64324987412501)) (node (lf 7583965257) (lf 1004413776973873164) (lf 7583965257) (lf 7583965257)) (node (lf 16577781943) (lf 7231925398996240449556) (lf 16577781943) (lf 16577781943))) (node (node (lf 88520954912905) (lf 918829992434565166) (lf 88520954912905) (lf 88520954912905)) (node (lf 16711622809) (lf 1080949680798302236) (lf 16711622809) (lf 16711622809)) (node (lf 1794139) (lf 1004410481660166204) (lf 1794139) (lf 1794139)) (node (lf 2023647) (lf 828753597881057318) (lf 2023647) (lf 2023647)))) (node (node (node (lf 7305658333200028598407) (lf 3326259) (lf 7453376416366379712562) (lf 7305658333200028598407)) (node (lf 2214797329) (lf 819734300642869264) (lf 2214797329) (lf 2214797329)) (node (lf 127008023060679) (lf 918833288352202804) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876165) (lf 7305712368694143107080) (lf 1876165) (lf 1876165))) (node (node (lf 7526974222789667537028) (lf 3211625) (lf 945859281344397372) (lf 7526974222789667537028)) (node (lf 1433647) (lf 927825091356885016) (lf 1433647) (lf 1433647)) (node (lf 51132458688581) (lf 9150666036628746534988) (lf 51132458688581) (lf 51132458688581)) (node (lf 1974511) (lf 7231952416195958210572) (lf 1974511) (lf 1974511))) (node (node (lf 99516071190675) (lf 918823944382414872) (lf 99516071190675) (lf 99516071190675)) (node (lf 103916265447573) (lf 837755296490553372) (lf 103916265447573) (lf 103916265447573)) (node (lf 14698569875) (lf 1004418175557320724) (lf 14698569875) (lf 14698569875)) (node (lf 113643749955258445950943288) (lf 9002839851673342902292) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10537361547) (lf 981891933230809140) (lf 10537361547) (lf 10537361547)) (node (lf 138001260044443) (lf 98964368425004) (lf 138001260044443) (lf 138001260044443)) (node (lf 138003407790235) (lf 122608700686404) (lf 138003407790235) (lf 138003407790235)) (node (lf 3252619) (lf 945847188192903206) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138823) (lf 3178773) (lf 7453331375972059414570) (lf 1138823)) (node (lf 85837127663781805736230924) (lf 963880282359513160) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12685058205) (lf 963883575726948396) (lf 12685058205) (lf 12685058205)) (node (lf 121510666272924) (lf 1004423677276291154) (lf 121510666272924) (lf 121510666272924))) (node (node (lf 900803497552822404) (lf 3162439) (lf 7453367412465659838520) (lf 900803497552822404)) (node (lf 6912598055) (lf 7527109330774125920272) (lf 6912598055) (lf 6912598055)) (node (lf 48933703852101) (lf 8855364996966898057270) (lf 48933703852101) (lf 48933703852101)) (node (lf 1925227) (lf 891787499989942280) (lf 1925227) (lf 1925227))) (node (node (lf 7600842263877932630150) (lf 3473785) (lf 909834883848290372) (lf 7600842263877932630150)) (node (lf 30240126951443) (lf 810731504132325400) (lf 30240126951443) (lf 30240126951443)) (node (lf 44535523139655) (lf 122608700391487) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727597867123) (lf 7748524300655548481548) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5838921751) (lf 918820090991370268) (lf 5838921751) (lf 5838921751)) (node (lf 135802102669463) (lf 9150404801462079504412) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426915254355) (lf 1004410480452206634) (lf 65426915254355) (lf 65426915254355)) (node (lf 16846315707) (lf 990873288056635412) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 106501) (lf 3522845) (lf 93464394596394) (lf 106501)) (node (lf 8117288054694580748428) (lf 1080981571400237142) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1614019) (lf 9150422825756193669166) (lf 1614019) (lf 1614019)) (node (lf 942183) (lf 7453115184498247565320) (lf 942183) (lf 942183))) (node (node (lf 11476885643) (lf 3162451) (lf 9002920936257845018680) (lf 11476885643)) (node (lf 7046750217) (lf 8855364976076177129488) (lf 7046750217) (lf 7046750217)) (node (lf 13490503816) (lf 9150503904843137646664) (lf 13490503816) (lf 13490503816)) (node (lf 131957100675276) (lf 666609716570521612) (lf 131957100675276) (lf 131957100675276))) (node (node (lf 1204243) (lf 10939293740) (lf 9002956974950468698186) (lf 1204243)) (node (lf 8929061901273753084066) (lf 7600959361861928157208) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 5436465229) (lf 122604674023432) (lf 5436465229) (lf 5436465229)) (node (lf 8121147495) (lf 6936723450620822208532) (lf 8121147495) (lf 8121147495))) (node (node (lf 48929945329673) (lf 119859854393388) (lf 48929945329673) (lf 48929945329673)) (node (lf 8120639541) (lf 918820094212669468) (lf 8120639541) (lf 8120639541)) (node (lf 9076798001593970114710) (lf 122607492726834) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007679) (lf 7305712385186817523750) (lf 1007679) (lf 1007679)))) (node (node (node (lf 4764852231) (lf 3162411) (lf 7453331380370105925682) (lf 4764852231)) (node (lf 1319055) (lf 7895891089861657165840) (lf 1319055) (lf 1319055)) (node (lf 13758931077) (lf 9150422829054728552500) (lf 13758931077) (lf 13758931077)) (node (lf 1990851) (lf 6936723444023752441864) (lf 1990851) (lf 1990851))) (node (node (lf 80999653353768227677749252) (lf 3408225) (lf 882808886426894396) (lf 80999653353768227677749252)) (node (lf 129204361715851) (lf 7526974227183351070744) (lf 129204361715851) (lf 129204361715851)) (node (lf 120410282221707) (lf 1117002667073142856) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040911055) (lf 7453250294686092181516) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161436819) (lf 89619862355984) (lf 14161436819) (lf 14161436819)) (node (lf 64325255864341) (lf 8043744270026546003992) (lf 64325255864341) (lf 64325255864341)) (node (lf 101553901283135817486237712) (lf 1004423672578670604) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 66528440393817) (lf 801722103438393364) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 6789122479188201341064) (lf 981880387217866798) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 94905178124558541550665770) (lf 927837185984806956) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 67626206978123) (lf 1004418178241675324) (lf 67626206978123) (lf 67626206978123)) (node (lf 8658067577) (lf 846767995316830246) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1677795333) (lf 3473719) (lf 9002920932959310135346) (lf 1677795333)) (node (lf 10805813393) (lf 927820693310373904) (lf 10805813393) (lf 10805813393)) (node (lf 127007486173319) (lf 927840487606960180) (lf 127007486173319) (lf 127007486173319)) (node (lf 7047274535) (lf 828737103596027912) (lf 7047274535) (lf 7047274535))) (node (node (lf 918820095555379332) (lf 3408241) (lf 1098981670956695612) (lf 918820095555379332)) (node (lf 11142328850567594819598) (lf 83571205570584) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 44535388872717) (lf 9150548944137946316878) (lf 44535388872717) (lf 44535388872717)) (node (lf 7852679219) (lf 7748461250260765179916) (lf 7852679219) (lf 7852679219))) (node (node (lf 12147925139) (lf 963877532842246168) (lf 12147925139) (lf 12147925139)) (node (lf 846777897163571348) (lf 963856087935975452) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14832787605) (lf 1099000914557960212) (lf 14832787605) (lf 14832787605)) (node (lf 113643749955257345633878072) (lf 846758099175309332) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14698111123) (lf 107214464319540) (lf 14698111123) (lf 14698111123)) (node (lf 1126003273486385306) (lf 1116992771199516716) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 9224371956933029609626) (lf 1004418178912763974) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326211) (lf 1098969576328986662) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 90117) (lf 3178765) (lf 6936804527508742930474) (lf 90117)) (node (lf 1286173) (lf 1116999922186387510) (lf 1286173) (lf 1286173)) (node (lf 68723570860085) (lf 927851479636181036) (lf 68723570860085) (lf 68723570860085)) (node (lf 6241869853) (lf 122609103142986) (lf 6241869853) (lf 6241869853))) (node (node (lf 79791760533807327459983364) (lf 3473723) (lf 990889780731117618) (lf 79791760533807327459983364)) (node (lf 1368227) (lf 79173159059472) (lf 1368227) (lf 1368227)) (node (lf 8486466157489704943750) (lf 9150566944242804670516) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577781959) (lf 846751502105542664) (lf 16577781959) (lf 16577781959))) (node (node (lf 5301723143) (lf 3539313) (lf 990895279094595644) (lf 5301723143)) (node (lf 16040452263) (lf 7895990173451506008088) (lf 16040452263) (lf 16040452263)) (node (lf 121509793849541) (lf 9150566962934502342742) (lf 121509793849541) (lf 121509793849541)) (node (lf 16577896691) (lf 7231970430594467725324) (lf 16577896691) (lf 16577896691))) (node (node (lf 10268876933) (lf 89620667007004) (lf 10268876933) (lf 10268876933)) (node (lf 1098981675520925844) (lf 7527055294175667142684) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 14832672917) (lf 1004410480183771174) (lf 14832672917) (lf 14832672917)) (node (lf 1153058410315284664) (lf 9002857866071852417044) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 1335435) (lf 3375385) (lf 9002857878166480322602) (lf 1335435)) (node (lf 121506572230797) (lf 1117002669690388552) (lf 121506572230797) (lf 121506572230797)) (node (lf 1548473) (lf 1117010363385823276) (lf 1548473) (lf 1548473)) (node (lf 8657805401) (lf 14966128728) (lf 8657805401) (lf 8657805401))) (node (node (lf 2885787659) (lf 3162443) (lf 882806689014251576) (lf 2885787659)) (node (lf 127005875364007) (lf 8855337954478412857360) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259970569) (lf 7527172404258653405242) (lf 57729259970569) (lf 57729259970569)) (node (lf 2056427) (lf 1098953083654373384) (lf 2056427) (lf 2056427))) (node (node (lf 10035389081661512728588) (lf 3309947) (lf 107759119564868) (lf 10035389081661512728588)) (node (lf 11289920815357227335731) (lf 7896026202248525037592) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 61028197556239) (lf 1004379691844468744) (lf 61028197556239) (lf 61028197556239)) (node (lf 13724936103172250681444) (lf 990868890010124300) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12282159251) (lf 107212853706780) (lf 12282159251) (lf 12282159251)) (node (lf 1107986675685277846) (lf 7600959364060951412764) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 12618104419557713788998) (lf 1004423674591936554) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 68727732084797) (lf 1098959680724205588) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 9463472261) (lf 3490079) (lf 990885383489945642) (lf 9463472261)) (node (lf 270363) (lf 1117012567442522202) (lf 270363) (lf 270363)) (node (lf 11953940561512800755778) (lf 9150503890549486485550) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1925349) (lf 6124985639985762959368) (lf 1925349) (lf 1925349))) (node (node (lf 15944059559947) (lf 3359063) (lf 1098979471933440056) (lf 15944059559947)) (node (lf 1333122668064718856) (lf 9150548910053085855760) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 58829040082955) (lf 9150512912042392404040) (lf 58829040082955) (lf 58829040082955)) (node (lf 7584211051) (lf 6567788564747913576460) (lf 7584211051) (lf 7584211051))) (node (node (lf 5570256915) (lf 89619861700624) (lf 120952453791824) (lf 5570256915)) (node (lf 3825639475) (lf 900803496679899160) (lf 3825639475) (lf 3825639475)) (node (lf 5436465169) (lf 1004393985764278284) (lf 5436465169) (lf 5436465169)) (node (lf 16712130803) (lf 6789167512429386874900) (lf 16712130803) (lf 16712130803))) (node (node (lf 84628054252200188107210772) (lf 10939760684) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 136901614297269) (lf 8043744272225569259548) (lf 136901614297269) (lf 136901614297269)) (node (lf 48934106505241) (lf 1004413779926663224) (lf 48934106505241) (lf 48934106505241)) (node (lf 2105591) (lf 7231952430489609371686) (lf 2105591) (lf 2105591)))) (node (node (node (lf 11208302727) (lf 3359023) (lf 9002857882564526833714) (lf 11208302727)) (node (lf 1237135) (lf 7526974222785304559632) (lf 1237135) (lf 1237135)) (node (lf 47834057990151) (lf 8855337974269622157364) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852597349) (lf 747672311913824264) (lf 7852597349) (lf 7852597349))) (node (node (lf 112709673787531) (lf 3539297) (lf 7453376421863937851452) (lf 112709673787531)) (node (lf 1053944578863022218) (lf 702645113075236888) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8634004080183119200394) (lf 927853681746493516) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 70926084153425) (lf 765688909446594572) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 29139004497941) (lf 107212584615960) (lf 29139004497941) (lf 29139004497941)) (node (lf 93091568025198314593337364) (lf 981868289972715544) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12470404365078690807826) (lf 1004400583371014164) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 70926621122649) (lf 7305739396888977145876) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 828750302635262088) (lf 819754099167117364) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 138001394393267) (lf 900818886352863276) (lf 138001394393267) (lf 138001394393267)) (node (lf 12765696388745191309338) (lf 1004411581708681284) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 1056881) (lf 882796791798988838) (lf 1056881) (lf 1056881))))) (node (node (node (node (lf 155659) (lf 3375377) (lf 828755795293700138) (lf 155659)) (node (lf 33537050976269) (lf 963877535123947578) (lf 33537050976269) (lf 33537050976269)) (node (lf 33538661785629) (lf 109959484866604) (lf 33538661785629) (lf 33538661785629)) (node (lf 6241755165) (lf 1099000918181838922) (lf 6241755165) (lf 6241755165))) (node (node (lf 84122371432581) (lf 3547567) (lf 9003001997752602951730) (lf 84122371432581)) (node (lf 368645) (lf 7600869285471334072336) (lf 368645) (lf 368645)) (node (lf 57729259987013) (lf 9150422830154240180278) (lf 57729259987013) (lf 57729259987013)) (node (lf 8121032807) (lf 9002857859474782650376) (lf 8121032807) (lf 8121032807))) (node (node (lf 11745239183) (lf 3309941) (lf 891820483728162884) (lf 11745239183)) (node (lf 1433745) (lf 6715425574329711493144) (lf 1433745) (lf 1433745)) (node (lf 13758980237) (lf 1080983765658763354) (lf 13758980237) (lf 13758980237)) (node (lf 16577880275) (lf 846753701665669132) (lf 16577880275) (lf 16577880275))) (node (node (lf 12147990677) (lf 810737553593761820) (lf 12147990677) (lf 12147990677)) (node (lf 93696104730989123407855638) (lf 7527082315773431414812) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 120960373522580) (lf 1004418176765280294) (lf 120960373522580) (lf 120960373522580)) (node (lf 2056315) (lf 9002893894868871446548) (lf 2056315) (lf 2056315)))) (node (node (node (lf 7158066364012550996100) (lf 3490073) (lf 882798992432857130) (lf 7158066364012550996100)) (node (lf 103914654638221) (lf 981896882039767116) (lf 103914654638221) (lf 103914654638221)) (node (lf 2105529) (lf 131949717749804) (lf 2105529) (lf 2105529)) (node (lf 1585317652275527712) (lf 134155384815720) (lf 1585317652275527712) (lf 1585317652275527712))) (node (node (lf 5033517067) (lf 3342667) (lf 891813888269008952) (lf 5033517067)) (node (lf 1035927981061849222) (lf 7896125277042280857616) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57730333745161) (lf 9150512904345811009594) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943787) (lf 6567707499954620760076) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731956877) (lf 3441021) (lf 108858631127110) (lf 9731956877)) (node (lf 102816619602099) (lf 7379535382582227583000) (lf 102816619602099) (lf 102816619602099)) (node (lf 113813078204559) (lf 1004403881100640264) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712114419) (lf 990868890010189836) (lf 16712114419) (lf 16712114419))) (node (node (lf 14429905047) (lf 102265520603180) (lf 14429905047) (lf 14429905047)) (node (lf 3825655861) (lf 9150485866255372320796) (lf 3825655861) (lf 3825655861)) (node (lf 135804116164807) (lf 1004410480989077554) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792889672658288700) (lf 6789167522324991524902) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 13221601413) (lf 3227941) (lf 7453313365971596410930) (lf 13221601413)) (node (lf 221199) (lf 136352529088632) (lf 221199) (lf 221199)) (node (lf 11953940561512599404548) (lf 1116988373421981742) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1925351) (lf 666607517010395144) (lf 1925351) (lf 1925351))) (node (node (lf 42333143932939) (lf 3359067) (lf 990893079266000952) (lf 42333143932939)) (node (lf 32438613270539) (lf 1080943083728535568) (lf 32438613270539) (lf 32438613270539)) (node (lf 99740291179273090748661770) (lf 9150548940839411433544) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449731119) (lf 747674509326467084) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403094675) (lf 837759150552727568) (lf 1098999263142838352) (lf 10403094675)) (node (lf 64325524299827) (lf 8855355973274968883224) (lf 64325524299827) (lf 64325524299827)) (node (lf 7583965261) (lf 1004406080392364044) (lf 7583965261) (lf 7583965261)) (node (lf 16577880279) (lf 9002776801278559600660) (lf 16577880279) (lf 16577880279))) (node (node (lf 84122774184073) (lf 837765199141748782) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416622745) (lf 9150566931048665137180) (lf 12416622745) (lf 12416622745)) (node (lf 8120901657) (lf 1004423675531460664) (lf 8120901657) (lf 8120901657)) (node (lf 2056431) (lf 7748461264554416341030) (lf 2056431) (lf 2056431)))) (node (node (node (lf 11208417415) (lf 3162419) (lf 882803389405626418) (lf 11208417415)) (node (lf 2214830105) (lf 8855139796094808195088) (lf 2214830105) (lf 2214830105)) (node (lf 118211393167559) (lf 7896125296833490157620) (lf 118211393167559) (lf 118211393167559)) (node (lf 958565) (lf 7453250292487068925960) (lf 958565) (lf 958565))) (node (node (lf 112710479126669) (lf 3309923) (lf 9002902924058358759484) (lf 112710479126669)) (node (lf 33538124898317) (lf 837753097467297816) (lf 33538124898317) (lf 33538124898317)) (node (lf 44535388921925) (lf 963882478765523020) (lf 44535388921925) (lf 44535388921925)) (node (lf 1657395039200723024) (lf 7748434228663000907788) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 10182836931262867980292) (lf 878301993096364056) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 103915996995733) (lf 783712100156801052) (lf 103915996995733) (lf 103915996995733)) (node (lf 16309215443) (lf 1004411578487455764) (lf 16309215443) (lf 16309215443)) (node (lf 70926621024345) (lf 828743701202665492) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 6107389979) (lf 918841538447507508) (lf 6107389979) (lf 6107389979)) (node (lf 102816351084699) (lf 981883680853491756) (lf 102816351084699) (lf 102816351084699)) (node (lf 138003542139035) (lf 1004418178778546244) (lf 138003542139035) (lf 138003542139035)) (node (lf 3162371) (lf 91265371340838) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204357) (lf 3490065) (lf 828755796904312874) (lf 1204357)) (node (lf 85837127663781805736280084) (lf 107214866972730) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12685107381) (lf 1080976068271767596) (lf 12685107381) (lf 12685107381)) (node (lf 14832853149) (lf 14966128720) (lf 14832853149) (lf 14832853149))) (node (node (lf 684626317392527492) (lf 3260741) (lf 846777891995222072) (lf 684626317392527492)) (node (lf 1315106070263595012) (lf 9150395787665754980368) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 44535120453641) (lf 9150485880549023481910) (lf 44535120453641) (lf 44535120453641)) (node (lf 7584161865) (lf 882780300735184904) (lf 7584161865) (lf 7584161865))) (node (node (lf 11745222791) (lf 3375481) (lf 9002902928456405270596) (lf 11745222791)) (node (lf 16107552912) (lf 7896017195049270280216) (lf 16107552912) (lf 16107552912)) (node (lf 14832738445) (lf 122606687084582) (lf 14832738445) (lf 14832738445)) (node (lf 16309182643) (lf 7305793435686459179020) (lf 16309182643) (lf 16309182643))) (node (node (lf 3691192343) (lf 837759151358033948) (lf 3691192343) (lf 3691192343)) (node (lf 135802102669491) (lf 810733703155580956) (lf 135802102669491) (lf 135802102669491)) (node (lf 134155184144532) (lf 1099000915765919782) (lf 134155184144532) (lf 134155184144532)) (node (lf 8255135803) (lf 909808495569223700) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 73733) (lf 3391773) (lf 909820589123387434) (lf 73733)) (node (lf 121508719730837) (lf 1080977173353726030) (lf 121508719730837) (lf 121508719730837)) (node (lf 581699) (lf 7896017207143898185774) (lf 581699) (lf 581699)) (node (lf 843877) (lf 6789032397843495747592) (lf 843877) (lf 843877))) (node (node (lf 13624254603) (lf 3457359) (lf 909828285704781880) (lf 13624254603)) (node (lf 860199) (lf 918813497142902800) (lf 860199) (lf 860199)) (node (lf 110514207752328) (lf 7600977402648716738632) (lf 110514207752328) (lf 110514207752328)) (node (lf 16175161549) (lf 7305577262904345001996) (lf 16175161549) (lf 16175161549))) (node (node (lf 10805715085) (lf 3383707) (lf 111056580640842) (lf 10805715085)) (node (lf 133603213615283) (lf 9150422813661565763608) (lf 133603213615283) (lf 133603213615283)) (node (lf 1071978770998050958) (lf 1004413776705437704) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16443547829) (lf 1098955282677825548) (lf 16443547829) (lf 16443547829))) (node (node (lf 48932092846103) (lf 117658683621420) (lf 48932092846103) (lf 48932092846103)) (node (lf 8120639543) (lf 8043699236229295472668) (lf 8120639543) (lf 8120639543)) (node (lf 999917328870719638) (lf 1004418177570586674) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1056879) (lf 6789203551122010554406) (lf 1056879) (lf 1056879)))) (node (node (node (lf 2617319431) (lf 3375401) (lf 8117396152626348228658) (lf 2617319431)) (node (lf 10551816850932691550222) (lf 7379382255796850196496) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 15369576645) (lf 9150404814656219037748) (lf 15369576645) (lf 15369576645)) (node (lf 1990891) (lf 6272640657369000624136) (lf 1990891) (lf 1990891))) (node (node (lf 42333143965709) (lf 3539291) (lf 9003002001051137835064) (lf 42333143965709)) (node (lf 10994736874783114616842) (lf 6715317487938654404632) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 129206509478091) (lf 981894678251782216) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175194287) (lf 6789167508031340363788) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161207443) (lf 981891930814890000) (lf 1098999263142838360) (lf 14161207443)) (node (lf 4094107701) (lf 8855364980474223640600) (lf 4094107701) (lf 4094107701)) (node (lf 5436416017) (lf 122604942393356) (lf 5436416017) (lf 5436416017)) (node (lf 16577650871) (lf 7305712375291212873748) (lf 16577650871) (lf 16577650871))) (node (node (lf 101715631349909) (lf 927837191689322542) (lf 101715631349909) (lf 101715631349909)) (node (lf 1116994424628740248) (lf 1116978477817331740) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 51133398278219) (lf 891816085010505788) (lf 51133398278219) (lf 51133398278219)) (node (lf 1958111) (lf 9002839861568947552294) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1122313) (lf 3391797) (lf 7748524321546269409330) (lf 1122313)) (node (lf 270361) (lf 837748699420786704) (lf 270361) (lf 270361)) (node (lf 118210990497927) (lf 7896134304032744914996) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443547845) (lf 7748434226463977652232) (lf 16443547845) (lf 16443547845))) (node (node (lf 918813498284261508) (lf 3260777) (lf 103359999246396) (lf 918813498284261508)) (node (lf 11142112669538808283150) (lf 963853888912719896) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 42336231399437) (lf 1117004866096398412) (lf 42336231399437) (lf 42336231399437)) (node (lf 2105585) (lf 7305739392490930634764) (lf 2105585) (lf 2105585))) (node (node (lf 10268876947) (lf 918841536568459288) (lf 10268876947) (lf 10268876947)) (node (lf 134702859493557) (lf 900805692213264412) (lf 134702859493557) (lf 134702859493557)) (node (lf 8929206034056095482002) (lf 122605479329812) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 113643749955258445950812216) (lf 7231970434992514236436) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12550643867) (lf 1116991674574110772) (lf 12550643867) (lf 12550643867)) (node (lf 846779546229620890) (lf 900819985864507436) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 9224371956933029675210) (lf 1099000917779185732) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3285391) (lf 9002956955159259398182) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204359) (lf 3227925) (lf 846770193803214890) (lf 1204359)) (node (lf 86322065875085) (lf 963880284506996808) (lf 86322065875085) (lf 86322065875085)) (node (lf 103916332548252) (lf 1080977167783411756) (lf 103916332548252) (lf 103916332548252)) (node (lf 1827035) (lf 122609640210514) (lf 1827035) (lf 1827035))) (node (node (lf 900803498022609030) (lf 3211591) (lf 882806687403638840) (lf 900803498022609030)) (node (lf 3691307015) (lf 7527172381168909221904) (lf 3691307015) (lf 3691307015)) (node (lf 57729796874309) (lf 9150512902146787754038) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449960523) (lf 909801898499457032) (lf 7449960523) (lf 7449960523))) (node (node (lf 1187857) (lf 3506553) (lf 107758045757508) (lf 1187857)) (node (lf 32439150206995) (lf 6863008534118911098904) (lf 32439150206995) (lf 32439150206995)) (node (lf 61028331806795) (lf 122609640030271) (lf 61028331806795) (lf 61028331806795)) (node (lf 66528306159669) (lf 891789699013197836) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 10268893331) (lf 963877533110681628) (lf 10268893331) (lf 10268893331)) (node (lf 100617327796375) (lf 7379535384781250838556) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106587159) (lf 1004411579963850794) (lf 48934106587159) (lf 48934106587159)) (node (lf 16846250203) (lf 81370840432660) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 4630618117) (lf 3359007) (lf 990885382684540970) (lf 4630618117)) (node (lf 8117414157133615939732) (lf 1117010366271782998) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1630403) (lf 7527172397661583638574) (lf 1630403) (lf 1630403)) (node (lf 942187) (lf 630578719991365640) (lf 942187) (lf 942187))) (node (node (lf 13624369291) (lf 3195219) (lf 945857082321141816) (lf 13624369291)) (node (lf 466953) (lf 9150512881256066826256) (lf 466953) (lf 466953)) (node (lf 13490487432) (lf 918844283468480584) (lf 13490487432) (lf 13490487432)) (node (lf 16108044492) (lf 8117234002149041668108) (lf 16108044492) (lf 16108044492))) (node (node (lf 1812111379) (lf 95668450910254) (lf 111057654448202) (lf 1812111379)) (node (lf 8929043885775664726162) (lf 7896107267041817853976) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436465225) (lf 1004423672310235144) (lf 5436465225) (lf 5436465225)) (node (lf 8121147479) (lf 7231871355800711905300) (lf 8121147479) (lf 8121147479))) (node (node (lf 48932092846101) (lf 131952334995500) (lf 48932092846101) (lf 48932092846101)) (node (lf 66524279119897) (lf 7896134290838605381660) (lf 66524279119897) (lf 66524279119897)) (node (lf 5973401673) (lf 1099000916571226162) (lf 5973401673) (lf 5973401673)) (node (lf 974959) (lf 7453286337776762372134) (lf 974959) (lf 974959)))) (node (node (node (lf 4764917767) (lf 3244331) (lf 846774591849726002) (lf 4764917767)) (node (lf 1826977) (lf 8855121781696298680336) (lf 1826977) (lf 1826977)) (node (lf 8412634141899923931268) (lf 7527172400960118521908) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990819) (lf 7453232278088559411208) (lf 1990819) (lf 1990819))) (node (node (lf 81000833945388945089052676) (lf 3440993) (lf 7748515319844572790844) (lf 81000833945388945089052676)) (node (lf 129205167022219) (lf 7895909108658213191704) (lf 129205167022219) (lf 129205167022219)) (node (lf 129206509461643) (lf 7896134317226884448332) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040911023) (lf 765688907835981836) (lf 16040911023) (lf 16040911023))) (node (node (lf 7748434236364146507923) (lf 107212048400400) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094074901) (lf 8855401009271242670104) (lf 4094074901) (lf 4094074901)) (node (lf 1728595) (lf 122604942589964) (lf 1728595) (lf 1728595)) (node (lf 66528440393785) (lf 801722104512135188) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 720660063086346376) (lf 1080959579020197934) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 94905178124558541550665754) (lf 1080959575597105196) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398212635) (lf 122608163684412) (lf 51133398212635) (lf 51133398212635)) (node (lf 8658067569) (lf 8117414160427787976742) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1677860873) (lf 3506487) (lf 97862441107506) (lf 1677860873)) (node (lf 1319069) (lf 963849490866208784) (lf 1319069) (lf 1319069)) (node (lf 8486466157489772093634) (lf 8043744285419708792884) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7986798663) (lf 828737104132898824) (lf 7986798663) (lf 7986798663))) (node (node (lf 1171471) (lf 3441009) (lf 945859282820808764) (lf 1171471)) (node (lf 11745452199) (lf 6641611576436974796824) (lf 11745452199) (lf 11745452199)) (node (lf 51132727140365) (lf 9150566958536455831630) (lf 51132727140365) (lf 51132727140365)) (node (lf 7986896979) (lf 828739303156154380) (lf 7986896979) (lf 7986896979))) (node (node (lf 86321931657349) (lf 981891931351760920) (lf 86321931657349) (lf 86321931657349)) (node (lf 1098981675520925874) (lf 981870486713892892) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16443400389) (lf 1004396186532397094) (lf 16443400389) (lf 16443400389)) (node (lf 136905775554745) (lf 7748479269057321205780) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12550627467) (lf 837769597188259894) (lf 12550627467) (lf 12550627467)) (node (lf 1126002723126591642) (lf 900822184887795756) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9224371956382669815962) (lf 122608834773062) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3482023) (lf 6789203553321033809962) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 155653) (lf 3244301) (lf 7231952432688632627242) (lf 155653)) (node (lf 15944730714125) (lf 100066497888310) (lf 15944730714125) (lf 15944730714125)) (node (lf 33539064438813) (lf 963880277192015916) (lf 33539064438813) (lf 33539064438813)) (node (lf 68725718605901) (lf 122609103208522) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 84122371432583) (lf 3506491) (lf 97863514914866) (lf 84122371432583)) (node (lf 1400995) (lf 6862999522521609830416) (lf 1400995) (lf 1400995)) (node (lf 1646665) (lf 981883683135504436) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 846751502642413576) (lf 16577781927) (lf 16577781927))) (node (node (lf 5301985295) (lf 3178869) (lf 9003002003250161090620) (lf 5301985295)) (node (lf 16040452239) (lf 8855220865286147522584) (lf 16040452239) (lf 16040452239)) (node (lf 13758980293) (lf 981902374833176662) (lf 13758980293) (lf 13758980293)) (node (lf 16846332147) (lf 7305757406889440149516) (lf 16846332147) (lf 16846332147))) (node (node (lf 12147957909) (lf 85766403620892) (lf 12147957909) (lf 12147957909)) (node (lf 1499191) (lf 9150368772665060474908) (lf 1499191) (lf 1499191)) (node (lf 16443482261) (lf 1004411579695415334) (lf 16443482261) (lf 16443482261)) (node (lf 136905708437688) (lf 7305793440084505690132) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 1597579) (lf 3408153) (lf 7453367404769078444074) (lf 1597579)) (node (lf 88521223348365) (lf 1117002671837872200) (lf 88521223348365) (lf 88521223348365)) (node (lf 1548449) (lf 1080983764853276716) (lf 1548449) (lf 1548449)) (node (lf 6241853473) (lf 134155384815704) (lf 6241853473) (lf 6241853473))) (node (node (lf 5033271307) (lf 3195211) (lf 7453376419664914595896) (lf 5033271307)) (node (lf 819750800901554310) (lf 9150485859658302554128) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57730333810761) (lf 8855337977568157040698) (lf 57730333810761) (lf 57730333810761)) (node (lf 1925323) (lf 74773770731528) (lf 1925323) (lf 1925323))) (node (node (lf 10035389081661512728584) (lf 3375485) (lf 1098986069003403332) (lf 10035389081661512728584)) (node (lf 11289920813158069854226) (lf 8855256894083166552088) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 12322920481182758551566) (lf 1004384089891045384) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 13724918087124272316468) (lf 76972793921548) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 14429642899) (lf 95668450738220) (lf 14429642899) (lf 14429642899)) (node (lf 1107986675685179542) (lf 7896107269240841109532) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 12617969311018801217558) (lf 122606955855914) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 68727329235005) (lf 990873288862040084) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 10000343173) (lf 3522847) (lf 6936804531906789441586) (lf 10000343173)) (node (lf 270359) (lf 119859854671962) (lf 270359) (lf 270359)) (node (lf 11953832472922519257092) (lf 9150512897748741242926) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1990885) (lf 6567707497755597504520) (lf 1990885) (lf 1990885))) (node (node (lf 24740152582155) (lf 3424599) (lf 945857082723811384) (lf 24740152582155)) (node (lf 1400875) (lf 9150566924451595370512) (lf 1400875) (lf 1400875)) (node (lf 58829979639883) (lf 927851482723237960) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584211023) (lf 6789149493632830849036) (lf 7584211023) (lf 7584211023))) (node (node (lf 5570453523) (lf 783715955024183312) (lf 6980042832) (lf 5570453523)) (node (lf 31339638579221) (lf 7600977376260437671960) (lf 31339638579221) (lf 31339638579221)) (node (lf 62127843434513) (lf 1004396184787566604) (lf 62127843434513) (lf 62127843434513)) (node (lf 16712130791) (lf 6936741465019331723284) (lf 16712130791) (lf 16712130791))) (node (node (lf 84628054252196339615170568) (lf 810743601377476654) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12416639129) (lf 9150548916650155622428) (lf 12416639129) (lf 12416639129)) (node (lf 66526426882073) (lf 122607895183416) (lf 66526426882073) (lf 66526426882073)) (node (lf 2105583) (lf 7305739406784581795878) (lf 2105583) (lf 2105583)))) (node (node (node (lf 13355786375) (lf 3440943) (lf 7305793456577180106802) (lf 13355786375)) (node (lf 1826967) (lf 7600761199080276983824) (lf 1826967) (lf 1826967)) (node (lf 98531217821735768226848834) (lf 9150485879449511854132) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7047258181) (lf 6789167505832317108232) (lf 7047258181) (lf 7047258181))) (node (node (lf 112710479093899) (lf 3162467) (lf 891816085681651772) (lf 112710479093899)) (node (lf 8633913991695749628042) (lf 783709901133545496) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8634058123378647646346) (lf 8043744298613848326220) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13577380161132323209296) (lf 6789203536828359393292) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 10182728842672787832836) (lf 783715955561054232) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 103916265447603) (lf 9150666008041444212760) (lf 103916265447603) (lf 103916265447603)) (node (lf 12470512451469747699730) (lf 1004403881905946644) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 66528306077785) (lf 7453313349478921994260) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1269787) (lf 837768497676632116) (lf 1269787) (lf 1269787)) (node (lf 103916399583387) (lf 918833285130780716) (lf 103916399583387) (lf 103916399583387)) (node (lf 121510733439179) (lf 1004413780731969604) (lf 121510733439179) (lf 121510733439179)) (node (lf 17249018097) (lf 882796792335859750) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 9518817189505810874372) (lf 3408145) (lf 7748461266753439596586) (lf 9518817189505810874372)) (node (lf 51129237020685) (lf 1116994973108994106) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570810925) (lf 927853678659469356) (lf 68723570810925) (lf 68723570810925)) (node (lf 8389369885) (lf 122609640030288) (lf 8389369885) (lf 8389369885))) (node (node (lf 110510650499205) (lf 3178821) (lf 1098976173398753330) (lf 110510650499205)) (node (lf 827437) (lf 7896017190651223769104) (lf 827437) (lf 827437)) (node (lf 40136939708425) (lf 7527172402059630149686) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121032805) (lf 7305793433487435923464) (lf 8121032805) (lf 8121032805))) (node (node (lf 13892722831) (lf 3342709) (lf 7748524331441874059332) (lf 13892722831)) (node (lf 1974447) (lf 6862999526919656341528) (lf 1974447) (lf 1974447)) (node (lf 14832738501) (lf 1117012562677792858) (lf 14832738501) (lf 14832738501)) (node (lf 16577880243) (lf 8117414146134136815628) (lf 16577880243) (lf 16577880243))) (node (node (lf 12147925125) (lf 878300893853155356) (lf 12147925125) (lf 12147925125)) (node (lf 93696104730989123407757334) (lf 7896017197248293535772) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134155184259220) (lf 122606687289382) (lf 134155184259220) (lf 134155184259220)) (node (lf 8389615707) (lf 7453376399873705295892) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 1089541) (lf 3522841) (lf 891806191687614506) (lf 1089541)) (node (lf 121506840682637) (lf 1117004870861127756) (lf 121506840682637) (lf 121506840682637)) (node (lf 140750106329248) (lf 136347764326444) (lf 140750106329248) (lf 140750106329248)) (node (lf 1585337443753328672) (lf 5460866824533992112136) (lf 1585337443753328672) (lf 1585337443753328672))) (node (node (lf 9597722763) (lf 3391821) (lf 9002902921859335503928) (lf 9597722763)) (node (lf 8486322024707295297670) (lf 8043699229632225706000) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99135754527527676485861384) (lf 9150548933142830039098) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16846250187) (lf 6789068428839538032652) (lf 16846250187) (lf 16846250187))) (node (node (lf 9731956873) (lf 3506557) (lf 9002956972751445442630) (lf 9731956873)) (node (lf 100617462112403) (lf 7527109335172172431384) (lf 100617462112403) (lf 100617462112403)) (node (lf 131405532684431) (lf 1004406080123928584) (lf 131405532684431) (lf 131405532684431)) (node (lf 16443662517) (lf 76972793987084) (lf 16443662517) (lf 16443662517))) (node (node (lf 7896026202252887867526) (lf 109964249595948) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 31339772813337) (lf 900805695703154716) (lf 31339772813337) (lf 31339772813337)) (node (lf 118211661586583) (lf 1004411580500721714) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020102025499227422780) (lf 6936741474914936373286) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 13221666949) (lf 3260709) (lf 828760193340211250) (lf 13221666949)) (node (lf 188431) (lf 5756068777307456864272) (lf 188431) (lf 188431)) (node (lf 13758963909) (lf 7379517383576880857140) (lf 13758963909) (lf 13758963909)) (node (lf 1990887) (lf 8117233999950018412552) (lf 1990887) (lf 1990887))) (node (node (lf 24740152582149) (lf 3391835) (lf 101162049798200) (lf 24740152582149)) (node (lf 58827831877675) (lf 702645107706527768) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291233316286277107722) (lf 963880279742267464) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175194347) (lf 747674509863337996) (lf 16175194347) (lf 16175194347))) (node (node (lf 12013707411) (lf 900827137522073616) (lf 134148204068944) (lf 12013707411)) (node (lf 3557187605) (lf 9150503878454858579992) (lf 3557187605) (lf 3557187605)) (node (lf 5436448785) (lf 1004410478438940684) (lf 5436448785) (lf 5436448785)) (node (lf 16577880247) (lf 6789203541226405904404) (lf 16577880247) (lf 16577880247))) (node (node (lf 101715094462613) (lf 900815593925050414) (lf 101715094462613) (lf 101715094462613)) (node (lf 16711622837) (lf 981870488995971100) (lf 16711622837) (lf 16711622837)) (node (lf 66526426767385) (lf 122607895380024) (lf 66526426767385) (lf 66526426767385)) (node (lf 2056415) (lf 828753596807315494) (lf 2056415) (lf 2056415)))) (node (node (node (lf 13355901063) (lf 3227955) (lf 882803390479368242) (lf 13355901063)) (node (lf 2214830097) (lf 702640715028725776) (lf 2214830097) (lf 2214830097)) (node (lf 127007486189767) (lf 8043699249423435006004) (lf 127007486189767) (lf 127007486189767)) (node (lf 827461) (lf 765686708812726280) (lf 827461) (lf 827461))) (node (node (lf 112710479093893) (lf 3342691) (lf 7748542341442337062972) (lf 112710479093893)) (node (lf 4094009357) (lf 900803493190008856) (lf 4094009357) (lf 4094009357)) (node (lf 51132727140427) (lf 9150566957436944203852) (lf 51132727140427) (lf 51132727140427)) (node (lf 13577380161132323209296) (lf 801717706465624076) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 10182836931263069331460) (lf 837759151089598488) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 134702859460787) (lf 810733698323677212) (lf 134702859460787) (lf 134702859460787)) (node (lf 14430134419) (lf 1004413777510744084) (lf 14430134419) (lf 14430134419)) (node (lf 66527500640313) (lf 8117396136133673811988) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 85232590957988797898440714) (lf 927848737702264884) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 138001260109995) (lf 1080962874132037676) (lf 138001260109995) (lf 138001260109995)) (node (lf 138003407855819) (lf 122608700555332) (lf 138003407855819) (lf 138003407855819)) (node (lf 3187075) (lf 990883183661285414) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335429) (lf 3522833) (lf 9002839863767970807850) (lf 1335429)) (node (lf 85837127663781805736280076) (lf 918844288233209928) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685107357) (lf 1117004865827602476) (lf 12685107357) (lf 12685107357)) (node (lf 121510733389981) (lf 134155384815696) (lf 121510733389981) (lf 121510733389981))) (node (node (lf 7379382255801213173892) (lf 3293509) (lf 9002857885863061717048) (lf 7379382255801213173892)) (node (lf 1368103) (lf 810727106085814288) (lf 1368103) (lf 1368103)) (node (lf 57730333745223) (lf 900819989354315830) (lf 57730333745223) (lf 57730333745223)) (node (lf 8121032777) (lf 891787498379329544) (lf 8121032777) (lf 8121032777))) (node (node (lf 13892706439) (lf 3424633) (lf 7748542345840383574084) (lf 13892706439)) (node (lf 1466419) (lf 8855247886883911794712) (lf 1466419) (lf 1466419)) (node (lf 990904631520952460) (lf 122607492390962) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9224480056519836713138) (lf 7748515293456293724172) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5838675991) (lf 900827138327379996) (lf 5838675991) (lf 5838675991)) (node (lf 101717107859607) (lf 7379517370382741323804) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761367) (lf 1004403883382341674) (lf 1761367) (lf 1761367)) (node (lf 114248065300118170422165562) (lf 9002920916466635718676) (lf 114248065300118170422165562) (lf 114248065300118170422165562)))) (node (node (node (lf 4630585349) (lf 3440925) (lf 8117477213021594533930) (lf 4630585349)) (node (lf 121508719730829) (lf 1117005970372755534) (lf 121508719730829) (lf 121508719730829)) (node (lf 614467) (lf 9150395804158429397038) (lf 614467) (lf 614467)) (node (lf 876645) (lf 6936606350433440595976) (lf 876645) (lf 876645))) (node (node (lf 11476787339) (lf 3490127) (lf 8117477220718175928376) (lf 11476787339)) (node (lf 3825524745) (lf 7896134284241535614992) (lf 3825524745) (lf 3825524745)) (node (lf 110514207752328) (lf 7896125307828606435400) (lf 110514207752328) (lf 110514207752328)) (node (lf 16175112397) (lf 666609716033650700) (lf 16175112397) (lf 16175112397))) (node (node (lf 10805715081) (lf 3506559) (lf 990902974870585418) (lf 10805715081)) (node (lf 102816619585683) (lf 837753101896597528) (lf 102816619585683) (lf 102816619585683)) (node (lf 1071978770998018190) (lf 122604673957896) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1117027414004498612) (lf 6567788569145960087572) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 48930482233365) (lf 117660831105068) (lf 48930482233365) (lf 48930482233365)) (node (lf 66524279136281) (lf 8855355975473992138780) (lf 66524279136281) (lf 66524279136281)) (node (lf 1108007568553951382) (lf 122607492595762) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1007735) (lf 6936777503711955402790) (lf 1007735) (lf 1007735)))) (node (node (node (lf 4764803079) (lf 3424553) (lf 828760194950823986) (lf 4764803079)) (node (lf 1319067) (lf 7526956208386795044880) (lf 1319067) (lf 1319067)) (node (lf 13490495621) (lf 7379535397975390371892) (lf 13490495621) (lf 13490495621)) (node (lf 1925315) (lf 6567788562548890320904) (lf 1925315) (lf 1925315))) (node (node (lf 42334217707533) (lf 3318163) (lf 1098979471933636664) (lf 42334217707533)) (node (lf 10994736881380184383498) (lf 6862891440528599253016) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 113813212455051) (lf 9150666034429723279432) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040943823) (lf 7231889365801174908940) (lf 16040943823) (lf 16040943823))) (node (node (lf 12013756563) (lf 1080971122617221136) (lf 134148204068952) (lf 12013756563)) (node (lf 3825639445) (lf 9150512885654113337368) (lf 3825639445) (lf 3825639445)) (node (lf 62127843385361) (lf 1004418175020449804) (lf 62127843385361) (lf 62127843385361)) (node (lf 9150697582724241866934) (lf 801722102901522452) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 101715094446217) (lf 963865988708352046) (lf 101715094446217) (lf 101715094446217)) (node (lf 1531963) (lf 810743593928343596) (lf 1531963) (lf 1531963)) (node (lf 67626206978131) (lf 1004411581171810364) (lf 67626206978131) (lf 67626206978131)) (node (lf 1153058960071049438) (lf 7231970444888118886438) (lf 1153058960071049438) (lf 1153058960071049438)))) (node (node (node (lf 13745036271623) (lf 3359031) (lf 891810589734125618) (lf 13745036271623)) (node (lf 270353) (lf 900799095143497744) (lf 270353) (lf 270353)) (node (lf 127008023109831) (lf 8855364995867386429492) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892455) (lf 9002812823478508863496) (lf 1892455) (lf 1892455))) (node (node (lf 918820095555379338) (lf 3285391) (lf 990895278289190972) (lf 918820095555379338)) (node (lf 11142328850567594852390) (lf 1080947480969183256) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 51132458688525) (lf 8043744299713359953998) (lf 51132458688525) (lf 51132458688525)) (node (lf 1990771) (lf 7453313345080875483148) (lf 1990771) (lf 1990771))) (node (node (lf 99516339626131) (lf 927848735823216664) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702591025301) (lf 918820090991181852) (lf 134702591025301) (lf 134702591025301)) (node (lf 14832787653) (lf 1004423673115541524) (lf 14832787653) (lf 14832787653)) (node (lf 113643491687329514818043960) (lf 7305757411287486660628) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14698127515) (lf 1116999922052169780) (lf 14698127515) (lf 14698127515)) (node (lf 1126003273486450858) (lf 927841584031383596) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 8191345281055680184474) (lf 1004413780866187334) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3293443) (lf 91266445148198) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1335431) (lf 3277077) (lf 846770194340085802) (lf 1335431)) (node (lf 103914386186389) (lf 981894683016511560) (lf 103914386186389) (lf 103914386186389)) (node (lf 516155) (lf 1117005965339246636) (lf 516155) (lf 516155)) (node (lf 1827031) (lf 1098993765584617535) (lf 1827031) (lf 1827031))) (node (node (lf 900803498022609028) (lf 3260743) (lf 7748515317645549535288) (lf 900803498022609028)) (node (lf 6912663591) (lf 7600959357463881646096) (lf 6912663591) (lf 6912663591)) (node (lf 44535120437257) (lf 9150548930943806783542) (lf 44535120437257) (lf 44535120437257)) (node (lf 8255266891) (lf 74772696924168) (lf 8255266891) (lf 8255266891))) (node (node (lf 44531361882121) (lf 3539321) (lf 107759119499332) (lf 44531361882121)) (node (lf 63225878454323) (lf 7379517368183718068248) (lf 63225878454323) (lf 63225878454323)) (node (lf 61028331806791) (lf 14965997631) (lf 61028331806791) (lf 61028331806791)) (node (lf 68727597867109) (lf 9002902897670079692812) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10268893319) (lf 1080971123422527516) (lf 10268893319) (lf 10268893319)) (node (lf 135801968418983) (lf 7527109337371195686940) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426915254343) (lf 1004413778987139114) (lf 65426915254343) (lf 65426915254343)) (node (lf 16846250171) (lf 1098959680724140052) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 172037) (lf 3408159) (lf 93465468338218) (lf 172037)) (node (lf 8117414157133615939724) (lf 1117010368419266646) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1663171) (lf 8855337970971087274030) (lf 1663171) (lf 1663171)) (node (lf 942147) (lf 630578720528236552) (lf 942147) (lf 942147))) (node (node (lf 13624500363) (lf 3277139) (lf 101160975990840) (lf 13624500363)) (node (lf 860217) (lf 927820696397660176) (lf 860217) (lf 860217)) (node (lf 1663051) (lf 7896134315027861192776) (lf 1663051) (lf 1663051)) (node (lf 15705342156) (lf 666609717644263436) (lf 15705342156) (lf 15705342156))) (node (node (lf 3422724115) (lf 878285499884830736) (lf 115454627168336) (lf 3422724115)) (node (lf 8929061900174174208146) (lf 8043681219631762702360) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 62127843434569) (lf 122604674154504) (lf 62127843434569) (lf 62127843434569)) (node (lf 8121147447) (lf 747678908983590932) (lf 8121147447) (lf 8121147447))) (node (node (lf 48932092846089) (lf 131948912074796) (lf 48932092846089) (lf 48932092846089)) (node (lf 8120639513) (lf 8043708243428550230044) (lf 8120639513) (lf 8120639513)) (node (lf 8120901719) (lf 1004406083345154104) (lf 8120901719) (lf 8120901719)) (node (lf 909375) (lf 7748434242956652068902) (lf 909375) (lf 909375)))) (node (node (node (lf 4765048839) (lf 3309867) (lf 846774592386596914) (lf 4765048839)) (node (lf 1269911) (lf 9150269686876188377104) (lf 1269911) (lf 1269911)) (node (lf 1630279) (lf 7600959377255090946100) (lf 1630279) (lf 1630279)) (node (lf 1597603) (lf 747672310303211528) (lf 1597603) (lf 1597603))) (node (node (lf 81000834017446539126980612) (lf 3473761) (lf 882808886963765308) (lf 81000834017446539126980612)) (node (lf 837765199679471754) (lf 8043483061248158040088) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 129207314768011) (lf 8043708269816829296716) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040714415) (lf 7748398199865981878284) (lf 16040714415) (lf 16040714415))) (node (node (lf 1220629) (lf 734172511369134104) (lf 1220629) (lf 1220629)) (node (lf 7852236853) (lf 9150548914451132366872) (lf 7852236853) (lf 7852236853)) (node (lf 63228026216531) (lf 1099000914021089292) (lf 63228026216531) (lf 63228026216531)) (node (lf 66528440295513) (lf 9002812830075578630164) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 828750302635278484) (lf 1116988376039227438) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 94905178124558541550600218) (lf 1116988373152940076) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 50033349713947) (lf 1004423675799896124) (lf 50033349713947) (lf 50033349713947)) (node (lf 1056893) (lf 846767996390572070) (lf 1056893) (lf 1056893)))) (node (node (node (lf 40133852274697) (lf 3522871) (lf 1098976173398556722) (lf 40133852274697)) (node (lf 10805780625) (lf 981863889644126224) (lf 10805780625) (lf 10805780625)) (node (lf 7896134315035445444742) (lf 8855401024664405458996) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6912794663) (lf 8117396129536604045320) (lf 6912794663) (lf 6912794663))) (node (node (lf 3154255887) (lf 3457393) (lf 990895278289256508) (lf 3154255887)) (node (lf 11745452175) (lf 6715398552731947221016) (lf 11745452175) (lf 11745452175)) (node (lf 51132458639373) (lf 9150666037728258162766) (lf 51132458639373) (lf 51132458639373)) (node (lf 8255332435) (lf 8117396131735627300876) (lf 8255332435) (lf 8255332435))) (node (node (lf 99516339658901) (lf 1080971123154092056) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002857885867424759956) (lf 1080949679992438812) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14161584277) (lf 1004400584578973734) (lf 14161584277) (lf 14161584277)) (node (lf 141303956283577) (lf 846758099712180244) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14698111115) (lf 900827140072210486) (lf 14698111115) (lf 14698111115)) (node (lf 1548349) (lf 918836583665713196) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 1004423676470984774) (lf 1810525) (lf 1810525)) (node (lf 3211529) (lf 6936777505910978658346) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 90119) (lf 3293453) (lf 7305739408983605051434) (lf 90119)) (node (lf 33537051025421) (lf 107214598537270) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570860077) (lf 1080973869248479276) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725718605853) (lf 1004423676739420234) (lf 68725718605853) (lf 68725718605853))) (node (node (lf 110510650499207) (lf 3522875) (lf 1098976173398622258) (lf 110510650499207)) (node (lf 1466531) (lf 7379508356586416799760) (lf 1466531) (lf 1466531)) (node (lf 44535120453701) (lf 9150666023434607001652) (lf 44535120453701) (lf 44535120453701)) (node (lf 15503777959) (lf 8117414143935113560072) (lf 15503777959) (lf 15503777959))) (node (node (lf 9731956875) (lf 3195253) (lf 1098981670956892220) (lf 9731956875)) (node (lf 131403384971407) (lf 9150368770466037219352) (lf 131403384971407) (lf 131403384971407)) (node (lf 112713566560397) (lf 9150666042126304673878) (lf 112713566560397) (lf 112713566560397)) (node (lf 16443662547) (lf 846753701128798220) (lf 16443662547) (lf 16443662547))) (node (node (lf 99516339626117) (lf 783715955829489692) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339772796967) (lf 6862999529118679597084) (lf 31339772796967) (lf 31339772796967)) (node (lf 16443285653) (lf 1004413778718703654) (lf 16443285653) (lf 16443285653)) (node (lf 140754200477880) (lf 7748515297854340235284) (lf 140754200477880) (lf 140754200477880)))) (node (node (node (lf 1335443) (lf 3424537) (lf 882798990822244394) (lf 1335443)) (node (lf 103914654638229) (lf 109964250021960) (lf 103914654638229) (lf 103914654638229)) (node (lf 2105533) (lf 119855089664044) (lf 2105533) (lf 2105533)) (node (lf 8657772625) (lf 122610311299164) (lf 8657772625) (lf 8657772625))) (node (node (lf 2885804043) (lf 3260747) (lf 891813886658396216) (lf 2885804043)) (node (lf 1035927981531652258) (lf 900799098633388048) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 48933703852041) (lf 900822188377571386) (lf 48933703852041) (lf 48933703852041)) (node (lf 1925291) (lf 990866691792273416) (lf 1925291) (lf 1925291))) (node (node (lf 10035389081661512712200) (lf 3391869) (lf 9002920943954426413126) (lf 10035389081661512712200)) (node (lf 11289920815357093109778) (lf 9150404799263056248856) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 12322920481182758518798) (lf 1004393985495842824) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 13724936101522781798452) (lf 945832894541742092) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 12282159239) (lf 98966985670700) (lf 12282159239) (lf 12282159239)) (node (lf 1107986125593821334) (lf 8043681221830785957916) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12618104419557713788950) (lf 1004403883919212594) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 14020102025499227619420) (lf 9003001981259928535060) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 13221568645) (lf 3178789) (lf 7231952437086679138354) (lf 13221568645)) (node (lf 270351) (lf 1117024662070427760) (lf 270351) (lf 270351)) (node (lf 97926681079912863791333380) (lf 9150548926545760272430) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876163) (lf 6789068426640514777096) (lf 1876163) (lf 1876163))) (node (node (lf 42332338626571) (lf 3490135) (lf 8117513249515194957880) (lf 42332338626571)) (node (lf 32438747504683) (lf 981863891926204432) (lf 32438747504683) (lf 32438747504683)) (node (lf 50033081278475) (lf 8043744296414825070664) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584210991) (lf 6936723446222775697420) (lf 7584210991) (lf 7584210991))) (node (node (lf 82814444134824463330082835) (lf 878300893047848976) (lf 134148203937872) (lf 82814444134824463330082835)) (node (lf 64325255864371) (lf 7896125281440327368728) (lf 64325255864371) (lf 64325255864371)) (node (lf 5436448841) (lf 1004400582834143244) (lf 5436448841) (lf 5436448841)) (node (lf 16712130775) (lf 7453250299084138692628) (lf 16712130775) (lf 16712130775))) (node (node (lf 84628054252200188107210760) (lf 878300895061114926) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16711622839) (lf 963856090486456348) (lf 16711622839) (lf 16711622839)) (node (lf 8120901705) (lf 1004418177973239864) (lf 8120901705) (lf 8120901705)) (node (lf 2105567) (lf 7453313359374526644262) (lf 2105567) (lf 2105567)))) (node (node (node (lf 11208351879) (lf 3457327) (lf 882803388868755506) (lf 11208351879)) (node (lf 1826959) (lf 7895909104260166680592) (lf 1826959) (lf 1826959)) (node (lf 98531217785703672605851654) (lf 900818889842688052) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 860261) (lf 6936741458422261956616) (lf 860261) (lf 860261))) (node (node (lf 86321394720901) (lf 3195235) (lf 7748524327043827548220) (lf 86321394720901)) (node (lf 4094009387) (lf 810731499300421656) (lf 4094009387) (lf 4094009387)) (node (lf 8634058124478159274122) (lf 8855401037858544992332) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1657395039200723048) (lf 6936777489418304241676) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 10182836931263069331474) (lf 878297595049787416) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 101716973740181) (lf 1080947481775046680) (lf 101716973740181) (lf 101716973740181)) (node (lf 12470512453668770955282) (lf 1004406080929234964) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 66528306077753) (lf 828743700665794580) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3959660571) (lf 900818886352986164) (lf 3959660571) (lf 3959660571)) (node (lf 138001394393259) (lf 927840484519739436) (lf 138001394393259) (lf 138001394393259)) (node (lf 138003542139091) (lf 122608700489796) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105593) (lf 882796793409601574) (lf 2105593) (lf 2105593))))) (node (node (node (node (lf 1106053) (lf 3440913) (lf 828755795830571050) (lf 1106053)) (node (lf 51131384569877) (lf 1116999922454822970) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570810909) (lf 963882476215304236) (lf 68723570810909) (lf 68723570810909)) (node (lf 68725718491165) (lf 14965997648) (lf 68725718491165) (lf 68725718491165))) (node (node (lf 110511187370117) (lf 3195205) (lf 846777890384609336) (lf 110511187370117)) (node (lf 434181) (lf 8043591143241168617488) (lf 434181) (lf 434181)) (node (lf 48933703852103) (lf 7600959378354602573878) (lf 48933703852103) (lf 48933703852103)) (node (lf 66528037642313) (lf 882780299124572168) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11745222795) (lf 3252619) (lf 891820484265033796) (lf 11745222795)) (node (lf 16174669969) (lf 7379508360984463310872) (lf 16174669969) (lf 16174669969)) (node (lf 121509793800333) (lf 1117024657305698416) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846315731) (lf 846753702739410956) (lf 16846315731) (lf 16846315731))) (node (node (lf 6641530511650192507012) (lf 819744752848519196) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101717107957927) (lf 8043591149838238384156) (lf 101717107957927) (lf 101717107957927)) (node (lf 134154513055892) (lf 1004423674323501094) (lf 134154513055892) (lf 134154513055892)) (node (lf 8389615675) (lf 9002902902068126203924) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 872488965) (lf 3326235) (lf 9002902914162754109482) (lf 872488965)) (node (lf 103914386137229) (lf 112163273277516) (lf 103914386137229) (lf 103914386137229)) (node (lf 1597507) (lf 7379508373079091216430) (lf 1597507) (lf 1597507)) (node (lf 1585337443753263136) (lf 6124949611188743929864) (lf 1585337443753263136) (lf 1585337443753263136))) (node (node (lf 10403029131) (lf 3359055) (lf 909828285167910968) (lf 10403029131)) (node (lf 466983) (lf 8855355968876922372112) (lf 466983) (lf 466983)) (node (lf 110514274869385) (lf 9150666026733141884986) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846250155) (lf 6936642381429482881036) (lf 16846250155) (lf 16846250155))) (node (node (lf 88520417976457) (lf 3539325) (lf 108858631192646) (lf 88520417976457)) (node (lf 133602945179827) (lf 7896044216647034552344) (lf 133602945179827) (lf 133602945179827)) (node (lf 1071978770998051014) (lf 1004410478170505224) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16712114405) (lf 1098955282677694476) (lf 16712114405) (lf 16712114405))) (node (node (lf 1253401) (lf 112161125400620) (lf 1253401) (lf 1253401)) (node (lf 66524279136309) (lf 7600977378459460927516) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804116066455) (lf 1004413779524010034) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020102025498824769596) (lf 7453250308979743342630) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 882786900221427845) (lf 3309861) (lf 7748461271151486107698) (lf 882786900221427845)) (node (lf 516119) (lf 684626311150501904) (lf 516119) (lf 516119)) (node (lf 125907840344261) (lf 7527091336166825705524) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892547) (lf 666607518621007880) (lf 1892547) (lf 1892547))) (node (node (lf 42332338626565) (lf 3440987) (lf 1098979471933505592) (lf 42332338626565)) (node (lf 58827831894059) (lf 6420169582758764707864) (lf 58827831894059) (lf 58827831894059)) (node (lf 99740291233317385788735498) (lf 8855419050058031251528) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194343) (lf 747674510937079820) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161191059) (lf 927848735286345744) (lf 1098993765584797778) (lf 14161191059)) (node (lf 7852171315) (lf 918817895189413912) (lf 7852171315) (lf 7852171315)) (node (lf 62127843418129) (lf 1004411577950584844) (lf 62127843418129) (lf 62127843418129)) (node (lf 16577781975) (lf 6936777493816350752788) (lf 16577781975) (lf 16577781975))) (node (node (lf 101715094462601) (lf 900827139535339566) (lf 101715094462601) (lf 101715094462601)) (node (lf 136901614280857) (lf 9150666010240467468316) (lf 136901614280857) (lf 136901614280857)) (node (lf 12691900403601495359512) (lf 1099000916973879352) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2023663) (lf 8117396146029278461990) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13356032135) (lf 3309875) (lf 9002893911361545863218) (lf 13356032135)) (node (lf 270365) (lf 810727101253910544) (lf 270365) (lf 270365)) (node (lf 113812943986823) (lf 9150503893848021368884) (lf 113812943986823) (lf 113812943986823)) (node (lf 2007269) (lf 765686710423339016) (lf 2007269) (lf 2007269))) (node (node (lf 702640716170477700) (lf 3178857) (lf 9002920938456868274236) (lf 702640716170477700)) (node (lf 1351112876580225036) (lf 918817891967926296) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 44535388921869) (lf 981896877275037772) (lf 44535388921869) (lf 44535388921869)) (node (lf 1657395039200673872) (lf 9002812825677532119052) (lf 1657395039200673872) (lf 1657395039200673872))) (node (node (lf 86321931657363) (lf 900827138058944536) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702322573461) (lf 819740897712635932) (lf 134702322573461) (lf 134702322573461)) (node (lf 16309248211) (lf 122605479264276) (lf 16309248211) (lf 16309248211)) (node (lf 113643749955258445950943320) (lf 828743702276407316) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10537361555) (lf 963877534721294388) (lf 10537361555) (lf 10537361555)) (node (lf 138001260109979) (lf 1116991671687872556) (lf 138001260109979) (lf 138001260109979)) (node (lf 120410684874907) (lf 1004423676336767044) (lf 120410684874907) (lf 120410684874907)) (node (lf 3219847) (lf 91266445082662) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597573) (lf 3391763) (lf 7231970447087142141994) (lf 1597573)) (node (lf 85837127663780156267462668) (lf 927851487487967304) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 103916399665309) (lf 112158508154924) (lf 103916399665309) (lf 103916399665309)) (node (lf 14832738461) (lf 122609640079442) (lf 14832738461) (lf 14832738461))) (node (node (lf 900799099506311300) (lf 3342661) (lf 7305793459875714990136) (lf 900799099506311300)) (node (lf 3691372583) (lf 7379517363785671557136) (lf 3691372583) (lf 3691372583)) (node (lf 57729259986953) (lf 9150503894947532996662) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807751488355205487820872) (lf 891787498916200456) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 13892968591) (lf 3449251) (lf 909834882774548548) (lf 13892968591)) (node (lf 32439284441139) (lf 9150395792063801491480) (lf 32439284441139) (lf 32439284441139)) (node (lf 1695823) (lf 122608163479612) (lf 1695823) (lf 1695823)) (node (lf 2007157) (lf 882782499758440460) (lf 2007157) (lf 2007157))) (node (node (lf 3691175955) (lf 918823944650850332) (lf 3691175955) (lf 3691175955)) (node (lf 135802102669479) (lf 7527091322972686172188) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106587207) (lf 1004406082405629994) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846315739) (lf 81369766690836) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 1409392645) (lf 3490077) (lf 909820590197129258) (lf 1409392645)) (node (lf 6936696433977169445004) (lf 981902379597906006) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 680003) (lf 9150404811357684154414) (lf 680003) (lf 680003)) (node (lf 876647) (lf 7231754255613330292744) (lf 876647) (lf 876647))) (node (node (lf 13624270987) (lf 3211601) (lf 909828286778523704) (lf 13624270987)) (node (lf 7046897703) (lf 8043708236831480463376) (lf 7046897703) (lf 7046897703)) (node (lf 110514207752328) (lf 8855355999663247949896) (lf 110514207752328) (lf 110514207752328)) (node (lf 16108044516) (lf 7748299120674179547148) (lf 16108044516) (lf 16108044516))) (node (node (lf 720655664502898824) (lf 3539327) (lf 111057654382666) (lf 720655664502898824)) (node (lf 6863008549520194945170) (lf 7527172385566955733016) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8781650092016033906830) (lf 1004418174752014344) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2023543) (lf 6789149498030877360148) (lf 2023543) (lf 2023543))) (node (node (lf 31337759285257) (lf 119857706909740) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825639449) (lf 9150503880653881835548) (lf 3825639449) (lf 3825639449)) (node (lf 1108007568553853078) (lf 1004423675128807474) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1007727) (lf 7231925408891845099558) (lf 1007727) (lf 1007727)))) (node (node (node (lf 2617368583) (lf 3522857) (lf 9002839868166017318962) (lf 2617368583)) (node (lf 1319063) (lf 7600743184681767469072) (lf 1319063) (lf 1319063)) (node (lf 15369609413) (lf 7527109350565335220276) (lf 15369609413) (lf 15369609413)) (node (lf 1925283) (lf 6789149491433807593480) (lf 1925283) (lf 1925283))) (node (node (lf 42334217805837) (lf 3375457) (lf 7305793462074738245692) (lf 42334217805837)) (node (lf 102816082649227) (lf 7379400274593406222360) (lf 102816082649227) (lf 102816082649227)) (node (lf 129207314784459) (lf 1080973870054113352) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040943791) (lf 7305676342096147333132) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161240211) (lf 1116999919636250640) (lf 1098999263142936668) (lf 14161240211)) (node (lf 7852204085) (lf 927825094444171288) (lf 7852204085) (lf 7852204085)) (node (lf 7583965201) (lf 122604942458892) (lf 7583965201) (lf 7583965201)) (node (lf 2039929) (lf 7748434233061047418900) (lf 2039929) (lf 2039929))) (node (node (lf 101715631349897) (lf 963877534318641198) (lf 101715631349897) (lf 101715631349897)) (node (lf 33539064487979) (lf 900815587817930796) (lf 33539064487979) (lf 33539064487979)) (node (lf 51133398278171) (lf 1004413780195098684) (lf 51133398278171) (lf 51133398278171)) (node (lf 2105473) (lf 846767994779959334) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1140924423) (lf 3424567) (lf 9002902918560800620594) (lf 1140924423)) (node (lf 10805813401) (lf 918813493921415184) (lf 10805813401) (lf 10805813401)) (node (lf 118211393151111) (lf 9150512901047276126260) (lf 118211393151111) (lf 118211393151111)) (node (lf 7047274567) (lf 6936804508817045258248) (lf 7047274567) (lf 7047274567))) (node (node (lf 918820095354028164) (lf 3375473) (lf 103361072988220) (lf 918820095354028164)) (node (lf 11142328850567594852366) (lf 1116976278525018136) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51132727140421) (lf 8855401038958056620110) (lf 51132727140421) (lf 51132727140421)) (node (lf 7852679251) (lf 828739302619283468) (lf 7852679251) (lf 7852679251))) (node (node (lf 10537312403) (lf 963859940656201752) (lf 10537312403) (lf 10537312403)) (node (lf 134702859460757) (lf 927827290380140572) (lf 134702859460757) (lf 134702859460757)) (node (lf 16443482323) (lf 122605479460884) (lf 16443482323) (lf 16443482323)) (node (lf 113643749955258445145505848) (lf 7453331363877431509012) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12550627475) (lf 98966986260532) (lf 12550627475) (lf 12550627475)) (node (lf 1126003273486450842) (lf 1080963973643681836) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9224371956933029675162) (lf 122608834707526) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3318163) (lf 990883184466690086) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597575) (lf 3293461) (lf 8117414162626811232298) (lf 1597575)) (node (lf 121506572230805) (lf 1080973869248479299) (lf 121506572230805) (lf 121506572230805)) (node (lf 516151) (lf 113258019799084) (lf 516151) (lf 516151)) (node (lf 1827023) (lf 1099000918718709842) (lf 1827023) (lf 1827023))) (node (node (lf 1138699) (lf 3293511) (lf 882806687940509752) (lf 1138699)) (node (lf 56628540137479) (lf 7896107262643771342864) (lf 56628540137479) (lf 56628540137479)) (node (lf 57730333745221) (lf 9150666024534118629430) (lf 57730333745221) (lf 57730333745221)) (node (lf 7181262891) (lf 990866690986868744) (lf 7181262891) (lf 7181262891))) (node (node (lf 10035172900632860393480) (lf 3187075) (lf 945863679793578052) (lf 10035172900632860393480)) (node (lf 32439284424723) (lf 7527091320773662916632) (lf 32439284424723) (lf 32439284424723)) (node (lf 61028197556295) (lf 14966128703) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727597867061) (lf 909804097522712588) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12282175639) (lf 1116999920441557020) (lf 12282175639) (lf 12282175639)) (node (lf 828762948696850582) (lf 9150422815860589019164) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 48934106488855) (lf 1004418177033715754) (lf 48934106488855) (lf 48934106488855)) (node (lf 16846119099) (lf 990873288056700948) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 4630683653) (lf 3440927) (lf 9002956957358282653738) (lf 4630683653)) (node (lf 8117414155484147122316) (lf 117660831416406) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1728707) (lf 900815591307804718) (lf 1728707) (lf 1728707)) (node (lf 13060808272824844976194) (lf 8117197971152999383048) (lf 13060808272824844976194) (lf 13060808272824844976194))) (node (node (lf 7453250302387237781643) (lf 3293523) (lf 990893079265935416) (lf 7453250302387237781643)) (node (lf 860169) (lf 8043744265628499492880) (lf 860169) (lf 860169)) (node (lf 50033081294923) (lf 8043708267617806041160) (lf 50033081294923) (lf 50033081294923)) (node (lf 16107995340) (lf 9002677717688710758412) (lf 16107995340) (lf 16107995340))) (node (node (lf 5570207763) (lf 734172510832263184) (lf 990907372917112912) (lf 5570207763)) (node (lf 8929061901273685835922) (lf 8855337958876459368472) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 44535523123217) (lf 1099000913752653832) (lf 44535523123217) (lf 44535523123217)) (node (lf 7986667575) (lf 9002758786880050085908) (lf 7986667575) (lf 7986667575))) (node (node (lf 84626873552489231146975240) (lf 136350381572140) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12416639157) (lf 8855364982673246896156) (lf 12416639157) (lf 12416639157)) (node (lf 5973401625) (lf 1004410481391730744) (lf 5973401625) (lf 5973401625)) (node (lf 14093889000144529899582) (lf 9002812839971183280166) (lf 14093889000144529899582) (lf 14093889000144529899582)))) (node (node (node (lf 9597689991) (lf 3326251) (lf 8117414167024857743410) (lf 9597689991)) (node (lf 1269903) (lf 702640709660016656) (lf 1269903) (lf 1269903)) (node (lf 47834058006599) (lf 7896107282434980642868) (lf 47834058006599) (lf 47834058006599)) (node (lf 8929278100447367282850) (lf 747672310840082440) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 81000834017453136196747268) (lf 3490145) (lf 882808888037507132) (lf 81000834017453136196747268)) (node (lf 1053944579064422562) (lf 8855139800492854706200) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8634058124478226456770) (lf 8855365009061525962828) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 8855513644349823500462) (lf 765688908372852748) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 15944596496403) (lf 878287699444989976) (lf 15944596496403) (lf 15944596496403)) (node (lf 64325524299797) (lf 963853891463200792) (lf 64325524299797) (lf 64325524299797)) (node (lf 50033618214931) (lf 1004393986301149204) (lf 50033618214931) (lf 50033618214931)) (node (lf 66528440295481) (lf 6936804515414115024916) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 828746454143238280) (lf 1116999921649516590) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 103916399648939) (lf 819754091852234796) (lf 103916399648939) (lf 103916399648939)) (node (lf 12765561280206010400794) (lf 122608163815484) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 8658034801) (lf 9002857875967457067046) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4899086345) (lf 3359035) (lf 945853785262669874) (lf 4899086345)) (node (lf 1319065) (lf 1080943082922672144) (lf 1319065) (lf 1319065)) (node (lf 8486430125394151096454) (lf 9150548929844295155764) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911047) (lf 828737105206640648) (lf 16040911047) (lf 16040911047))) (node (node (lf 5301739535) (lf 3482023) (lf 103361073053756) (lf 5301739535)) (node (lf 16040452267) (lf 6862972505321892069400) (lf 16040452267) (lf 16040452267)) (node (lf 100344237589254090412032012) (lf 1080977168588996686) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8255332403) (lf 828739304229896204) (lf 8255332403) (lf 8255332403))) (node (node (lf 10537345173) (lf 1116999920173121560) (lf 10537345173) (lf 10537345173)) (node (lf 1098979476296319124) (lf 1116978477548273692) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16443400341) (lf 1004403883113906214) (lf 16443400341) (lf 16443400341)) (node (lf 140754200477940) (lf 8117414150532183326740) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 14698373275) (lf 963877534855512118) (lf 14698373275) (lf 14698373275)) (node (lf 33539064504365) (lf 1080966172666970156) (lf 33539064504365) (lf 33539064504365)) (node (lf 6241869901) (lf 122608834904134) (lf 6241869901) (lf 6241869901)) (node (lf 3260681) (lf 7748434245155675324458) (lf 3260681) (lf 3260681)))))))
set_option maxRecDepth 524288 in
private def p40282 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f6c3d55227834216d2454c4350d3e22a4911522584aa09740ed522381560b5244ac8d51129488612a825d03c1487e8d78168903f235440f521d8cde1cd290dc8971043222441052198c9619343d052178c8619143d051798d0e45e290ac7e322e71b1c8b95213924e24a447c52118d8e1baa907c7e30aae18ba906d189108d482e37c813d02d20c944358818a41310ec30f861d0905481e0dc8168a40b02ac169486b923e21aa901c27d03c7043409b41df83be095c0f1520182b215ca1c5c41f07151fc63f8888ea3ff00d422351fd887601a408b848285530a0c03783030551138605984e0a3f707d40f884e0a3f3187435f802b03de09a28fbc5570a822aa28fac93310c547ce46c8833925220ca8f8c27f23df06840f051c38e7a470a8f6c7e30d8a149c37691eba31a22ba07cc6a90dbd03d607a801101f147a614182a8a3cf02cc2715179850645e28f2c24b0245478e0f485e2a3bb1b1c37651d98d8e0a5c17c45338c3e045c29951d7816613928e9c7970ade17da8e8c6a50d71237e47088dea387107c14b86c705f209341c651c1833e09fc1e281e0a18b1e4c0f583da91471e7436687d490b3186c3cf87d4903b013422d42418e26056419d423f847e095412047fd86a204f40b547f78cfa017423447f192421ff2094c12921991fb644684488f13146485e47858ab61622330c11b062518f63c487c30f0917464618933104504a60948443857e39ea094d1d30cde433c40e86f920a21bdc862863d0c7604a404f80210022198432386451b92110442c90cb2382472c221888d112a1fb43fb88a3109e1fc477d80b3015e02b405890b3201e13342e891d90ae6164c8ef9091045e0dac8cb81a123ad21660948859216602cc77d87f1a17a13e43f8485990b2224627590bc90b304a442c8efb0162403c33790cf103a1bdc86280110cc2472c8e288950fee213c2bc8f6b007e144c8ef9091046a04c407c485989e61fc240ec1290ce2427c4488859201e02c405e881ca38313f427891d090b322442748671213e4764094809f0042004433790cf0cc2192432291c321220b9c8ef88470fda21648ee8efb016604c485980f909e21a7c86582d504620f541eb838323814776448867123ba427a8e1d1c31df6477627c90bca38713a400880b3026242cc07c84f1046a432a448c671213e10c48ec8129013e0064008866f219e198432386411b92472c8e2888d112a1fb43fb88a311ca213c3f88efb016602bc05680b12166403c8ef869f212218fc26585170cee42a424181310126068421282688fe3198433790cf025219c484f91cb238a22543fb884f11221fc440291d90032478c85991dd111a1fb442c809f0032192432082e90d3e0acc16991c31f99478e04f80210022372405e80bb016e403c17480df236e0a4c1018f6b068246fc0c751d783a209a28e2c4310885470e17882a8825319bc86791d7238604a48e951c38c92191c1b0834f1ed64144022814d005504a6094884f0fee225402084310cc24714224481d9df613cc8594129825213a402091d70cc20a4c8e1900f05d23bec3f9c043026203ca094c0410862475c33790cf0252010c0228efb1ed646f444a87f7109e46dc17491dc825301048eb866f219e198432486470056112c44988950fe61fdc40e884f025247768e1900e825301048ee81391b92477c84882e91df604a40988f6b01de0d848f0c20302d5477614991b7069e47747b551df86ba0b9c14951dd829a4142225c4310895476e13b81dc825304bc1178149025203ba8ecc6710082427a097c22b025e03ba8ebc06323ab0acc7e651d38ce2427a8e3d1c710b1470e32486410566470a8e8d0b301663bea8e7c7f312121c9a8e6c75303560e8a8e5d1c52199472645191c7923e22328e2c49b2179470e7e682fb0551470619e9050a37f07440e58268a37b19a401f844aa3771c443cf833ca37304fc0b551b78cd60d8414951b58ea606ac2da51b384de094c316883b1266235a8d8c16b235f21348d6c8f5103946ae12988cd125220f28d4c8a3123e200a8d3c04b08b546960ca873b2347071c3bb91a19056238448d519f8eee21d44998912813b02c4077409b813a003c04d519b887a466a8cec14904d207340c7519b8d6202f4271519981620bec1705197831e00840a4813301dd05260a5814904d114ce36e8532a32b187c36e8536a32701b4015516d850e0dbc8b651918c3e14ca44fc8d5113d463e3df86ed1262463649988f6a317247c45148998fda22628c4c91f10b1461e44d88a491e3068413448bd8fe622f23f7c7ef11e1226e3f7889a9153132c42e886d8fee22a242dc86d121e216a8c2c2730a9a01ec3179183824e460646e881191fe204235fc1a5035200aa35dc6bf0c861aea8bfc1a7034600aa8bec19d033600aa8bdc0fd0249140606a8500a2f301bc15551778c361344299425184a2092c3c783dd0f5a45d643f8933124945ce46e87fb8ff623f4375517186ce053419d516f81a2047a8b6c14d0e120cea8b5c25704ba08f28b4cb4d0b7e33a28b3c1f103ea13928b2c25904be08f28b1c48b0946127c74b5161894a437a8afd16122c6457a773cee7069e3c428b1c3570686418a8b0c35322c1457e8af916186ba0d2482b515fa08a0d3c84a515d8aae2a6a8adc54d154511162188444a2b300cc01e80391c59) (ReplayFast.packedGroup 6 0x4ab431752e184960f7296fd2b3012d4b763c787aca5b71b1437652d98c5e4b5e46f8900a5ab205409252d3915e202a968c6cb05f14b3e09292cd902a1bb2965c8bd11254b263c685e0a58f144c07a52c584c60782961c8eb11b14b0690792bfa302049295ec78d0f59470e36892832386464295dc19503854ae60fa8c82a56f1fe446b52b5816a02f48c852b380be0184134526183ea03ac93081370472041c0848189256305dc01552af8fba18b4956c8d9251323ac3d652738fea20fa930c1f5089a04c4043808d047214540bb84d90055495e22684baa49b07a4924c6111905460e2ab9183241d48fe12988e69207048c3758815902a240a908c6d10a69481e00c8092a40b19a494a51ff8af246d28f6c2772541478e072802aa3bf11ac2db51c3990612f48dbc78d23c5469607f8124a3331f748cbc60d0c5945be0ac8713067924de14392488fdb19a43f649358092465a499c283249924c61d991c2925317148d2492785064a22491c28324ad00c6018920692431f6c908491f8a8247b248bc26d22dd244630d9272915302ac454490f85064982484c421247d23fe21891fe91fb1a7c90248f5807a46da470c66b23bd04be021812e8ffb00fc3fe48d58e8a1dfa468c28523310bde21082f6899f10d4267446588661192234c43308d10e3620f838c85f3108417c42f388420bca265c43509950e2620f838887b310741ec42f588420bd2223c431088d222e01f84448acb10dc2b244678866119a2b0c4370ac1158e21b8562905f222c41748879116221a43ec88b10f9215e4458856905b222c416481591162052129c8e104a520de4708836916b238445a488991c22342409c8e1102520ae470882a83db22240f6400d91120032428c88910a120264448808900322244004871911221c23fac8d50fe9201e46a8806917f235445f48ed91fe23f2459c8ff1165228647f88a090cf23fc433486191fe2182462c9171189051e494814691d724a449348cd92522332456c929115921ce494887291cb24cc47247f992661fe2465c9331195230e49988c2915f24cc457487f926621fa43ac93310e91d0647a874091d323d448448c991ea2322402c90f100922de49088b69087247c42147eb923e1faa45cc91f11711efe49b87be91cf24d43df48e592621efa3cac9230f291d0648887408c7f23a431f484591ce18fa421c8e50c7d2106476863e907f23ac31f42539086094a41dc84104a520be4228252902f20fc12947f99076094a0f6c82f03d9051e40b8146801b1fe400647f58fea00323f5c7eb00190f6e20e83da87bb10741ee44c9886a1322266c4350999159e21b8566a51f0a1494752478506491a913c61d244d483e13a920ea4471a7c91151fb887a47ea270c43d09c148063899200a3af10f48eb51bd886246f28ddc2872375431620e90c4a3cf10f48f347f788661fda40ec4391039469e21c91a6a3a7186c8e945378c3e14da16ec28505b90b8614282e085bf0a1416f445b8872116a2f9c61b0be5139e21e84e689bf10f426f5171850e45c2298c61f0a6114be30f852e8a6b187c29a42ab85060aaa153c283054d0ab614182ac85c70a141714337850e0cda19dc287067515ce21f8572854b0a0c1524481887612022dcc61d0b7116de30e85b68b6b18742da433f850e0cfa19cc28706710cf6143833c85cb0a1417244838876120a23fc43b08fd11ee21d847a88fb10ec23e44e3887a138a272c43d09c916c630e85b08b6718742d952838da245da2fdc61b0bf517de30d85f68beb186c2fa45f98c3617e28b3c43d22cd49f621d9282a4ab0f2493e523b850a48ea32ec65d24a946d630e91b484830a1c12052ab8a1a1af2954c8d70c5d4a9e0e192a591b6209e48b8826a54706440cf81a118a631fc39f838ca54305fc0ed42a98d0e0aa241ec83d04a54a7e09f925ca53b193439a4855922e2152463c8e1118d21de48b8876a537019c13452998c2e31ba949d2930e494a5e01f92958e4a1124949c89512154a4609e925ca51f0bf405a82e0a51b03548c2528b903e242a944c067250247a2943c6850f014a16031806f096d4a0e037868709054a06089810f005511262188448a4ff193c00f91e8a4fb1d2493dc19f074547de2a591f6a4f3150460e52778342496293ac1e7042549ce0fe810704d149c613788e3042620e64458838a4df09f40ec526d8d9e1b3432f526b833e0e7a934c1ef0055499e46d8915922e2452726d2671c9a083c1088e2c9c9b39341058e3ea4cf392471a820d1d0d49960319263808a024a930c2fb05bd497e5708b33080a2bda92ec431007e05a490d8448a4b710fc21c858ea4b318743a784710b6d495e30e9179248e1d3c2db52558c9e007c155525384aa09740ec485f9112217a928c25b04ca0762927c017003e024a926d245248d492e00d8092a4930cfc01582d703f60fe2923c0630555491634286810fa9490e13e81e0a4830e940cf81a70131463607e841f0d8e1f8c2ab91d90dda218e8c68862a47f03f417c523d83e608f291dc6b1017a0b8a91cc7d90e3e1eaa168c0a305a148de36d86d70cbd173e2cb85cea46b028c16a523395362e840688c00a46348c48918497221d48c6251848d225d48be5e28c2301a22b0a916d22d037a06e4756522d9df606dc75c4e659cca3d0c0dc900ea4571f243e08786a453)) (q (ReplayFast.packedGroup 6 0x460c643830d186a03f45f7841101a209b409385530a9a3194637924d2306321c40687e917de1044068830d186a10b471a807b162e0f1462982971d8e4c268bc84b8a307155c093c1270622460c98480eb0d754c266448127230609e41888c87061630d4490890111be1f6c21092b90c5e091c1399371162e314c1e2817f25d7067c0ee529985c20b743589322a30732245c8826f17224d4409388dd11da0c2c61a892125d545ce2df81950c62169446288da9cbb11bc29a46efa2fa45fc1e945019d420acc72e41278a0203048c1827b19122fbc549880d13ea27cc13a87dd024e321c1868c3501fa4da409185fd0c121804405881118de320c45788dd01da039430d81f5268a08ec63b81770d96149c9b3802b08ba31949599202824f32243ee8a9304ea1404060918322e630d40938c650dde1824300930918dd1bbe13a86ef0c5d1406644918304f62fbc549880d04ea1f7495c862f11ae236446e91f511d620442808c870fd20c342168c3501fa4da4092807b162e0f14629829712120bcc3db82eb0f5914063ee8a9304ea460c13d92b90c5e237447688d9115a2fbc40691730dd630d43db86c5255a31dc203853318b212f491e85012531460e9bd8c888ddf460c46e82bf0ddd4dee5f78a9317220344136937b190e0c3461a80fd26fb048c40888dd26a14dee5f78a9325ef104497b5379919a23629bbc0ff02454dd699b844892071b1407f8902a6e7230c46b8630a3f3039c8fc43dd83ce0f729b8c6c723b2218c375536f83de07c401543dd88120f7240ac1f50479049e349807f0dd22054093536d84d20e6c184536b902220ea9b4c27501fa048c40888dd0c5e1f74644536781fe09d4406862f0c6217f42e48b1704ee05fc11f823b018207cc0918c5910160b1c8fa9360a6cb09dc0bf9225046d4d660f7817704754d4e31892a5039145ce3f1827522e618c4907935901824d4a9b1c74b0fa91c3638687d4a6c31b2c17b535f84f648f29aec8df0c614d6e3ce83f8a6b320342fe916b2572180412a827719062c5c2df8c7f26af15a42fb93558f9216d295cc80d0bfa180495c823ca6a703f43638902a64f102499353518c1a1f74317534f91ba23b440888d723ea03f436391dd12120ae4092534d8f960fe29a5c1e707bb1e3c1ee53498d4e0b7a478c61d11e14d1e0bd816f00554d1694184d1022a04442fa857100554d0e46285a8a68301f4092530f83ea4c3a99fd2e50dd54cf613a807d0b924cee31892a5038d4ce6076818904714ab63f192ad241d4cde4288896a66b46043185333a3ea202a998c793097e178a997d17f07494cb60828526a5ef183497b532b8f3e17ea97bc26f0aae034490792f711ba092c4088122a6531cfc0cc85a8a64f1e3c30687dd25594bce36292f2a64b0124078532383fe17e298fc7ad25d320e449752a380e6480e22684b2a3cb07ac2f1504384b2098c0ed5011833e0e92406cc8924060ff44069011082a2fbc62c878f08460c441868a93186a09d416392e918de4a8c80582bd207940464068c8924062e4418891e5152520369018c8913ea27cc98f8a930a9a154c2a18c6f18ca31dc3688423061a203420a90110bfa180464181f509a217e48e9852f0f361ad4236865ea0232fbc61a8c59058e153463786172546404415e9042a643018c8f452a38d660b7a406d31f1526480c1868c3501fa2fbc21284230a8631dc2a68c6f04ea32241fe8b91083618340689321254601cc48b880d106608540f281e919061e7c98752a381a24a8c73e82bd1d4d4a8e61a842125454c869018bef263e2a4c5c880d1191218341868c3501fa1534637827507fa4c84926c07324994c869018bef263e2a4c5c880d1191218341868c3501fa108421284230a9a31bc13a83fd2642493648b880d1066493410a532199122e443068275254701ec15d82b1162e077c0f0815d2546086441b887aa5d31f7430492e2a3cb09d43ee83fd0c1a18bc46c88dd1066204497491e504294c7e1889202a63b06540e3531b83ea17e298cc68709014c5e12f8136a62b07a430393138f1a178a988c88912594c3e26885f8a61b1a4c37452f784de4bda981c27702fe08e2930c4d5017d480e64386bb1912480c1fe841517de31643c79261260630d49868c650d261ba448088f7102621fc1858a9304ea01fc092812704960ba41ee530d8fb60c2c54992fb0c024c26641844d261231dc985c4d10a654c2613a80ff0d8a1bac4808813116a0494293807308ba12ca97dc7db25f6483a981c78f12421b1c16392e191ee47d443f92e105ed498613d87db13ea27cc2a8855718ca2a4c1858c350d8e0b1c12885fd0c02498464142518f1e1eb4128892523ea0bda901cc8719121f6c1fe8b912406183413792fb0c5d480e64392030aa23192901cc870d7632243ed841b0aae15045498c77021a2e441fe89f513e6480c58b93012606320c983c4d1260b07fc3cf85f8a4070244901842301d2038c8be9242a6072e441fe9249a4924c06137860d03d21e343d6892d11be222431685e30b7e12f463f92ff88d614c297ec7cf0b6d1bbe47686e98dde1ecc37452fb91b2237447588ed0f5a1edc37552f98a660c4a97bd20f25eb47cc10a52f381fe1492978d2e50dd94bbe05980f6a5db08548f9862ea5d70c4464352e981a22fba973c83310494b9696b8630a5c7) (q (ReplayFast.packedGroup 6 0xd44a22544d88d2512e2b288bd1139512656185bf14b9511e0828252a88b1be4a1e54438d4a475aa20d375052550fe0328480a43f487c149543d8eca1c92a1dc1590e260cfaa1cc04708b550de42580dca86b144422d40038006001416a885b064d50ce0b4928b0e4950c605180de90972014425542f8eca049aa16c701028a1592a15c1bb02d150a61498725284f23a442654258df21c92a11c3cf284306140ee541f80c60a929fec5c527f9507620e878f11c92a76a0e85570a822a72a0ecaa30a86330262acb8918ce102462a470d8e221c321c4c73d062e0ebc1c4541b9ece0d8486154198ce6469aa0bc1a103b54d9e300878d0fba09bc9a8840f26cd5056075827904791fc63f88444a32709a40a99192a82707fc3cf85f6a6d31f749b4541184e601f42a99352a81f041c084802aa81b022c042802aa817079c3c783daa8131f74300862ea6ef09d42a19376a80f19c435b540584ea154c31854038e7e06641c6540188220b1c9a553ff8c1a08529fec1950e76169a9fdc87711011fb642187eca7f30c5438b8380a7ef150457853f58cda1122643c409190d1b963dd86e4a7e721f447153f1a2fe00ac19683a2a7674ecc2a8854119854fbe2a8853b177d4fb62a08ba8a7d7171c2e585bd0b622cea97ad2f50c594f361da93cca7d30ed40c9873d07194f569e893d4a7cf17242e38ae0a7cb083c1088eb8a7c74f84613860317014f86300860d16f54b6e34892daa7bf4f7c9f085bd19a2180466c53e1974a183466653df8b8e16ec68186011a114f462e493d0a7bb06ac2dc533b84e64cea9edc60115c54f663c692e2a7af09cc0e353d5a7a6332c2e58b3aa7a716f42df8b40a7a3171c2dd8b5ca79f1cec3b953cd83264ef29e5c1ef046d4f262e5916882a7055c0a98268a78f2da42de8b5e979b182430585ff17994f162b485b0a787062c11b53c1847a48f40f882e2a77f49ec0cf836b03b94ef63f082730b964cea9ddc1f3082e08da55dc54d0a722aea72ec1150da239729dcc1f307f14ede0fa84d70bf12b1667d854315894a8613b91e325414ed630b9339271200aa9d9ccd50a7633f258bc2e10daa2c5a564d3b31592150c67e53b38aae150455d53b18dba4ebe08b8534a7534ea461453ad83e249860889260a5a7066496953ab816247929d4c5571501479635382e08f271e4c8f253a7a74e2aec29d8aa4a74f154c2a18cc2a57314e42a6854715394a6695c81ff25320fe23fdc60f0fb609bc2a593510ff64b8a9d2c0d304da15349be53a381fe09b42a1937c8247460409149038fc609d448153a183321cfc129887b07154e7e0b9818300554dae9b58122a73b09d4092880b10221fe446e81b10c614e6e02180eea73315a42da52b78b7e065495b8630a72f15c42c5539584c60e9a9c9c16304d6084a9c8c35906a20e2a8b2d16504254e3e3068609176d4e3619e91bb0e2617da9c5c045012922ce45988dca71307bc0bb8238a70f0c5c8625385862e0f6a9c1c14d066d4e0643f90c4a6ff06ac2db537b834216da9b4c62d26cf4b0c3d54251858e0942971c7dd25c54d0e19b831720bd4c8e21f843d0be94c7e384921ca60307cc11d51e38c2e09740ce819b26064ce48f152fb849a0492969c73f07154ae626c81fd0bf14ac600d818e91634d0c458526983f209a2926c19f03b201cc0925249a5a604928e1c5f904be46428c1d2e90429459641b888499130a544844c8783ce1e3c98f821498df155c97d47fb91ba1edc3fd4c59809203ba5f7c1a123bd2a4e12f85f893eb15a48da49f390aa0b0a48bc03b088e203606e86ef9012225a093cc87249a245c644827b024e245c8e18c870a8631dc30f854d18de20344fa89f3152631640f9923d047603b407287e9061a10b43778269022a00ac0a683f707e61e741704a939526101c5f74a9395260c446434c65847e459411e9301026d2a4e644891704f6049c48b91c3190e2a4c2a68c6f23060394076854318ee1b442a98c65101a27d44f987e9085a1bbc924825f022a4ac411d52498c3e14d4134846f24d1460e6438127122e470c2a18c770da2154c632880d13ea27cc11f9165047a4ae4786853503de07c408e846f005601147434c87990e460c549924918ee245c13c91c3024e20344fa89f30a9615446378c6501d6078c11f823d26030114043936ea493150409351c3a3864924926c3111525470e8e18c6f024e152c6435249824e470c2a68c6ea387185c48b4c83808a4acc0154c53a566024a61ad2c30c592e462ad858a962f1ac48c84917922e2e4458b8c89024e20341888c870a9631bc5f7854118ee04343068411186a04c42858e87232214c415882a91fb530d61888c87024e152c2898c6e962f322448b880d0622321c093855118ca0a042a08c7703c6152c637810d01222c5c5f787e3061630d43638b910c1a314c2088f0d26020ba46418251260e3162629c7dd05022e44093854b0aa215046378c6518ee04340f1809117de2c5c2089248922f2a4c5c89183190e20341868c3501fa32245f7841118a603d409385430c1a31dc963924d122e3a1c4058043119603bc08891c2a49b203463fc2bf2205314e8c18c8704da049c629825904fe2c5c2a985430a9a1f743068c6518ee31bc36891c30a6a232c23588d718fe16fc3164c53901a2fbc068841118a618347864c538bfa) (ReplayFast.packedGroup 6 0x15e0818b5b0a1a040c5ad861709d24f1c2fe8ac11a3e1f1c3e88df100ae38ac917877f0cd21e34a6987dd0b7a16ec570897f238a07a4137889311d233d4392840f28a2386c2c7859b0b320574109883111961fe447285230bc5514630e861b240215e46dc83511aed33d630e861b0aba1be470d92011b71015e6f8810316b613a49e38ac10e2e16142bb8d771c3600fc09f85970b3637fc67a87af1116223444b882102d2103c02b47af8c3a187c24284a108fa019469e405782062d6c02b85091c11015e13793c70fba187c30e927d1b2204fc6f8803f08622d6c2fe8d1f28a2356c05282050fd6015c3fc89250f5d5146a63810299eb00fc0b285bb235a224c445410396b62b0430d86190406040c71194510b7616042c285771be235dc70d803f111604fc67a41039c46186c5ad861904062b04a598e09020616042c285771be235dc70d803f027e05948d688930cda16ec22454d38c3e534a081cac10f8e1f4430f94d48203040408187eaa9ab1dfc91784bf29a716f45aa522f8c362b043e387d11c461dfc91754518f8e1f44711877f28a14f1e3e3861d0fa22be471193c705121dfc3988b18a9a3388ca67c6211c252d6e5ad8e12a997187430d94b8a7a30ac469e528b89fa112a917c5bd16c1339e09e86f90cd600f40b4928b0e4d2f1e30d8add04b609840c58b63883208ea56ecadd0c0618345b14ac18c3a186c5e38b591582389c3008b5e958348bc6f88ce709d218745e38ac11b9a1f1c3e88e230f0e4f445ae87691c5616142bb8d771c3600fc09f888b112e20841aa8168a45f2f1c5608dcd0f8e18743e885811c561e04711876916b92f1e560826504b62f1c0bf81dc978f2f1c30d922f0c31530ea598e08a45f2f1c5608dcd04ca1f1c30e825b0fa214346f894c31ab6142470494cb1c4607743c38585245e1da471554cb9c26099c30e825b0c3e04dc048808508fa37fc28c848719794d860829360a987144c5e3c26504b62b040ee8e2702fe530c30e861b178d531613792d70c5d2f1e6828603178d530e30e861b0c0218345e14cf5a4360592560cce71c2653145604b5ba986389a560cd5b1582384c673861d16b6388c3108e270c2e33d453d828907962a3267ac61d0c3e150c60c80d117752b061888ac099cf2d6c6738cf50c3a187c66d8e130a7652cc65a8e090122146469e8dff056249f46c84cf584ca187412d861b0c3e52cc70494cb19ea17fc71394cd1be2384c2a38cbd0b0602440ed54cd89d6384a673ce13156b187430f8ce7155614e455a4ce78c3a187c2a1854d19b52b065608ce70c3a187c70985410a96336a673c61d0c3e33dc67394cb8a72384aa64c7e30aae483c96bd2d70dd92b065ad82670c3a096c30f8e13298e532c67b853b0a863324a648ac0a997099c30e825b0c3e15042ab8551197a2ad4a64c091026d531e70994c5a986144c71354c38c42388a5adc61d0c3e2d44a618b5b0a82384aa61c61d0c3e2d44709854306222962a60c5c71c4634e42548e0e9a9f11046a78d5b0c3a187c15e8d4905660afc6a18d232977018c93e804503aa52be25880989aab053c2b94d4f9aae356ca5786650f8e1f446a0803f0892225c449882110a223a46a78d5d0efe1d9415e8d491aaa0d840934d55a88a351c3b28d5506820d94394816b1a96104447a4d4f9a82356c3e387d129761d5c3c3803f295e1994224888f0fde19bc44b88510c3a187c2118d4b05660d6c6a192cb24fa0b9c6a78d450cee1a9ca5ec6970dc21adaa5dcd41007e52bc3328449112e214441094bb057a3524a6094bd024d53066aa803f0f9a09841a0837306d205ac6a583f725961044a5fc405196152ee6a0803f295e19946ab8449112e20846aa94bf068252eaa5fcd571a823554a5d94bda43a1c241a68d46a977172c0b44d558c3a186c09c813f027a35546a387130ae552e621f9200a96f0e1419254b59a9e49f46a154b38c36187ca58c6a509bd52be30e861f090a128c2458d231a9e52b6032847ca9571f743d753ef8f3e07fc1fc46ff8dfe1e3c19353ed8b9618243b992670c594c660379318a7b74fbc9f68ba295bb4f6c56e54a98fca1e1a98bc255262d51262e59448a94f198ca1e54a587aa0b8aa37c0a509ea51ba722c34f06c23912a51c63b0acd46c617691b0a943504c27348bf917e21baa4fc565001211a2a4ec35d05da0a4aa4dc6a70d79526635386b8a92f0bec8f251b186b6082c8d88292a92b1a9427154938eca1a5aa48c6b109c9523e1ef833ca91b19dc24b805508cd522e1c782aaa9130e3c19d5487904205a2a42c0bb017a0fe29eec75327b9520e23d848300ca12ea965c041052538de01c80331c6d0a76965844a85370a6c14e9272a90305143808566a8ff511c473547d8cde142ca3dc6a50d79210619388711081029e0538057001951e644a91bca8ef004c01080f2a8eb006407954738c8a194c35e54718ece1c92a21c50b288551be2e984cca8db02ac34f8519099551ae28c80a50995461e8c384ca913f04fc0b442e58ca60b9241fc89f107d51a68c482d4a8cf190432586b8a8cb1904a31c64b0d79518637086baa3cf1a948f3545f8e621e02a2ec6530e69516e19c83370c9a006c156545981460372a2bc6b1017a0b92a2ad45127922d1aa29c69f099551462ca85bd22d14d769ae887aa89f12e440e54458cc6)))) (q (q (ReplayFast.packedGroup 6 0x6c46ad803b014e015c2bf85851c36389c7118dff0f5e111444688971172202406f800b1a3f16fc2b14b5b8cda4b2a443c0a728c6389c71180570b0a35dc0dd8dcd0362356c5ad820b110d2d6e05394631c4e16146bb85771c3604fc4678df10362356c01d8d1f16b613cc222889710122084052816b01be036c08d8d3d0682029c2bb8e1b0b0a35dc09f88cf1be206c46ad803b0cda46c41a682e91bbe36e46d28709291d34f60538e2300ae16146bb81b91a7a06bc925c0132495518e4678df10362356c01d8d1f16b613cc22288971042029c30e861b0ba6386c21f92010afe36e46bb813d041a0d340b54e2b8d4a139a5adcb5b1c11347e46794d11be106c60d88e228bbb150466441b1919e37c430d861f299e389ca61861709c23824a6694cf1c4e530c30b94630c3e186c2708e09119e37c405385851aee00fc2bb8e1b00ae347c30e8e2b19ca33ac66d888d0bba06c2a31d4cf1c4e015c05385851aee06e469e88cf0aee518aa61d4cf1c4e4f4630d93c98a261862715c8cf1be21ebc709c041088937fe4678df109d213c4a6148cf814e388c2c094d6900b017433e846683631e343ee85bf04e622e421b813f0362159408086fb105e238c3df851b28111bfe6c8804527a1029e37f8df1014e13a4a5994cd1c111bfe70980a709d21bfc6ad84ef29851bfe05384e900ae1f1c30e87d10c36187c2708e0909da389c2ba86ff1c461dfca6d8e1b1a7a12fc2308dff0b2e206a053ce23100a029c6f880570f8e1f443bf85112791201671580a71be2356c4678e230fa21f1c3bf94db100a382402b8505279306bc30e93c8900b11846ff8057100a389c2ba8e1b0b2e537c28c8e12a9bf187430f881b8b9633e2402c0a508c237fc21980470872015c0d7861d0c36174c70d92010afa36e46bb8351027a00dc106816b1032206c3f5880500a2036c08d8092977b186c30f85190ba62ef2467c7c70fa2388c3bf8d3d1ab6015c0d782670c3a096c7098137023a512237fc0570b06388c0dc8d76814f010471586690896224c47480a70dee1bfc46783610e49233e71580a7119e1bfaa6ec2730fc218b4a28d2670eed4d2e28494b2919f015c37b86690896223445c813f28a2159237fc6ff00ae172c71146ff9c56029c37b94db0cd2112c44988e9112e202439187250dfe389c9a5878d1c56015c1ab8dcd119e384c13581e9081e084c7118837125a189c3d6534b80ae06bc3e3861d0fa2388c3bf9168919f144c2848d5b1c12029406f840d110f108c6ef46ff8c36187c2e986071c124f1ca59850b0d4a139c6d28d5b013e0ba406f40a7a9b638ac334844b112623a4446886b112e015c68f861d0c36386c21f92011b721be40538d770af2388c71386ff0ffb180439146ff8b96015a053c6f9104219a421883510ffa04f4393872504d607a437f8327064a181c2f084090326233c4698877110e20bc9f480a72695536e02b87c70c3a1f4430d8e230efe172c2df8d02a8a3171471152a78b7e388a8e7c19504e616fc3ee92a70c592e461de89289583019490444618c3a187ca28405780ae2b04132825b08c2356c5c8866f239e37c428891a70af6161c70d8e2303b6165ca6e51cfa39e53463d78e22a39f388c2208b9108c2356c5ad8e0900ae2b04132861d04b6186c8e78d7703b600fca31843f240215dc6dc8e27027a13c4445889710420d340b454638cde386c2c585970a2637fc03294632411473e5c88b5b1c12015c56082650c3a1f4430f85850afe389c70d84f10ba6165c0208dff088a49f44468d91117252046dc916d074a07549e84b9188c2356c30d94d11c4e144c5c882310c3146f68e78892972338aca688e27172237c4334861d0c3635dc1b091bd087e48046dc8e23027a49743d7c7af091237fa8ded4d11c4e163c5c8c5830aea537c70d4ac5a9961622230cac529b637c401d8b5b1c1246f471384f5014a10d4560861d0c362e4470d843f240215fc6dc8d771c4604f41068165103246b43f58893088a1ebc2308dfe9723015c8de94db1be200ec5ad8e091c4e13d456082650c3a1f4430f85d31722061471185971bfe49f43d78445111a22e4a408db922da1c241d283c92439536e02b8ac104ca187412d861f0af6161c70d8e2303b6165c6ff945180ca12bc23e51bda37a16046f851bda37a0d042c2866f00ae2b04132825b0aee386c71181dd03b6165c6ff8065241219341e88734a37b16146bb803729b62b042bb8e1b1c4604fc2cb81691bfe46b43d7889308892b16a688ac51c4d31de279844a958b46f47158b5b1c12029402b8ac10f8e1f4430d861f030a160c2bc8df11c36388c3bf84f3007619a42cb844b1bfe22343d78c770abe16f466884bb01222b147094c778c3e187456085971bfe49f46c888b90dee2d6c704843500ae159c3f5805100a6482469e867503aa210c6e684c50ed20d5c63b51bd9c56187430d8d77006e536ca70843f240215d4a288db91be204f4a4391bca9c338ac6bb94db006e386c09f94df1be246f444b882106c205a2a6fc0571582099412d850d0ce2388c0ed8597287253762578dfea9b72d6c70484ef1c25536622593372595535ea678e26a9ab194c2b95487a90e225aa63c3d508354f1e30d861f245f02f435884e699eb1c2419e4b5ba96614245ad45238a42147c91f405780ae388a081c01901dd) (q (ReplayFast.packedGroup 6 0x385c2e98ced19f61134668853b1c1d08263c280570c46217c27a857d0016187430d8ddf1be21d943b08e170ba635541048aad19ca2d243184aad8c36187c66e8519155a37ea5a4c61b04120ea446d88271c124aec5a44e0983aa37fe15f8d38841308241398bb302fe2d22556c0c104ce096c30d84611a72383c09b811d155935562e980c104ce096c30d861f089a37fc65f8d551bf6118469c8e0f026e04745504dff801653042308dfb0922383a6f8ce251c3e174c30e861b0b7a171c663844d19c9377e6ef87670eca37226efce250eda373a6adc61d0c36334466593d30c0605fc5d54d198c3a187c33c86771b0e49f46fa4bc18c7618dca4f455f8abe118c3f548a78a8603fc13a93350249189630e861f0cf219dc6c1927d1bc5188e3c2805700161f1c3e8877f114e3794311862516c30acc6c146259be637b43b28663086a187430d861f24fa378c33b86250ba637ac21f92011a7a36ac5e086f5108624141a787248c4b099430e87d10c36340c52185890b7e480469e8b610c9a07541d192468bb7187430d861f0bb5188e0058df31bda1d9468c87d10f8e1dfc30e861b0c3e34bc25582b91b0649f46f184b70bb7330c6688ccb0a42147c31286230bb617642cf859d247d229e3e880570f8e1dfc3c2800b0cca00ec945888d1132356c45387670eca3724159800b0c3a187c6c6927d096235dc6c68e051b7234e4a468d558a32383a453c03b0cca4a2c44787ef1aaa229a6bbc61d0c3e363493e8dfa9ab7002c6ad86790cee347a6adc00b1c4a127c01d86652516223444787ef11321f443e3877f114e1db46e785891a7a19346ad845d1aee364c2588db91b9b0afc69f4db9808a07546d2c063013135de2de87f69ab7187430f94831c01355633286390cf219dc68f85890076187430d861f087e4804945889311d21c946aa927d069e36b26aac34f1af9347e30e861f1b2649f470048a789fa00ec33284310182186c4538e0b1c4a4a2c446918b1a3e210c5e0851519d92f0630e861f098a33e430185bf178205fca694d3d8c3a186c6aa4d1f8c3a186c31d86f528de355470f48a780761994945889311d2229c2c448cf829a0cf2453c6650c3a186c21f9201029e15cc37a86530c8a1c941a78db5093e52f23c2c0570016187430d8e071c52198c45388cf1bde1e1470c843f240236dc71086f9093e1d9468bc34f25291e1670380570f0a233e0058e290f8e1f442be8e190efe38843b288cf09561254613cd3b08c237f2467c61d0c3e22ac2cb8dfd24fa11846c782b91a7522ae30e861b0c3e340c6658cf9089a12fc67448a78f5e0004002803b005e37bc69d857d08c238647108dfd0dee165c24a944c8f5f187430f86790cee363c93e8dfc83631a9c35b40578182002c12d826100ae35d46b6823909ea02940d888a7115615ec6b4866500764a2c44688971012037c10887af1acd22ae6ba80c104b6098411c8d710ba6186c9f08c26914f029427a8341114e22e43338039110e213c403889501be112c1088d691ace15ec1b68d7110e6358a453c341108e221e3338039052506c602b8d6d0016221c0d8837310e30af46b241b19aea030412d82610472002c44384f508360f540d88d7110e2358c1ef82e91ac121c62e981450e0252044608871064e0d0c2118d64910f0bb46b348738ba652023d7c8b9231613d420d81b11ae2174ca3794810d3e358c1ef8d60836319bc3e6861d04c2186c21f92010af61c1c1fd8d691ae6487414286a70cca00ec225849f0eae197c35b888f0cea1b84053c7ef0d2d015e00585870afe015c0d880a3014e388470c8e071bde10dc34f8665007613cc225888d112e462445c87af0dfe36dc0a287010aca0034421859700a219d49048dfc814f002c2c3857f00ae06c4053885f9c0a188470140a78d3e029c6f585d328de22ac453885f117a52046d586ff0f5f0f541749234814f1a7c27a86650076112c446918b28de0ba405382bd0846371a37fc709029a0dbc19e41b18c3a187c6cc8d9d1b3e36846d186650076174c63b888d231622e4a37863b0ac2165c6cd927d056635ea02bc58700ad029e01c8667111a225c8c588b91012214496582bd05660afc1b184f3014a037c06e811b036237746ec85d3014d0d8e6eb834906c5029e38b9481014e0d8e6c38dc31b5e0e3c8b640a7a90213cc05284c901be133406e863b023609b407f85670282050c05381b1842234ec6e58d8f0193075493240a79a2e0d8c439883c80af0304064400b814e233c0d88d5b0016015c6bb858505d236949e380c98cde1454a4d40578192221c0d880570c3a096c130861b02ba1bfc11c92a717851bfe4678df10cda347a064c00b110e233c6f881b11ab600ec053805701ae032433682e90896369444693c70d4e19bc8c588b91c121af4266863b0a2a16142bb8d771c36057c2b3400b910e233c6f881b11ab600ec0538057035e19b400582030f5e35dc2bf85851c36389c108928b1bbe223444b837711722144a4092cb1b720edc8b6814d1b9a0e3c37f818e8f5f002c4678df10cda06c46ad803b00ae058c5ad884f1c4622543d784488017233c6f8866d001635dc69e8d1f910e233c6f881b11ab600ec05380570aee386c711813f0f5e112444688b91a3d34f6443861d0c3606c412d800b04c208e45e192a700ad002e44388cf1be2) (ReplayFast.packedGroup 6 0x8bc6d18d9706ba1e94a218c791b392f46104814d00ae096c13086a727560b7c1708bd107be004468547d384120d9c0a694cb00ae1f4c133861b06124f1ca5e8d431b16361c024818f046208bc6c78d810ba60d743d28c84a97b0acc0054c79886a186c30f8727190a31e448284c5108552ee28886baa93f02c417048458e122112713c6a711a121163e387d11c4d0d8e104800b0f8e1f44422834106c61614a4f8dcb068648d46db549f884616146ee83491b6e45b41c782b31b1d5186104805717a235621b1c8450016082402b861b1ad2353ca21949f28c20af46e1842305660d8aa4fc3410afe1f1c3e8949f0f0e371c1a1931f1b65527e00584230afe37641a48db322da0e3c1598d8aa8c3174c02b8d691a9e211400582090c3a186c30f9461198e527c93e948d1bfe18841598d88a93f174c31185970c4237da311ce0f0c4637eaa46c61d0c3e52b2a30c0490682187430f84b1097610ec93e948300ca1944a31948d28c20754a47c1310125523632687c70fa248742118786a8c701243e6826504c21f440a686ff22da00ac1d280b103aa0fe4117818ea8c351841a183531b5151866de83491b4d513630e93358b7a172c58951698b2e340a6a7cd4f1a9935a62c38208908b082402b800b057a0acc15f93350092161c4228d271afe0754098809b0126019425848458b0e012430e861f24fa2114695813100c645a2422c5870c36510c1ba88451a6a35060ea813124c9211630f861d24fa21140988d31096a34cc28c8c5c908b187c30e927d09622a1c2a18c5c8413015c005861d0c3e350410488451ad20acc15f8d5f1a4a49f40318043286b04c48b44d6da4fa12c26b4c58128c635d2104c485041235a46b0c671009650d2422cd79289a186c02b8d41288635b421a800b0cce2d246b7948d1ad219c402585111ac221143f78d730eca518434b4d618c36015c6a094431ada1a6434f8d6101620b8435c830f01e55236a26861b288635b421a8667169201042758447111a210c34c869f1ac20acc4688d5ea903186c30f80b309cd518e6b986211add138630d861f0a0e1382a26c61d0c361bdc37c8d712972358a9f0c495091637b25e8cd4f0b0635325b0cb6117a14cd66a785871a994b2e0c580f4a57717fc6864c1f8a86307a953c6f70e4948fe010818e841308242458d6a9b2b225c40494589a1708f40c74b618c06342a02bc05716c20ba4176800b278e365c21182bd1b2948d63848e278f0e48725b0c057296613a401c800b0cce48d444b8b611c4d48d630d80570c3e1a9427380210032027c00894b30a0a13a49a580390016202442880df01ba221c15f811b057a0acc1a092350846080c91f818f03aa34ec1088d2ca47f35d41088d66a46b187430f8d7f1a5649f48b4c4b1012d389e02b861f29661414005861d1ad20afc15e82b31a5e36fca5d8d829c4705340c74e1b828a0c9a402c519100938262258df18dde037a3b0c0a7111d0ca63328b608193107c39e88e480af0ca402b80c900721d824d8c1d501251d862c282ed05d237c4005866713621d846f08423057a373a3b0c89311d2002c333876108460a242bc8dd90dee224c47487250eca376a3b0c00b0cce15e43e387d10f02382470d8dd90ec236f270dc2330836377c0938357069e36541ef8da69c1309943e882bd05660afc6ca8dbd1afe34ac1b5806305f60e8c1524df18016160c3e387d105da37442c28df30efe37b43b28df1024e0dc415e8dbe9be30d5c6aac4231b7d032602b80c9065133ee35382e2819315e42c280c896c3111c2afc49f0936383a064c0390016199c2c1855f1c1637cc05284f31362225c40480dd02360af415982bf1b9e364c0648d3e8abf00e400586670abe2d844d8889710a2221c15e835d069e36a42118da696c3002c333855f0b0637946f586251b5610d40a28701069e221c423886b10860c9c34c869f07aa36644878b6093731a7c42149b198ee112c27c8e0290e3127c94a47618dee0d5ca38455f8072002c333814d0b06157c3b0836705660afc6c18d871a4e13cc052804503aa31dc0c788970406202406f476180160af41598d7e8abf00e4333814d29960a1c2c180c104ce1874130861b0c3e49f43b080bf057a0afc4388dbf1b8e370c6e08d2b086213cc24580a5008a018c223802b111a26e44d8855f136921c61b387cd04c20e3c9c1842307f11d863e3825b0d4e0bec48791e507be0064152838f08590ca602b800b1ada2d24052876119f635a4332803b09e6122c223888d113221ac8c58d6f0a32119c40284cb001201446af863b0d321a7c6b082fb121e0a941ea83850652358c1c7887099f7002c3e387d119f616046bc8d730efe1d942ba88ab0b2e35c267dc4951ae51d860058d6b0c3e187493e82b31abd082630e861f090a128c23e80651a49015e060825b04c2015c1048d751ada08e43b085929693187430f86790cee357c93e8d6a8ec313d46bc800b0f8e1f446b9877f0eca1d845a48785089a33ea5a4c4ab092a34942308d6a8f0b180c5d547618c3a186c6818ced0b76113466846238c36187c2488519197d082602b87850c46217c10484f50afa002c3e387d10efe1d84556c57d0c3a2ab42e98b491ab611348b4817f19f7180c5db4b498956125469b84611bf12ab630e861b19da340c22685bb1ab51d8627a861b0c3e))) (q (ReplayFast.packedGroup 6 0x15dc2b987af1b1e004c09c834d02d205ac0d7820d1bf110c6169864b0c8210c42aec3110d6d10c631c82091a8a04fc30f861d24fa000c2308d831aee52342428665007e112444787ef1b12225c410888d00ca10dc16986510c9e1934325864108621fb48d88d810d6e1b8434b87570eda1cd41b986368863082409f918b007e199421880032902361c275890d1af61a7c0558843099a15742e98ab50a26363a486c04304ca0984058802b05c64e6c0ad820307be05ac1ad8d808c735234242843702ba0d8a312c22f18b110de16986510c9e192c001861d0c3e347c3318625086e49f42308065291a35dc6c184850eca24340ae86390f5e010468b490d9a3e189430e861b0412163c01f9201252a0d443d746398862015c10487ed008a0534a4080410056361c22480b1111a26e46bd46258c3a186c37b86f91a8a48043d744379b0a347c33182d30c9a192c00186390c4a015c10487ed1a7a52046a28df5086e210c34f88d11b3518966e68d8500c6347c31c886b06c21894152866305a6192c320800305f6366c5568de31aee50f44868851178e0ba43f68c798a221af2556c03d0c36187c21888430d3e37d4a4084df0fda13a4174844b266e23d231cc663120a2ab41b08638978f23d45564b49871e45c2556c0570fda08246c282bd1a8218da169c2d30f5e2ab46e64ac1827e50aa169cac11b0a018c13287d1062a0b4c1d182aa8cf321ac42183270d325292169cac11b0a491c16993208c7350f46bb42d38c72199c1a6867905e2361403182fb1b360b4c3f688718086207e098809685a700f416946798c7200f41a6866705e2361433c87ed05f6366c169c2e901460a4c423918910d60b4c31d86248cf3010c01e834d070a36140318df70262024c0d78d770962482c68f85810c4237f231ccd8500ae08246a087ec800719d433c867700060afc6858ac11b0a21c410486390f5e207c1a786371a3e36e42c384b08c7319d433c8677057e342c0018341155a18dc31c88451a3d2ab65608d3090e319e433b82bf1a16000c33a8d85069a0d543d78d190c6d21be2b9858e903f0d0c00147af8c3a187c6cb463986ae000e33b8679000635da319c0471b4918961c2838f1b5a04f419240038cee19e40018d1f0c6621c4312463390de19dc33c80031a3e31e43198209030a160c3d7463390de19dc33c80031a3e31e46ec867502ba18cc31c85750f5f2f1c3d7463984ca096c0ed83c108c2491c6c2463390de19dc33c80031a3e1d9431986390e4a242c40f8d45027e5302437c0031bb219dc33c867516922ab40ae81b910de163c68584611a63361468cc06329152ab633c8677169235143e887c700061dfc68f876518f2186c02b82090fda062c43886250b0613843d78d190ba62ab45e5860f1a1921c63b286330c7221c25a4c6770cf2000c68f87650c6618e430e861b087e480443782090afa367a437c6770cf2000c68f87650c6618e4392890510d619d40dc8d0b10de18942308d851b5a491c09e94b690df1d943198639093e4a5a001c6770cf218cc31c86750c3a186c0018d45087e48042bf857b0e0e2d243128573007e127c09c801b08924974904888d037236146988dad10d652d2001cdd90cee19e433a8003279221bc6b481af289a049c0dc8d0b08c236141e3924690df000c43786790cee530e15f8d0a90df376433b86790c7219d42308d85248e018ca4583851b5a0514192886f103e35a4a60c03d02d14f260018dd90cee19e431986390cea0dd41b48373169200f409f93c902d2206443582bf1a1611846c28dad296b52dc92353c9807a06bc0dc8d0b08c2011c6c28dd500c646c46fcc09302621fb2001c6330c72189424f80030b0a2d2409f803f24ba112444688b90b7e1592001c625093e156c6ec858b02ba000a6ecc6790cee373615e86369b3f1894438c04110e1365e6d6927d1af9351630e861f1b1649f46fc4d2380860262685c61d0c3e34c493e8d2698f31c5c33b86790f8e1f443bf942f1aed18de30e861f1b8249f46bf40038fa60d8c02b800b0cea19e433b8d1f0fda342c005861d0c3e49f471386771b5a0d3c30d94431a3218e431b8d9b0156108c6ea83d705ce0b540019189108e23823f6c61d0c3e52d23e9c0570016187430f87d30cf219dca5a800b0fa619e41b186771a3e19d41048367029a1f1c30e87d10c3e012463c8d23045e063c0ea877f0fda361423d92090032495c07b4d2386ce1f3413083f927060e3c6854c79801619e433b867518f2342e6c2920900ca2f423e9c00b04120d8c3e98d0b0566364a685c00b071e45c432692471b991f4e10483630f8e1f443e9838f22e21934923877f0fdb08241c791710c8a0d9c9c1861f0c3a49f4a6587cd04c2186c3f683f91a1608bc69193c90b11348e288944e9a17015c00582bf1a451fb61048367071e4e0c00583df057e1fb263cc38f22e2194c46847d38412002c3e981d517a11fb669c87ed1a592f4615982bf1a4d1fb61ae942e8fa708241b383a90fa6532c104814d1a16002c333805717a21fb463c4d0b80ae002c1598d428fdb0534a6587cd04c2186c0249443031e08bc1fc833d0dea194c32286bd0a22342c6ec84370fd9342e30e835d05ce342c5738be90f4a473a3f6c6671bae374434f80410fd9342e1ae82e717e131e630d8d451b3e012437b818f0462) (q (ReplayFast.packedGroup 6 0x6d440f8665014e4f8437e8db5027a2ab237ec1b5086e030c031881f014e4f84332803f089222348c4861b0c3e532c3848e17027e49741a0835506b637246ed838f29160a9419d83390c960bc401083df09ce0a246d088fd1c0918e631c81dd27d5177e09f813d1b6516862f087b90ff114961e281dc898f187430d84c58e0e15ca0dac4370186029c22e861d0c3606bc0da87070ae6004c03194ae836b030c40f80a727c2199401f8449111e1fbc21b81b51c2e04fc26281af00061a5c1de8dc90bb6108c6ab91b11bb513160da81af02ba162c061881f014e4f84332803f089222348c586e1086e029c2ed8d571c1e13e4337934b0d6e381434c946a836b16fc26384370186018c40f80a702ba4f84332803f0892223c3f781b5111a2264001846508d201642c581af0866187430d85cb0d2e1b142a087e30c5e235c46c88af11d614946a18099198e332c0218731098a317c30b81631749131638b861d04b6098430d84c5097e210c3c88ceb0c3248a41fe8236898f05742fe858a8187207c05393e10cca00fc22488971042057422e84b70186131c2fe858b1bfe186c383861d0ae604e421f9201037606e46958d29069a05ac10785bf1a5a0dcc62f44c78186131c2bb8e21037234ea263c0c302ba096c13281db014e117425b881f27c2199401f8449111e1fbc44688b9113237fc0dc8d37027e09cc22e80030fa24fac0dc85bf0d2e34dc68884650aca1b142a087e30df61bf447292a88187057412d826503b6029c22e84b7103e4f84332803f0892225c4008821111a10dc3e3861d0fa2186c30f8b3b167a2ce4231884d1372030c09c813f027a385c6d993d30e121e1c39894888187118c219816502021fac13781e9098e177c68e8d391c2e020c2d0854301864daa2efc59f0b2e346c8d585de9373057412d826503b6187c59c861b167a187401f8449112e200441087170aee1c1c2b98d3b0272020c92e81650a864d9c5a1484d82ba187430d85fd0c06162c0b28707027215ca40fc0a727c21174132861d04b6186c6f68d3102ba207c69784b703b606e459d8b3d0b2e37ac2bb8b430c0237ba40fcd310c3a186c40f8deb0e0e15cc09c8013086e018c053845d0cce00f416989b902d246b442682931aaa50d46a64d5580420ba4a4b8d98937310dc03180a708ba06bca57481f9a6226e440f4d458962317a4dcc667027e00f48d88dd1057a355240fc43700c635344dc881f014e350e22e84b09a6337b410485851bde18846f34d278e121cd268bc2fb07be4c8432582de9a2719bc0d84bc1a79e212646189128fdb19bc90e87cd8ca61ada2edc04300c6523a21bc4371b19158e2e994a328dd10de05384950fda158c6c185db086d1dae2bd877e886f187430f80570412350c2be84e11b16361c2cb84371979158e3f680a7092a000c3e387d10cca01042b180570412350c3b58d8b0af215fc6c7877f0f9a356a3b5c4330c3a165c50c8a1b0892223444c88b9178211a4421805100aa1bdc3808d271b2635f41b794628ac7010433287ed014e125468984330006187430f8449111a225c449888f113222e441088e911921fbc68b8d8f1a8a21246c585970aca158c65e84690df61e44080805b1a62147624a81650b9e1dac0f4826f04a61fe447388d70a3a18ba424c61d0c3610fc90085771091351630e861b027e04f46c594b91af934c63f680a7092a000c30e861f0b961a5c2df8cbd0a82362268bc041014e12543328449112e2084446889902ba1fb4001861d04b6098430d85fd1a2e331c23485ff0c0600240288055196a2e940b28d27047203b407581af0129345e05384950cca187430d85971b1610fc9008d7d027a16fc556c34d24b91fb6053845d0fda12c2455c021002603ba424cd7d288a364a3f6c8491b0e029c24a87c70fa21fb46c785810efe1f342ba8aad115521269a588488bb7029c24a815d04b6098430d8d171b1e176c6c384e11a8608e41068ba71a3318045d64d17814e12543e3861d0fa216043bf87cd199615d4556c5971b15176e0538d131b1e176c5568d928bb712543e387d10e2e1d943bf85da955b160442449b98086011c6a648f591ea483447e47cd9b261d946c646398f9a0984031838f29160a943268339084626e2169c36106b60d541698de10846373a169c35506b60b4c31c8d551ba118e61a6835506821f1c3e88639246a369a31cc34d06b60d043e682610b0218e438484231b02018c1c78339054a26e617d83f89093363c3f6c6211b1118e66db86211b6110de28c8d888863113407942d386aa0d6c6e484231bb5029ea6184311bee029c3f68043086236140318131012e0b4c32586410d7a144425840a79372015c21884371b0a18e46ea8aad00c60b4c326864b04ca1f4490e87571092029c1748d9b05f6243c15283df078e0e8a5e3c617047121261aa84230c6d029e33380030c3e2f9c44388490a76029a4dcc431086e18e46ea83731b9918e631c87ed05a6193433389b88c7310c46c28063086e0b4c326864b008604c404b80930cce12140d78d8506c6234401e863906b6366c173921e955b0b4c370890c9373015c31c87ae921b190432586b68f5f00f48d846398c3a186c09c813f0ae63512218c61f0c3a49f42308d830c720824a4684850cca00fc22488971042019421b82d30c9e193430d84312402) (ReplayFast.packedGroup 6 0x9cc91854c18fc618c2a59c68f296552dea238822a96b21dc1c6535d849a149a918d3e90b964d728b1d23122c552ce2e392f0a94b010422554a3829206b2a47c3eb04d1522639e83b50eed4bc63f192f0a90311ac36f52ef8b86308a8d1c73d0326468a8d0d1a1038d22863f1855125dd12b645084aca8e3172c3f0946f838e46843b9546b83560e92a31c01b012951462e49404a30309d42e3863102434604090519fa33e500aa26c5cb2661511e43a838ca77f05549df4e4583d2460c95e42439c8a39441a68e7484334f242fc421787be0dfa0e4c217048608620e2c1c9048a0712a1ec249042550d663a8543152150ae03582aaa8230f4404d530f815e4c3aa05d16f074d4ffe3f09268a7d707fc1fd53d980de47a295bc06b256d2ae655c8539155d4f4e38f93cea2c73a948b18e90a79307fc0fa841aa77f0f8419e53b78b92172c66a537f8c2215a42c453738fb21c7c3b9536b85c24d4e008801901314d460318061074d4cf63f082730b9618c2081c00f02054ce62de8af2a6632bdc2df8c22a61f0884077529780924a5a977c5c926754ade1ca82aaa40300449004919911a226423448a191422462956c5c715d94aa60a6833aa53708d407a52998292063a94bc22f031e0084077529582a615ca945c185070549a62e39235a8a218c2914c73d0eed487e2a18c1aa41b245447d520b816203ca900c01901292ff62018bfca3c7054419d51d9832a4cea8d8c06508fd46ae37c813d064d3a6600c82e09d2b02e41704a7394be29cc2048a829d1b09cc9a94e3784e64ada6ffc66328e1350e2e48d4298ef00fc63b4df98c024f626fac5c92821240e2a289029bb309bc9ff4dd587824efa6e8c79f2531373612b91e29b67154c99e4d058aa634124bcc26f12f126e613a89b89b5b04c49cd41b58b7a06d26cfc66f0d6d366e01d8c769b3300ec9454d978842511a6c9c1eb2661364630b93389b1b10848ec4d8b808238da6c4c4092815361e30a93b69b0b09bc9a84d838c2a4c3a6c0c4371b2135f6025850725dd2136336884c9af717942724c6584f231926bbc4d5022214c26b4c75326fd356e30692ac997f184c65f4d558e7a0e2a459c62f1166149a65fc5691a992ade55b8aa10a8632fa54ecd1d153935360fa85f6956f154c29d8ab69a8702041d893d69a6701b423e4d3184ba095c11c4d1d8aa6154429d8ab89a3701a41344aa98a8e154c29d8aa89a2b154c2a88547155d34162a68557196d332e1ad83491eb1306613c810904d112366828c19091a125c6654c199a0a306474784911d25341668a848d1a0a332a68acc191d19341624684a92215332e665911c891b12742464ceb99d60d341b0907c99d73e741a78f5499cb33941a7834d1f1d33967a9836120ed337666e908d06c23d6a66ec34f069a3ea2246c4a3091a44aa665c4a90926444260ccc191d42122c74a4c198936121c74c4bc386ce0d9411d4bbda48a0aac0ce929a97771c3419e4b3b8c3e043413449798c0618b24bbc97712f2197a263c5bd098d2ab636a865e937303f42ab8123241d232607f85450d8a149a2f4c0bb0bd21392426c04129b1207e05882e29003186c93447b984f203ac0f1479184f610b23aec7310c791bf636294c88c730f3c0ee462384de084a270c2750a865022263c7e1279d0d8e37c832485a7186c5d3860d19a506d63f0827326e64ff2061c0a704b6098430d80c30af606d41698d571c2e015c0ae8581047238841068363098e52cc70244c78ba613d45d9436380ae38841068e0f177a141470242d3818615ec1b182d30b023862169c0c30b0e029c0618597041204fc2c082090006029c06181b5092a0d8c2638441086e35642708063008e0b4c31181af089a0262311c03702d2206428288991c0e384428c846489c3099430e825b03b634ec0dc844d1675131e30e825b04c2187c2c085870472131c2708bbb0a723842263c61d0c3e336c7088519098d13866ac861d0c3e035c70885391831131ea598e0686c7029c24a81b50186096c13085fd06c6165c26385870472138430e861b0c16180c67244e18c3a186c5d885ff1785131e2cb85fd0c3a096c13084e1098e161c11c44e18b2e187430d844d0c06331a263c44d17490d8e061857b09c106d6061857b014e16040da85112832131c1b184e18c4238321b1c57b0b02161ca0c84c70412138430e861b0b2e18e41b186231c0518e62c382650c3a096c30d81db0c7234cc0dc8b470bfe2d6231cc61d0c36188e2e98ce50bbf182468244c79c32165c22e84b91c220d8e0988ab4836b030c2c08e2109c238142bd8e170ba6029c22e8363036a383a1b1c4e11c0a113431141b58c36187c28c84ed19b9030e05393e101860d8a080c8b90ac9030e40f80a727c210dc22e80c3036a1bf4258810129961c242638139027e0af46e3838f0b9f0da419d44c7a996199401f8449111e1fbc44988c902ba10dc053845d000649741a084c70b9e1a5c1448e0d0c3e14762a08c02898f532c132825b0fa218e2080c0a708ba1bf425881b50186207c9f08665007e112444988c9112e208444684c724ba131c21b8063014e0d340808db0898f04e426385de8203345445c88990866000c30e861b02ca1ee46d985970b9e11942348cc70aca1d74080805b0c421e4428e47b98aee131c6db8013041a025c0988d468dfb))))) (q (q (q (ReplayFast.packedGroup 6 0x125488e512b893e122489556098aa2151c29d8cdeac0f005400e8098ac0b43fc24d90dcac07073c13456018912127c24c912aabff3fac1599144abfb11ac6b455fb9e1e0ba48104fd9a1fe0acc7ec55f9a47614527ebd5f91fad509e243849b21d11ca6a138728abf30acc87b55f780c6573a2f7c0bb0bde080280dc2e9203557d6af4820b1e7557ce17682e71d820acc7714ed585ce0bb476a544180825102af8c669238957be88382b31fbd3f567ea82b321bd3cee79d82b31f1157b676882b31e6557ae7f182b3223957a676482b31e2d579e059850b01ed398673082bf05623fda340c681054d57963f192d9a5b21baa28ec51d180d38be72082b71c5d578e0c281de9cbf3a941598e5eabc342f473d84a92199577e04081c6abbb54f459f55b3ab6632daa29c0ab28a53b0617682e71d81407678582e9203938c61738e309cc339841598ea6abb715045bb55d985623b3aaebc2bb05623f4aa8dc6712a3549ce02e9272abab574c17495c8aba738bc1598e40a6eb2d6c336804126e94cde5ad93371c2557361c1838f0701398eae895cd057a0abc73155cdab9a39faae8c2bb057e0ac47e855cf8d0247a2ae6c2b31cad572e37b9204ab9339bc1598e528e4f1bdc39355c7ab8e3a241598e58ab8f0ac415f8fdca393472426555c5857e3a72740ce9d05623faa280ce810a01570e7e690cd057239eaad2c539198140aead28cb8a04f0afc1588fb09d030afc1588fee8a5314a47348e6f093639b2294d027095240aa251c4a31d123a0424d8e82894714a425484a321b114a686f849d21ed03e629480f8ab8345f40f055bf807e4812aded0a70936124484b55bb982a172c57755b99106219c9b055b78d1e1bb2adac1e90c06188aad9c541196556c62db93d4a0571274815533f8fc64cfa906d20d0dcd56be57b85c9181156b62688530ab57038c074917eab53095c1318136ab4f0dac2c955a58b962cdaad1c5cb15ad4ab62e592acab4310ec21c84b2ab3f05642c7559d8f1e079ca7dd4fb0f59566e9cc8618aacf07e4ab350af89e642baa40c67f290154663bc9518ab331824317559784ba098c05f917c9aab355412483daab2b07d498152ed84ea4bb2ac9ca8b0a762a1a976c0d30c164bb2ac8c5cd22c5563e8b793dca34306548d093ceab1b062c11f558b8316548a8cbc7d90b96465aac4c5c502ba070aac3c3bb0b9650f28bad17507b94ba620792e8ab0b0d6c7ce5583a1821d948615147a17a451c3b39144a08b3d7c1a69044ab0323ac3d3557f824218ba91ac7e10e7616f491a557da5722aa454d554f8656553c1fb557b84ea1f842a99268aaf311dc03851818fc201f42a98db3049a4602abbc53b157921be308886ea89306bca245575829e1622ab9c403173555c637c8e1aaadf0c5ca8e4eb980723ae2a9ec5512a7930d63068c34a1133e941a69088aadb09cca3852bba71e33cc9c792baaad70d2483e5569a0b60d3c87c55678ae217eaab2c709067544a608685309d2f15b42da4493a252124c25484911d2d124e7528493225d44a674e9129092e4512630cc670c02318288dce9d2236128c8a255639ad24f52ab0d0951ebe0d4482247b1aa261ec2aaed55d2abf171c2de8a1aaabb28f42dd8a24aab702bc0568268aab301a423f535d8e76117c9ae85a8aaaf1aac1705555817209a2aa9c5bd0332550aaa8c21b01ed431618a90c4aa9f09741d1554d887e10e42c4554b9eee13b47bf51538ece454aaa4c6110be5551e3ec85cb0c1218b2aa2d40122eb45d496e52e98f1a181c0f492e898db18243008c6caa071c7c3f09502aa87180c0f491b2aa8310fca098a44a3e718348f98dd8aa7f1aac16f553d8a822ce2a41d483096154ee14b9402aa73154ca825537803a11faa9ac64d0ca61b7a974c21325d248e2a99c1e71b2d54c621f843b27ba26d20d3c3a30742069c8f44e9587ea3a541fb543d8fba058c306943c8ad715ac2da552fa54a18b2a96c44d0b2554ae12e83fa8adf15bc26885f2aa5301240c755278d421adaa92c0eb2a47185c11f552185060a1c1d0551fa4ce1dd2a1ec26b0c5a236c46c8827106650f40e15503aa0618b2a8ecd890812079c8b2551b8d421ae2556c6d915595466a89865eaa2f061409355158b6a16c40d4847eaa2710fc21d85b092c725844b1865e938326fc4e0865eaa230cbc1d1550f890601b41d3550d8b8e16ec61148b18a7e03fc458550b8e26163a3d8c6bf0b6d1de62b592268eeb1de43d88774aa1315ac2d846298fba18a2a83c11904d118a63048628aa0b29e429d8a74aa07236c46c891511d61dcc3da9238aa0302d417054ffa28a446c24591289a87064c6a145d18ba24f5a458c199116153f63c681e90f5653ee9748212986b30d496e48b188be1cfc45854f990ee0e2aa7bc1930b9253d63ee933aa14f4304853848b21354b9e97381bea9e70f7c16f54f18fc218c2a77c0d316e553b6010801b023153ae19591cca04f40f42519026a9d306ac1d354e784d61f6430685cb186a52aa2d3c1990b4d53960ea84baa9c71f143e7877ea9c301ec9e65271a4e218baa6dc55729b5537e1e38780a9b7150453c54d98a261aea8f9d1f30c59535e209833f06fd534e0328530a9671544a5948b19162149a59dc279167553462e881c6a99f064c99d54cd83263552918c7e12461530e39d85a8a463) (q (ReplayFast.packedGroup 6 0xcfa9e3c66b29394de60229660905f107c0c9882ea5db17fc25f85e2a49303fc92488c88bc718bc9bc85e2923f03fc48f52698fc2554a8f0c2b505721dda8e4c54d25d9437e3ed92dca15f11ac8944e99854e0a943258e989aab100c6aa50998fce5a5277ac50b2cdd38ae16e80b52aa938a614b80fd0d8e242499981249c430efca354e19878e1d243c34e118b9218c2703c6c70fc636342ab92d697fb0edc1de812692e710345fe497192e625c40154dfd8d220b0a6f7c7cf2bee0e926eed0df21b2124486b4dcba94609a26dbcdb71de23bdc2758ef49b6f36dc84d84ef213136de27c90ae8ddf13e401d844701b71bbc06d4da39c5614526c7c66d0cce428a06cc0390526212c06c4d758a3223426acd1b522f135066b493d928d534f6196839e9a774dbc11b40df806e082c06f42458b8e1f8434a83b3052e48a49348913048a511a018c03100165abc15f82b3057a00f469d8d8f1a82372a613cd3d0b1123fe40688fe8abf157c0054031806219e600580538566030a018c0311b460ba46ac8da30c36510c703869f0156384430e861f297a363c93e8dfd0a3219e4021813100c6025c24288d11bde144402948d189d6472470946799a7610d615f800a80a738a43e387d10c3e04c42578dfd001638843bf85190eca2aec67040319c525ab433593c71c0e37746ba96ab06c200c46ac80a50d4e014c6f78d9b111a21ac33c890f2d61014e3538361007a5aacb568053120a002ca538e2080a74f1c703843510d61fac33c890f1b1e01740298c268cf30f541ef83271b6d00c67148d7506c25aac6ee93c71c0e10d4b56866b016238646db80312d6a19e2018c0b106c2206401891e111a2363a018c361103202c4b55864b23c2363c17d93211a7600c471051e1807a5aac1588d3b23c236b270cc0b106c200f49e38e07086a5ab433594cb07be386417182dd0d320bec6c796b5108620648dc820305625acab5ac003001535d66ee800b1aea015c6ac822f01620afcb59cdad1a7537766ee82ed1ab202c4a4b96b1a97a363ab55c13f027a5aaab57c00b057a0afc1598dcb1a76030c21b8e292d5a35041b091650eca38826a0cd7500ae35046ac56ad8df21bdcb55cdb729963862b54c6f70acd474633891d09aab0ebc18b878f0fb21c7c6aa89250f51355643a887f1aa95a9e9ec81172ca95a96306826f26d15a8e3a385b0ad431cbc395865ea5eb09bc97a569f86da4732a84c1fd2a11599e0219666ad3b0684b4dc27703b55a662b485f4a307460c3d556898a5e5a248c856978cde1af2b4ac3c70f215a4e0ff879f07ed5a461e8827f08595a3e3a391dead1b1b6423a8534acf710f4337967aad171f14297550983f200aa26ec5692a124f142d987c90e9e097435f865f09ba17eaaa4c4d72a915a2612f852b0bf55a1e13c81e2ad0b1a942724a938a5e14c43e58a92a65707fc99543dd858e0f723cbc7970f36197ab41c6d1232136663348d98ad03043429a567f85f64f62b3ec6a30d4a17cab3dc6a50cbd59e62579438acef1bc43ea4dff86b237fa452c8b7114959d63f29636ace701942578098ace3011c257961eaafb0124abe566f816659b602480f2acd7142cb34c0b301e5599e059802aaccb02b40599190acc7144407a5661829e00aab2fc747244d55f611795e6a487021492152b58da24ad48f252b9aafa4ae42a18cb2acbb54fca2b9190acb71d243ea54e18aae53825c8c27100f62e42b2cc5cd2911524605e9490acab01bcb2a54ef81aa53bab2bcb0f00f62a1ab2ac68708fd594e040807f14a159466058be30e3e3022b27c74f0b6d593621f856d250150a63868338a2cb19aca1443dd83ce45941ee564b8e1e1c2c3ea45b98e961f5438785b8ac932cdc03d8a9a8e071c1438187d4842b09b420880d1042915be3cb856eac8f05dc0c49280ac8b05d40c39280a5a304149684dc99b9209a2b21c6cb052e2422b20c7450e86197ab1fc45d2761207e353881eac7b1f9c1e69632ac771cec2e28776ac730f2480856378e8e1dfab1ac74708d6477c131853486330c641c554c3832a1714a61563388321e428eed2e523b936363f1963290c711ac9d8476f8d221f7c07e91dd10c63632372c7df0aae58cc46d88dd122a23b4372876eac6709d42ab8630ac6341441a790ceac5f1d1c2db562d8d061f52b15d22504714d762e0935c82df05ec0b7928104d207c49a344c58b2613142c54c89a3ea3222adbc7df2b6d4d7636287df0d1e1bb447d8901118a22d49ae56298caa191c35b5621ac4214bab13c68f0eed54de3289536ac4b05fc11d5623812e017c032853491631b144585621890201a48c8561f80ca025aadec26d08220344722540b8d461ada0b6c41907961e420b3c1ab1ad246d49ec940a8187030c005400582da00140b354c58fc65312853d0a72b7a428c24390aa8ad71d2c2b555118e9a5442a66c3b5299954263a59508a65b1b2c99647798e961de2a35c75328d54f6634393d89b0f1e6c6c351938876464a9f6c7d927d94dc62109370a68b4c8c9a2561d830a164a8ead1d521995136667860317514ce615e82af1fe94cc6998944d2671586e86082b31f9158663f0862cac2f16b42c4561585663f4ab09c4fd09ee3bdab08cfcf05664342b07c01300360262b06c65f12c616fc4d9560b981a1504609512b85663c92885d12b2216) (ReplayFast.packedGroup 6 0xff42d0899b0466185c3098a29146e09cc51f89471dca0d54755494789f237e22d0c1af068200a400b820302c6063c1db8f4c8b3731dc73982330bfa166c2d08371128e195432781850c8e19644bb85cb0c7a28f24a3ce7318ee08cc2fe859b0b4206141b8836b02ba5c544a389c7133e172c4af49c7ae2a10ec21f93dd13d23bac4e390571dca1bdc01d92050eca41524e3c01f0c9e104cb1482ad138e1da41578fbe93d35c5421c904720de1da420989c792fe292c507826b2a39251e21c89470912123c8334947890a10ec0c2801f0872005c83284a1013239c22d0c029002e063cb8c89ee8b370ff432c8029002e10f421f8ee906d6388c4c6833d265627c42dd89c703d2057421c843b087e27a4ad08091128e09b44f68213106216843fc859b1e3244324e3c4212c52271a78cc43b087e41a478c45a19196165c2cf85a09dd300a400b8ee91f720dc40c789e903aa56827dccee91f7210ec7758597209241dc02087692b953bae012843f1dd63ffc827506981a24dd2774cfb9087610f421f85c1091241c48398ee920ee19b437b92931b353ee621c843b087e41a42cb90649ce7496c63bc6590052191c2c28fb90e6a31dc19d83c70e92191c32a94a90d6d31de7398c769f730dcc1b68c769ce7196400f86470c9e10fc1b987352e2a27bc7dc859720fe0afc1598e7320da3ef27dcc01f0c9e10ec83a82bf056639c47dc906da95e0aaa63bc43918ee411c15e906c98ef5d4c63b80250082122492e8f4d1d564dd417482af1e82525c79a525d8b2e009409f84890cda4dd4224925d111a06ec44c8ee50fee0ba47d994971ff531de21c843b087a41c48328f531dd24124020866d18ee486c5605753804a10e421d843f20d241cc775904f09123ffe9ba82af05d23ef4a4b8ffeaea3185c35e574f84c21f52439c6590c8e1cd214ec0410cda13c414e8872ae9b08cc0c7574b8e920e8242dc14507ae0c9c42d9222a37b46f48e25749830a163aba3c1f307e55d16a7f8487093644bab88c66d1b353fd61a98b5a8243153413a81210c5527b607f8ff513da5c444e3574386ba0d6c7d1574189d25cfe32386550d795cf621e843f0c324cac20d54af803e10e400b843b079252ba8f9d1bb0be53fd607e8105128e5cdc4f64e5fac520b823c4c7dd23e5197621c843b22c61e2432e89ad9cbe0afc1588ff48f131e244d6973b857a3a924d6c9ad077e39ea3c4c9ad077e568415d843b087a42cc85495c324fe5c443c48a16935b56844f4828913595ce63e487c10f055cde21d843d22515cd62cc85e08247048c3174251880e0942b99c2750aae5792b98c439087612c2b97c43b087a5c32b96d6612cb94b3e3ef80ff0a8a1b1434892ceae570e5c15557298d8a5c9e13a95e4a67706542df933aabb30afcaec52d98fc6150496c572584aa10b2b91c34d21155c860bf858aae3719643238439087e162cb8d8588ac530c34b14524fa49e5682519c5430aae28ca522c6c514895b8e20496e2948b57943068603148938c67188e34ae3f16fc4af571d8d8a4cfa993d3271b095c6e0c58734ae3310ec21f9717834216cab8ac7472a255c4e20492dcae231b7421d843d022e14dab87c25d04ae08eab86c6d10a5d465608b919497870fe41f987c1178658ca943c74907424a1c0d3570b83de05d411d4b6384f62d8ab84c3c925d55c1e2a595e4ae0b09cc8cb93f32999085e10b8382ae072f4c1de8ae2a62707ac9895701a1860d4c87c4639834218e2b7fc5c70b962c3ab7ec509232145d62049174adf74f241f49218adf3067c1e296f7874a1a0c3a9943eadeb0f1493542458e7a091297ac1e70c16101406b92f4ade70f14a3556f184de180c93856ef8d061d1ca1f56ed8bce1e82b75c6a10d461f52b74c5cb03260ed49eb5507aab6541aac3c40f2b0d5aee7d1834f1eb10d8e35296e70cde5aec1b1858aa91f0e6ca4756e79af65b962848592adc71f743069174adc314cc6ac521fa43e29faa2ec64328b95b7ea7496dd82b246d2b6dd16f03f646fc134809304f2388ab6cc1a52d693a5e3a38e96adaf1f3c3e2878689b7044426d56d58fce3862b69c5cb15e905be13b816f03b95b462b6858ead9f1d1c3a983d2ad9b0b8416e86af07ed5b2e341874709055b2627c803b088d5b1e1179528901b00ec40656c58c3217942c756c3aace18628f3c50b23cd5b0621d84710ef2197ab5fc7651fa55af686084f91dfd5aee383967a89b7136c8c856b98a862d4aa68c5c5032a5344a6145d18b7a0ef40ca85d129855ade3a38786ad6b1d1c2da56b3a4fa12cab58c26f0c0618bab57c54b0c165792a78d6a12c6d477634987e30aa217248ee521384ea53c23d3c7a724261b9ab56c19f28555aaeb55807f0102293ab55ca7500f62bb2a74c75329d15a562359680ad231e741fd53fb88060c5c9c393fb25a53d462c28f509ab3356493e54efa9de29d2358c0bd0d620b820a3c147107959be37b9164acc30d3c1ae83611e9d5976b2e834d06b6418ab2ecf8306923d72b1cc7492c71589e39d85c12c4d39163038e44ab1f1f9cb485555ab1e4732aa9c2dd02225972421c50528f50d8e28486bc853f21ac37c813d10861fac14f8362a97b030c38153638c3a4d8aa53c70d067d35ee2c98d7b0b1d50ce37b813f286507e60fc85710be9528e18091e8a93b16bc241544787c2))) (q (ReplayFast.packedGroup 6 0x1cd412e8635879607722cdc05d028e166c2ce859f08d2563c4b444698b3e1964014846921320cea234c46906ba1614739459f83161cc492d459d8b7a16fc4cf958f12bd10be3989748828f051c2de842e8b37166c37d84f30cf510be0a383af0bfa196432386550c9e557c2e587e112ee10bc51486110b3328dc291c7e1147e10e421d84b301222544ade89b4885f09bc10185fd087a10fc2748a3f0c324cac505951d081236243c7842e899f1d044a8446986b627a20a3c3af0bfa10f421f8469028e28dc137932b141628fc3c78d890fba1024a8e842f90fe0574492925b0e2e1eaa0a3c46900ba10ec21f85bb028e1bec21784cf0b2e0d741ad8f1d0b0a3aca267c35d06b63ca42c28eb6885f009432a8439087e10bc2cb8f1526ea0b9cb1482e11db910be0128655087210ec789937505ce397c76b41478b7610e421d843d087e16641058147085e081c88a8597221110be21e843f085e165c7c8835d0b0a44e2217c43b087a3e341ae8585224d051e10585bb0cb200a421c843b087a10fc0a38597085e16144f48f8505da19b4a20834106a60cec19e889d1ec510be2cb8439087610fc2c7842f22260d741768463807259ba217c0a5040619640148017087600ec2798445111a225c449918b10a223a426686350c7610bc73982ed28823fd41a090ad031e0f1419d442fa40a103c39141478b7610e421d843f123216140a3912d221a0d74103c2ed26e9051e10582070b7609bc2ce859f028e1f74207841126ea029421c843f1bd2448401c87a3278e4594423863b2316148c2674147887210fc0a3912106ba00e43358729278d051e052842f087e00ec2798445111a224c8c588e9099a132431a863b08c6148439187eb1c3a051a48cc20b0cb200a421c843d087e27a47c382ed26ea0d041a9833b067a3da444ed32b078e290a2ccc5bb087610fc2cd80a50cf600ec2798445111a224c8c588b911d2133426486350c761a6c34e859921ce1464878459984de17f42cb85990ace374c09f814304263dd4418858511ca43ac3ee87228cf710e421d843f21b6165c86b446988d207a41d7805d0cf51d0604895a08df710ec21f8f050b2e3c2233dc26f087610f4b1486fb0b7e16ec33d897f13be28d4b9b827f0842246407e87412d1610b23a0c3a9078a4e84501467bab1e25d433d896e8df7196432386550c9e28f4518958f12ee172450d867bae6e493a234c1e9075e01742fe86590c8e1954327826f2c52259c4bd8a3d147e275cac7878d0fba502421086cb020a25dc46b88e31166172446587f911ca20bc2f0805b0cf61bec3a0889d08d125ee21c843b0b7e16ec4bd84b12ab925ee21c843b2b1e25ae258896e92cf15042a188cd0b7e24641888a472b1e25f248cc9572b1e24f2466ca390622254241ec4b1143519f6129883d11ce2334b9a459b887610f421f90e30b2e43b21d7c05d087610f421f95130b665c54b8c87370f861f243e7819104ba095c13185fb0a6e0ebc2cd838b10f619f44bf8a43146a24644cf826b03d2365cb1489de92335c5421d843f0b66098c21e95130f9e14dc51a825d0f9217ec521971912fe1cdc0c8859b071621ec46f82730c2e28b45258539281119f602e843b087e4f74b8c95130f8616cc12b83af04c610f43e7853704ba1f242fd86590052007c01280170b9625ec4ba891912be185c11b93c312e2161419d867d12d12466b8c85cb087610fc2d98263087a544c3e7853712ea09743e485fb12f61cdc0c8859b071621ec13781e91b2e58a44b3467d897e41e41ae90588b4312fc8db459b887610fcb8c971527ba25ac2e58a02875f0ea4216405d8b360d0402e97152e32271c32c864705a901762cd83410cb2191c2d0875700ba0b5639a925a80bb166c2c285a1003e193cb1482d5055a108c32c834100520cec21c843b087a10fc1d787691f66411c772904b2092413c02e867d09125c442cb8918875f19641a080290676415c73983af13fd0b561a08017046600a40c785850cb20f144f6833d05aa0f7ca988a3f0e3e0ee44f8d01505d23c024f6c3c52c5249fc93545a18846166c1a083fd0cb200a432386550c9e10f421f85a1141e27b419d833d26560b5451e89770e9227c413f970893e328dc51f878d133607a42fe815d0b0a1e0c3eb826f29f50b5632c834100520cec32382d50e6a109c70c42d58cb20d04014833d07be0f5421c843d087e0b546cd859722723ca481f89f12241366e21c843b087a449c78e9113205e27c605284f3007219b4174869f13e2112a16ac439087610f416a866b06ae42947799007212e02946cd82e90d3e27c6a34888c85ab165c1ab8439087a10fc8588ef9201a427405284f305d21a7c16a8489238e384a4f6c59b087610fc73889f10b0a39cc1ab89ec9ce710ec21f90810b2e41da738c59b141e28f432a864f0b42191c32c89771ce2161431e4e71a4b628fc38b925513fe0d041fe85fd0fba5cf43088a370f1a1eac492887f270e282c63bc0250caa09fcb1481dd05c248aca954a0f8c2e5cfa4f8c43b087e27a41aa89eda092165c82745a18b360d040d789c724b61c5c2df85a093d310ec21f8f570b2e3d4a4e3c029002e5d322d0c59b06820ff42fe8659005210f421f85a1067a4cac51f8a37082a266c0b1826b128f1f74a7e45a18b3610e42d0904720de0d547a845a18b36) (q (ReplayFast.packedGroup 6 0x152c53b48738e8a1a2242dc047012d20f607893250086505a3d6cf0721ea08347bc47a3850e0a143cf83fa8e8318343d647298fca1dfa391c0fb0a6d1bee3ee862c8cfb10543c8467b8aae1baa32ec27b03e62f0a32cc695076655ea32ac5412e39193e95296188c8f3d041a78f4a8c471054ba3402588463e0a00fc2732a8d005e01286550c8e005c00f97310d6e0c4404b4025804a19722cdc4232b8d16663f49632887f105c980443da7d25ba415c94888877102493a4439820224121d7c25507f10b561f983f504aa0a763e0842c828f1b2ca3f405d8c5a00a6ac088d8804b00a421c8017087610fc012805d2a2616ccb8c87c304ae16242c58147031e0ddc1ba842c828f009402e97152e35017602e80250cb2191c21c843f028e16242c581850e6908d61d5953a828f08d402e80250cb200a421c843d087e0b540a3898d2c52262493f83d12c72264419d83ab052e3f3c7d98fc71f960a747e142d580ba19f416a85bb004a10e421f83af0b12162c38b815d099e5cc451344cf8c0609bc4a343af846a01740128599099e0ebc3ee958f2a82106a2ccc0252a990ebe1d784cf828e01721d7c2d500ba009421c843d087e162c267932b264617cc1d786ff03ca1e2c306925513f2284c503831703321cfc1ed83ab29f22202267c2d50b765cc450e43af82ba1c5c21e843f26564c8c2f986ff03ca1e2c92a8623106220dc43f892d0f5627e45099385140d0b5611a805d004a10e421e843f133616242c5871702ba06144f7826f05aa28fc30687dd081e53f451b932b14161bfca8e9255062e27fa16ac05d087e009421c858b030a21cc2c4423580ba009421c843f2e41017611a973100b908d632c86470caa193c2dd85c912ed017650d85bf12dd00961d782d52e6200942df85bb12dd00961d797312aba017401296292b1e0f4493f82351b5a398a1d7c3af087210ec25984cf00ba00943f944cf899e080cb8c97150b31133e21d805d004a10e41d78dad09650ebe1d797192e2a133c4b742d585aa266c137805d018210ec21e859b0236233433d8611225228c42a08a448cf728fc3ee899b04de17f421e843f0c324cac6438a0a8b370b5402e8025002e03ba16ac05d046208d4b1489d7018217f432c86470caa193c2cd8a3d05aa55742e5897702da0f2c3f481df147202444dc895085ab1964323823105a91676380885a885f09dc11b83dd84ba0772187c691231d051e21c843f085d0176ba08439087612c40a385bb07ba289c3088a1d0f1a185c4ca81e90b2a55742df896f0cfa09bc3ee805d062a49544fe81990b3a17f4b97867b142e150c3d6894d125a0c3c6cb89ce8b3f1294888459d87ba167c2ce467d87fa563a2cfc14700ba0c542cf867b828e16ec2fe8439087612c430b8611144e265433d8a1c8b3f16ec21c843b087a15042ab84b1142e44a42cf459d828e017418a85fd087210ec21e85bd0b7e16ec523897d1442185c3089255149226745208a010fba09bc0f4878d083e0664259809112aa19ec2ce8a328cf71e34137859525c60ff44bd459f8fc616fc2de85fd087610f449e895724aa185c308894912b625044a9841f03321cfc137878d03d2148c4a7859d8a6214bc07d86c10cf9148e3f185410d8a148a1eec1470b765cc450a414787ba051a2ccc5990b96185c4af45998c2e267a1eed7192e2a0ebc1ee9731099d148e47388df2d61133e2e58a2487bb10e421d896a875f1724b8c97150b8e25fa0a3c6590c8e1954327814707fa0ebc51e955d0b9625dc1ee899b0466496c20c873487bb28fc3ec843d087e0f749958611141628a40f391c9099d0f762fe8598875f01740a38a3f07fa17f432c86470caa193c1d7897704e60f744e389ef24b61c5c29197511335148e13987dd0bfa10f421f816329fa28dc995959d14150f76b1489d707fa10e421f84132c7a1cc4505899b0b1e26d40ae83dc875f10e421f83af085e27ba1d7c31524aa27fc51f87dd07fa17f421e843f062e282c9958415146e266c0f4878d04de0ebc1a894fa875f09bc1e887dd07fa53f40ae8c76828f28fc1d78a3d028e266c02e83150cb2191c32a864f0a4628a42ce84690b9625da2ceca3d0cb2191c21c843d13de1cd4207871f1dce438427990ee8a470ebc51e8147133617f432c86470caa193c308955d146e172c291897688d306141e58378875f051c4cd86590052191c32a864f002e1f9cac7962912ee275c51f87dd075e095421683cd078e27bc0c7927f13fe103c0b182971e710ebe0a3899b147e58a44eb805d062a17f40128655136a0b8420883f32a8a282a0a3c05d062a009432a81470b3e27bcb14909913fe0c5c50581f305c20fca0a3c6590c8e1954327867a80bb196432386550c9e01741d7814708d2266c2ce867b947a172c33d89768b3b185c514859f0cb200a400f84390c9e10f4b1489d7213227fc19d82ad052e3edc7dd84f31d85166e32c86470caa10e4327843b2b1e25dc2e4883c88d3051c2cd84691346185c5174469828e01742cd87230df601740a3859b0e46167430b817f0b7a496c516873108d227aa391c029003e009400b971f0c2e16fc4b8459d8b3a1bee2de958f133d16762fe82770c2e184c0bf8a2b24b608dc3ee878d0e2e07cc3d58a09270224922cdc05d028e16742de85bf0cb2191c2cd897f0cf705fc13b925b046e) (ReplayFast.packedGroup 6 0xffe4e183ff1421133e3f186c5259a4dda013c027061a0c7a21dd12b1d950eb6398837a86431134258431f8c92195c35b42cdabb2574a145c28305160b2e76382b31e1d0a2e141828505d205167d682b3204102a680d8f06814344141a7905e80f305741a8887c804f269421d8965099e27240c9802700f2272c14183b1014202a414489c52c7a27844c38731075a575c0ae860d028902a605083cd10590286050843b0a3600741418285002a0a2c7d682b11cce02a4049428b85160a3449d80791396146c26789c901420b341658701056620d4190831f053520d614390608e0310ec4b2851b003a0a0c00a80a9128a024c03d8e58814320b426789c901420dcc2128700814310ec4b2851b083227840508986899f269426783bf105b0a244e244cf850e0a0ca7489d52e960e841cf87370f9e098c26789e08d370ba47a144cf887625944ee85c5032a146c013807913961e3c3ec84cf13b620d421d896500f2272c20e892b124a231447294c30d8a117429a89d2899f10ec4b2802706222514138807b077a51ba21dc287050610ecb7a89c8887709fc28d802700f2272c0118283002a133c1e8843b138a1efc4f08987134a1e3c0f388391b1222144a280ef01a220b441b892d106a276c34d83870e623b42442c6490cae157241cc0791396133c1e8843b138a1efc4c381e713c21e3c4d2851b004e221443f8837124a20b44a2831113b620d63ed87a8905b03446ec482585d23bba267c4cf04fe1c023dfc28702fa10641bc470193ba009c32b83b30d36276c3488d9f21a91a6e03c89cb12760a1c0118283050a00543f48311085a26944a28289138a10644c380ef01a23b147698ee5059a0b2c190831f051a0a2c14d44cf8796133a28dc9e100f2272c20389a4804f009c1fe871700f2272c143851b138a0e044d284050316261a28dc02700f2272c1ff89a4804f009c267c9c508770a244d24027804e261c38b82870832062c1c040a993ba0a0c14283110152276a013c02713c102a64d286912b8e408417481311e1d009e101807913960a1c013801d00460a0c00a80a9099e2594135851b02ba063c1e6974b13922694306843b106e24b486f89db0622251407780930762034403d8e328a37080c38b807913960eb41e684230f7d0eb614382832e960dfc4e489c5075a0c5c0b18f4c899f02a438b83d12b1e01e4101841b04a70a1c109c18506fd02a638b828713ba1c7c4e280a112ca06141e5837e8143183413589dd0fb201e44e5828705060ef410980a1139253a41df89d506fe0654ac440a180f2272c4ee87d90142084c05496e884271e3c9448824828b09ac973843a81530a0c21195d081430ef4143837b105a0e0203cc93b050e0a0c14287a30c4627644c381e9099e104c4f083f307ea181c3c6825504ba1f243e083a7085a27241d483cd0796107c4ee89650fb21cf4135819301421c5c38c871d070205741298213106a20c4413887711961fe447281bf299a4fa48db92c901521a6c03c81450535094e14382850c46261c12989e081430a1c1428623130e133c20983f304aa0fd43e0842d07962594141825d0f920e9c4e489e1079a27741d487a313b224ec050825388222692050c19304d61cf43ec841f0f1a181c0f487ab29fa460c495892d124a05840af8877122a222412988e5299a4fa43b891b72592028434d87010d1a0a6a267c287050a188c4c3865b0c92271428d83f307ea278412a825f04c21f0421687bf107221f439a84cf07a2058c4b2487d850e5972267c287050a188c28d83f304aa0fd43e0842d13c21efc4c389c5081e1e8c26789d8907327843df8987138a103c32d86490506005494c81d52b1e1cd47ef82b11d151efe4e28287004e005438f89dd07a2063cb30451b938a0a1c1428623130e1e8c4ec81e907fa278430387bf12ca4e4c41c84230a351efe4e289e107fa0a1c1428623130e1e8c4ec887d0e2e1c7c4ee83d10f7e146a43ec9e10fba0a1c1428623130e09bc3d189d90f1a181c4d283fd03d25a9443e84cf23064d9c4ee815d01a20f444a281df062202444ed8551139921f63d189d903d2180c137865b0c921d5c3f085c70b7a172c4e689d512ca21f446983fd13c21cd44d2878d29fa460c06b815d13a211344aa48d3938a1e8c4ec865b050e19244f08735081e418c1a694fc90fb0a1c20984688f7f21f441c828705060a143f397392e961e0c1fa89c90e6e1d1c49e83fd13aa2714ada81992721146e3d189d90f1a1f74301826f050e238c49788d30c5e1eac8db87170a36277491c89c508260dea28dc4bd050e0a0c14287e72e725d2c3c183fb13921cdc3e7825f083e1efc8c8851b13a51e8e0ff87a2905b057441688e304de0f341e589dd232e2592416c26f105a0efc1e683cb139227744b281930b96070a4aac2870b1e164c2ad85690c2e27644c389e10f1a07a42f088cb124a25544e2837f079a0f2c4ee85cb12c925563ee840f0e81254e26891c292a31b5c184494f8e8e4dec0d0827f06220f448f881dd008a587a4a6c5cb2a0525261df9632928f0b1c36392e10dcd25061358d890c1a2214a8e88df03761bea49ec7c90f86104cb9283f6866b0cd41fd49198fc248a23b9c73d0326209c43b8915038653343b988e782ba4fe2466c2ef10c2220a44ec3f707e61abca4f4849ac762124a6148818aae)))) (q (q (ReplayFast.packedGroup 6 0x2bcaa8490b84de5aba2a4c6690e4a56fc485854928f126ae3e787c50f0126a63049706934f09c403e92d52b6d19fe33f962c82df185c0fa855d09a203b428a4017802e05ba4d2c01729e1268e00b93789343005cb50499f802e599a3cbc0170f2d137600b84dc933b005ca84499b802e34ea4cac0172c8d264e00b91f89323005c9b7498f802e59024c6c0172c89262e00b932e9313005cae04987802e56aa4c0c0172b2d25fe00b8aac92fb005c632497b802e50324bac017281d25c600b93f092c7005c9504961802e4d1a4afc017273d250e00b93b49273005c91b4937802e3732493c0171905221600b89269077005c936482d802e24da3f5c01722fd1efe00b917c8d7f005c35f402b802e00aa32fc0170cbd1d0699882890c934cd409343c38a1252c2148c70f0bce15ca0d3c1a7052201e400e8283002a0f0c4428943084619244df874112c2024c1d887be8c930a4444289430c9201e420c898300460054077842306820f0c0d3801d05060ecc76280d3135e3f2408e8e57012e21342268fc28e830a4444289430c9201e40138419130609b420989ab03ce270c3c780fd084a108c21383c3034e0ff42108639136606643fc883b124a219c48487b30e811e8e26883d68c731d1c31c83770f05195e3a3945e8c930f0c14889a70756069c03c828705060a142118fb3069a0c5c1a78f3713563f4c3d18623136e260c4e185850c0e3f3a1e1c1a705220a1c00e8283002a26a41e189a712e249acba58961076e195c188894301261efa1e1c291050626a40d38079003a0054324895f078626fc1de86570622250c04984230f7f01ec72b4657852226fc0d38079050626ec34884231fa1192632d86490cae19444d4895f12c5069e3df8311034e009c14b829100f20ff400e80151352257c049882c8f7f069c0138297052201e41438283135225c44dd94e912be0f0c20c89b312c226fc4c1826b077a1f7c34895d112510f0e143828307865d2a18dc49b2d910b3e1678a230b7a2862167c5c70b7628ea147c88d06361faa121c2b31edd069e1218027052e0a44143801d050600544d489a729d226cc4b8926b2e9625844df8bfd0b8a069c18880932b85069e01382971352069c4d58283050e5d2c4df926b12c253a44d9893905320a144dd86910fbe404c82a8eff10920b3c051828e8487009c14b829100f226a44ba842300f20a444d38283050e196c00e8649002a49acba589610f7e024c4a1929700f61cd4121497580f2008c00a89710f7e106407747bf85061efa4afc28705060f049354291910a0a423dfc1311cc50a460118015052225d43df80ef00f2108c4af429180f2108c4ba8079050e008c141926b1cc6257c6d6841505220a244f14291804e0a0c142829705120a447d882bd1f55210609e86f91081069e01382f1050e0a0c3288285034d25de81395c892eb25c400a801d0506398c442809292e3108c03c41a7873e069c12e87c907f525be048943892db17dc6d1496b807611124b4c2b70015259e3a394a892bf0a0c142895f12cb0af41578ecf05d23ec24afc283050a20544aec2e91f56256e1599012902b3b141598efe8f1309bc40a460584de1e222d0c6050b41196639e865892b30434b7e495784e638424aac7df2c4d252e13991dc86332aa495c4197832e0c623dfc3cb0f7d0cd60fb8334928b1a0ca4e493f82aa511a49dc19d248524be0d18d3c925714148e848d38a264a6a2b7c6110add136e36a84da9113005c1788027250121be437859290fb09bc938483984ea55fa40ac7dd18691e9613993ec8abb18449a2451b890a54e21ffc40f28790c7613591968523009c4f282c7134d0a3e148828f063a0c6c93943d7821a4642091c54d02450eb613b962480f3192432b855d00f10a2e12b842c82db09ec40a4079804e0bc4189802708420a1c00e8283050a00543f4816d00f2270c4a1892b0fba03f413a81af012620b414589a9052e064c72a8e5306920f5c4d389ab075a1e8c31189bf136e260c2e595428517005c0d7865b050e192432b82830ca253a44d9960d051627041e3974a851706543ee83bd0e7651c49eb87a52a5d01e60b687e90cb60a1c00e864900460a1400a83ff105a024c13f958f0a3610b439a81d500f224bc31180ef051501e60138287050a0b1c41c8f451ffa01e44fb4839804e00741418285002a0b1c4448fad01260abc14b82890a36400c1e289e287ff05b43f48027003a005441c83ff0a36024c43e894911a60a5c502840713f5234e141828505ce394a43ec023050a0054077887d1c62101c4694839804e0a1c0118283050a005431183f507e603bc3e4825d1d820e9c41c8297140920e60138411052e263a0b6c287050a05b44a1895912761044203883882db1fa4143828500f624ac49d816d1302146c4fb83ff0816188c4d0493b80e620b2497c28913c905b6208840d080e05b44c5851b12b905b614382850c460ffc0b6896c9257009c32d82870c92195c14186511386258c13f958f0a3610b44df8735134e0f1438f89a9052e3efc1a48fde91a7264c068894a9113009c1428407058e399a43ec9c312b2008c142801501de26840688e309073252c311893e906f4ce48ea48358d221bb2416c2830e03166c731451b850e11a21d6c287079a0eb21ffc3ff134e279420389f687ff0ffc201840d1355) (q (ReplayFast.packedGroup 6 0xd5430e861f05a649f46b885971ad50c960db83ab076e0ea4132861d04b61f441928295074a04f40ee8b22864b06dc38b83b70752014c132861d04b6186c30f82b7145e07741fe8b5916a22d7c3c687dd0f5624b449288df23ea13849688a5906162c0a15bc13d036f0ee41d583a904ca1f1c30e87d10c36187c0db815d0f060c941c383fd056e33e46818c9d178a0e94ada8295106247d49688c4706160c346118ac31a0e4bdc68442b7836e014c01882b70af20d5c1578e1f0b2e347a21bc54323490e1e1d487c704b610b2192c05300621f1c12d823308590b4e1aa8d5e836f0d541ab8d78827b014c2c2803080a719e451c82d3035e13c42fe861d027a06dc0298589089a4f5415bc3571c49014e029813d036e0d0c1a0815d00ae0b4c0d784952996053c8af96c71a8d06de09e84950bfa29046e78589069e13d209ec4950016377c27884e90bfa04f45208dcf1b7e174c37a8a10827b014c51c84950016377c093818b05a606bc2fe82650c3a04f42e98a290c9a54449ea82b7086e4a14155413d94720b4c0d7800b09e2187430d844d27aa285c3c2405385a606bc005849509e217f410480530376290c50e94cb0b2638940db952d1b6a11641ac813d0df237fc482886b064a0e1c6d284369487014c4b480c280a7002c2fe8a4100a6164a520c4f1089a0b4c0d7849504ce09943e3861d04b609843e88a3d8f0e28869ea8dc885a719e400582bd05a6002c333849509e213a46df8dcf294a224c4748a211b4e0d3c37c8ddf0e4928862fe8ac489eb532c6d342d3892a13c42fe825b04c21134520846109ea28f46e08a2105a528f615e800a89eb13c42268a4108c21f4424a87c70f02002c30e8ddf09ea049c0c293d5142e2d0227ac7d1092a1f1c3c0857d02ba015c0058ddf09ea0d5c51e44f5892a13c4133826504b609846e08d491b8e372428384f51b8529063e884950f8e1e0421a800b1a5634fc1ab8767024e29040c29250948312543e3861d0fa228fe3c393d51a7128f6278844d1ac23572169c2391b8a002c24882d294770d449484a39892a1f1c3e887868ac7462c45c8562946b18343008b8e945f28bc6b283531acd28be1aa835b1b79289e01f9487111506de133826504b609840db4a2386aa35ca24aca23052a1254053800a93f701140c7449589e2288c30e861f24fa0c8424a47cd8c8a1f324e3ca271bc20d246dd4495938e288c24a815d1b7228d40058a39145e1f4c15f89fa945f186c63049fb9a7e0d3c6944495938e288c14a85fd0c36030c2c684950ab627ec6304495892a002a4e3ca23050613c45078a3b147a11640058a3f145e018c42d89c705a6125624884951c1d28be27885fd04b6098451c8a2e947f28ec511800b031636e451c82d2947b288c51a83410c3a187c93e85fd0c36164cb0e818b1b724f5456e82d32b2228a251dc4f1089a187430f8d6d144528e624a84971a7128de0019492946b0a540614a3386ce0e3c1e94a319bc6123c6f34a179c1e12a42488a16945f0b4c2888238942f285c69c4a2da7c2187430f8ded1bc612aca568d2e8f0b1e146684445807e05ac90d84448fef165c3fb4a2b85da4cc2514c5fd0ba61bd427884e91c4a28446f642d385a6180c68c4a27869e0d746d448ff823a23fa4fecbeb0c022fc24fdc61b0c3a27eca5c89fd1ae128962e385bd1999288e00582b31b012886278844d1ac128762fe858c943700842b94a1994da18045344a17a91a37ea0dbcdc91a7206dc6b94a15837206ec6954a13852a2f4233dc6c50a821f8c97991eb0cf5284633492932949281e671854315650c3e39d87df061d13c62788a06941f1cc43e387d10efd13c62fe826109e227fe0c58b6289e3186c27889fe941704c4501c04328ea025a4ffc9ff0512280a504c019012d281e278861b140b28145dc860117652816301860d19dd280e278861b140331b463849ff9822180460b49fd86c2387a4fdc9fb1af20d3c6b149fb86c20d346dd485f8ca6191435c45d3984e164a27ac61d0c3613d227bc4b91ac113d62e9916889e313c430f861b09ea137c70184f70bbe3792278c4f109da13d46f385df8ce21af227ac85f09da13d46a984f11bce012c32586530c3a186c4fd947701e615cc00c8e0d241237dc2ef8e0e93f7002c09882bf1a69217e352885e93f3003ca3a45df8c3a186c2e985970bbd27de37b86f91bd6532c6d549ef9d823eb41748ec6927b1f746d9462986e65a7a2d3c73f0b4d15766c985391196235c314416f83ea157422c816e85170efc49e954f07461f0414549ed8de659da4f5c6b30d6a197a4f4c011003202e404981d72c0527960218c5293c74f646b449e190362d542de8b50903716fc40d49df822204544af49dd867e0cec1b693ee86cb0cfc19d836527dd26d64da81a50b6507fe0ff879f27de0fdc35882412655276e2b4848093b303449be49d78d8e26a24eacf01069e3b924e9c3611e99274613b930302fe0f724e7c5690b6508564198214939b0b1cadc940093971efc0ed49c980da346a303c6072b79271e13c80eb0c2e27164c8823893870e5c3aa49c1822a00aa4dfc3c125d526ee13b825d046e039e07080e70f7d0eb630981f5075926e69ec85332ca926de2ab8275258126d62d88d690e960cea4d9c5070ce251ea000c001001205a241fc83f08cd159e09f8566935f) (ReplayFast.packedGroup 6 0x1a442a485bf1a4246ca12dc00b0566030c12d800b1b02051c01f81b7065222344358441027a015c42682651a9e0bb41748dd71b3a1a9c68b890f1b5e0f548d542658016029c22e80c9028e110409e80530062187c2898264836f051c00580c9088204f430f84e909f213ac0db8d510566029c22e8265826212c418c425b80a600c430d861f0786382a0a0c55f028d032670781410192165c70681410192051c244805700a600c42bb8579299638546d88d6f0df21bd42e295be8283002c15980a681930504064805300624d2c701414180ae1f1c30e87d10c3e31cc0a0873102d30f343c141418c3a187c02b8c7304ca096c25f81688193051c24480530062187430d85210a3e0e1c23084950ba6515430b86370fba050431a8d8511ae238c43f867916ba2d643c680c904ca18743e883a3062a0cac6c48b2e8cf309bc132861d0fa2186c2e58d0303d220bc64e83a3062a0cac6c48cac8c6f34242e58b5e8c6b187430d87dd1b0a235c471863516ba2d643c683bf01930324591463584de187430d85cb1a0607a41df882f1939174e0a38489092a099412d84bf830a18d224ac13d00e6015c02980310c3a049c62f8c6b0fc24cd40488a8d0c2e20e45c680d117d111860a384890a420e1c22e844100ae187423084bf092a351225fc05700a600c43e3861d0fa2283c6358b130c2e09cc5c68c8103d23614471882f18a20f1c3c3449584ca096ca114387828e187430d84f3097e331c1c38d0308c3187430d8057141e31ea1c3c61d0c3604f403980530fc2172c41c8b5901222afa0a3c13d00a600c43e3861d0fa2186c30f8679028e11841e1850d0aea002c3bf83871c2a37dc7018e0f1c1a1d942cb8ce91a0612fc67c43878f8e19e43e8814700a600c409e877f0a1a011c338845b0c3a0e1c24a809128aa14e40b44495870e1f1c33c87d1028e014c018877f0016143430f8ab5092a15963b28523957633842a18ab0892b014c0188147027a15d42308679092a38021c3c38700a600c40a3813d008e15d470b86791c4a14342c1820900ae00f4098966311a6482c1018ddb1b4246e48d788e0870f051c0298031027a160c10485751c2e04fc2308dfb0c3e186c1e18e050a32002c33c8e250cc6143402b8d57070e31a43d785d31bb512562cb8e1e828f051c6f64435a86e221a06cc20b05da03620dbc053269600c20a3c1470c3e187409e8485295a28c20a3c6790f8e18743e88147036e1ffa0ecc5bd18bd06de33c8df30c6e19e402b82650f8e096c3e881b70f06545c0ee41b78cf2015c3e387d107961dfc09341478cf21f1c3e8877f028d05a630e861f13c1051e33c8df313ee015c30e861f0016198c3b28725120e1fbc51b814702d2206c5aa41698a82379a0a3c6791be6198c3b289f700ae1c9448387ef146e1b8409e861f01222b246f3414195b6172c5e2413d80a600c40ec813d02d234ba09ec1d91a7205040298031088204f469f8769028e15e40db413d808207640a08d39086a015c02980310aee34dc9fa889710422b0409e41698b02076469c81691a7d051e0ec8d3f086a34dc37b8146886b12140ec8141075209943e3861d04b61f440f08a3e83b30aec0a0c14103b10e1e02980310c36187c27783c31c09076621a8d388283076421a8140828f34bc02084948283015c02980310fa61c5c335838702d234bc02093f526ea2234449886b117223a40db85791a6e1bdc39384950eb205041b883671a5a34a42038e1a82831d5c3ec8053006215e469b82650c3a1d048f685bd1a22015c30e861f0aca15846398b8d0282050c3c6852304de051c63e830d186506de38b838702d234bc0208d250b1e156c0db86f90dea172c24a41698cd6014c01885830aea349469b803d0dee04fc0b485650b2e342c509800a82d304fc37b8057118222e4410890502d2172c392438780a600c413287c70c3a096c3e88485070e34bc2c181db0fff1dfc9ea438788820e1a3e9cd3f0016284c061478583d25bc231bc7650015174e02980310c36106430c42678c2e1aea130c5bf18bd076613382650f8e187412d82610fa2174c0ae81d90c6e121451e463784b609942e98d2b04ce098431b8a151b9118de01980570f0a36fc31b87ff235a1f4c44f8dc68fa7014c2ba80308c6f00cc029803104ce099412d8261056218dc02a8083023637246e2811d1a92143c55a85750b2e371a3c2c05700a600c4336929f1b8e15dca658dcf0dea369a2e9cd6504ca096c0f08053006234ac30e861f0b0a160c2e982b12d6635fa37ac6691475174e13382650f8e187412d82610fa21e0c51044f589764f5224ac0571a5e481469f41b78c3a186c69494b91a6d015e02b8423036d0e1e0058485093e28b202bc67900ad04f62c28d2480af0e1c6f0835b1c4a04f46dd8d79036e0d04029803100ae357402482311c46160c0ea8df31a7e12843e9438786ba04f46d483611ace05340db834100a600c400580571a9608c4a9481d5057e34b20dbc1b7070e373c24a835d1b7913c601082e2892b06dc1c38dcf00a600c41b08d6500ae08cc15b8d48870f06dc09e8da70682211209ec349069a04f2169ca590b7a297209ec315027a0b4c1044325801e4ac2169c053006216140db8423069e373a15bc05327a200c209ec9c7027a359a0dbc2b7144606dc09e8053006206dc2bb832512d2))) (q (ReplayFast.packedGroup 6 0x23c49a94d6f87ea08026b6c36d1a4d156627785589a8b35144c448a5889a51522acc5190ab22294a294d6b8b9653726b3c69f015614648c388049a47050402981cf1a45323614b8c8c8fe316fc65a40838f7e00ac02d81dc806b00d43f880829acb049c2e58b109ac70b745e884c89abf06ac3a983f180a60fc4ba742918522163a6aec38704120e026abc6a30d79354e3a381ac9aa30d541ab8f9c8747314c1d14d4f98a649ea639c26304b20772635cc7318d5352e35187a09a930dc494b460581a218126a3c56d0b65351602481de9a7f1f7c3bb4d3d870e0f0c2c749af809226ba5e4c10712852d865b0860d0c022f2269dd6dd2399320e02b80c38186320a0bcc179005522feab888bf28592e365c684c89a73263c3bf4d378cde2d724c9c0e113250f9e35783e69a6b4edc5b285c7167d1646a1d85909a5f05444b0479f8f3e4faa696c5490f4134ae8f286a72a02187a694c043261e18da692ccf9056d34863f396b681ef111407b4d1f870e487268dc6cd184d2f4600c8bd09a33000424143e787ce0b7a68bc4d523212536139894c9a233cb43b38f2e8e1b1f9c3864d0b9922355466a4d0780d60a92681cc5300ad33e63e483e3074533be30691ce99c704f41554cd180ae04f462982aa998f0e5c02b4c9da2f218a493e49b5848226d264cc15b0055323e3518c838f32197a640d3630e9e197a63dc60d171531de238868898eb19c4a4d455d8c121572639d22d1c5a06ec71e4c6ba45a38ca632cefb0eca3bfa630c63508fd314e3a8874d0cbd311e178802705ae0f943df805285a751241694431809610c261ac653067d2ae68fb8ab898670bc401386db0dae309e4d094e28d5b1ab402b4ab98a9a2ae260cc77b0efa015a5a8cb511dfd305e353865e9823113435d4bd1804206b25e6c7651e012f0ea5e921c977b015c1fd82090ea92eee178802705c61afc5c64bb3841245c25c7c3e5017233ea5c6c3e500a52d762a486b6957f2afc5ae91070ed243fa5aec7670eda44025acc277046d2d4677b849b1de1122e6ee942721ee122c8724b2f8d7e34ca562d0052026126c8054ac19ac2142c1eb8ac09587035c06a8a60958359542464abfa12a424c3b29090956b152435e460583ce181244ec0b1113a0b72556c0af01dd2aa63aa8548952f1a14b954a6984120e7452ec5490cbd296612f82590475292e116822300a529260d68052948f42541b08f5e948b1cb41c14a13942643e2521c04b0a2203ca520c1d7039e111251fd46523d128f622280f2947752a431e866f131d1ed64c880528bc3053401545a5826604ac02945a391b6235c46288cb0b4616943da82490bc128e602f94d2946f1efc8ed451b8a365412518d6ff024d17de4ce85f6945f4dec49a4a298aa228a240cc7970be5040609f8ac10b2e040440c4a2d82a206b2514c53b1931146e28d85431805288e5118f690aea3db2511c5830afa431a510c6bf0b65287635394f2942f1d1ca8a41d983b2049a50ac0bb016e09a2470c73d11c1284e1b08f78941f0d84880496184120cea2f8c9610a7625842a88c7489cf17c435684e691c7238c5374a05952e150c647456382d6154cabb416b954e150c6624037827e083401b8563103205aa4fbc2690b191fde2478597027e1bdca2587f683b3171c0ec49ed92ea00ac2b980e3133a136405f47838fce1e0a4f4c92d00a52796096805293930a2449a49c7ad760d841a69086936326c41aa83431ea926c67b3834d209925a626c85f492c3318c2a08c5c926b543460485bd180924ce3068601174d24b60fd892783ee00aa417c7830e860cea078c04903960744222882f01e2086c0a049078176139247fd10b29fd238e5ef865917c5238614b83b3233d22de4ba81369147067c029489f84fa042c029488fad02588a145c32b08260a2a422c5692a9120e62b48611282520c695e9311259120be0d3844500922584078481b834207723ffc66d29491fbe444830880d701ac03380528fab097c8fd91670daa14d23e9c03509f223fa3e8c3eb00a51f1e02285d28eb31b448c885332a011d0608b92108e4f02e4029470d8e92537a381c691077a1dd237ac27b03e6105411b46e380a626442e9467f8ea606ac0b396df005625d40fd80528cf31f3c34183d708fd000600089c88c77000462946378002279231ac0010cfd187e00089e88c3b00044f6461b800250a22e9c001253116e600096da8abf0004a83454980025baa00bc001002d1486000948e8a3f00046e544c9800238aa25fc001294d125600085b888c300045dd44458002556a1e1c0012c950e1e00087028653000496f42b78002596a134c001237d09960008bbc84b7000460c420980021c320dbc0012325054e000815282930004493414780024db20a0c001256504f600092448193000449940c38002228a053c0012339016e000814880b3000449a405780021f52029c00104d100fe13b8d3103b900c6000964b2529002e02289b0801314cc58b40078002272423f4003979a2812000c003000e0004104400780a600c411882b68007000402994608003014c018934b04b603240a3803f001606dc194888f116e225c4288821111a462c44c80030282110409e805700a60acc5ad80a71b02030c28c846508ce001c004805b00b2000446884c9088a06bc31d81e90bb6353c06885590dc6) (q (ReplayFast.packedGroup 6 0x40a652a85bf1555407e99b95ea905b3f044164dc989f237222ced06b223e445c2ce9028a03b34b411b40d98cd6036280ad3751d933b2480a95eaa0373ac41495015abd20acc27791188523492c14842ef81ae0bba806c46d09a6197a4f0c54313c11f4e12e87d2a01714cca41500785221872802c5ab2b35400e29d8c1a9fff26742fd4a5794ae155cb5c4b5b8e62164a115c35b16b50886115822100a53ff6b7093d89ff7190494e4b0b9616049a7fcc33d2a6a1182565cacb0a8633fa7fac3bd07622fe27f2c53918353f8e7e0802a9fbf16b42584fdd86221aea602c6cf0d112c2e1de8b0a8b8330142e092ef15ed17062e085cd15e52a366048691180d294652885bf151931f658a85bf18f909861308b0e9af74c148b745e58b1e164c6bd85e529a93f3eab28fc182aa05440294fbb824e1a543488c628d5b0eac59346a98d521ab27dcc6a90db2309a7dbc5ed0b153ed630893969f635774a9e853b16a53eb60b181c499bf57dcb404aafa3ee2abc2a18cde9f235824ad94f8da86a155c2a08a8a89e744742799136901b2034b644f87856e338a620c5bf18813d467a88e169f0b0534acf467f8cfe0a1ca744a5794b6150452b4b0b87662c2a7b4c7490a913bc63be8ef0892b4bf424a4c05980a2bb42e28c089ea73d4c3584eb180823ac2795d0f51e46082c7cc44f389e63c921f5cf2b04163e7a172c3eb05ca0cfa7adc75126413d5ea85886e9ea74ec48cd4eb1807200f47584f51889a303a7a6c7c90f821dfa440c88118253cbe79794569e831f3c3e5871512fd3cbeb49922e9e534cdc86e4f1f8d261a545e74ad387660ef45698b2316362ca42de87889e3b59ec28a4a6b977e150c53540379f2e3c848999143006e44f278cc97f0a693c565da8541175d3c4e338850528713c3e5da8691176d3c2690c813c9e0b12446b34efdada630a277ccef906b60d247ad4ef9a0c20d347c04ef3a6ea448a3b0c6650ec21122778c77b0a922682775cbe90b7e2b9a774cb6d17e210245f047d384ae08da31cc49d0fa503661ad80d8899f150426743cf879e18e24cdc0791335395e3e18e569c3f1a9470f4ee78622549a597d537165d277638489dc937701e44dd453d8a7a4d724b4c26f233121163cd88448b9f1c242e741fd83fa25a24f5c1a713d53a5e2a292f29bc71c446f141a5834a3a5a4a2c06d12891e9e3ed87a69dcb1a94b734ee18a724bb276fc7df25b53b7620f926882cf1d4c0b34ed784ee58aa4bec07912f925c6a9089709da714cc9ec4ce19da6150c67085cb16893b4e52a85cb15613b267f18fe109de3b22448d09f112242ca768c83b0d113b36b5e90a29d970d6c1ae8f709d8f0044903461f816a187a761c0b5017209a21e0c3c120213b062c785930c2615ca6a8cd51283528260088a0887470e8c141839e9d6f17ec2ba85f8931754844c54e879b423a1c27d8ef09d6701e44ba4eab82e20772745c1a109293a1e6d090a09ce73bf427790b4972b2e545c4433186620fca5cacb95175539c66658f7d069a4172733c7d90e3e1dc272fc3c31031396613c861304792e565cd8bad1aaa2e525a3c58b02a61312148c2910b2500a63ee80290c5d1fc63f885bb0b922d1a3f8c7f1166d320664080568f1310243c4489fad5a09f4035889f23d1395e14187c918a60322517c935145e1f246404e5580d647a2696c1f51a59394e10d93169c730a5c7e64e35a7b212d2716c3cf0eb9039e0d380e69c5704c473f4e258e8e385a0bac175030e00aa696d74f03e634b270fc6710a0a1af270bce170b7617245794e1d9c3a0af415d8e889c3b424c15f8e769bd337a415e82af1fb906060c081710055386e252848f21d138660fb897a9c2f2bb42df8c049c2b47bc49a4e1191464efc9354435807210d2221c4432199383e95695ae9c1b04f41534e0b820e04244af4e05a9d24f649ee40e7a3da039cad44e038efe1acc35a898e9af3519499049e393c653a268dc4b91af2076a607caef0b7e303a4c3c6cf1a3504ce09985a5130e341a499c933175a180c6694de99bd23f02700c079047a08fc022899098ff31fc7434dff9c6a0ba47334dfb85da0b9c77045eb8c9a37742f5802b03ee48626fbc25d017e1faa06dc03b01b625aa6f9c2ed1e5a0acc7664ded85663ed2524c021017629226f5c9910a3d37a615990929bcf0b9c8138e6a9bcb571c294d5d5204e0bacaec44a389460b9c2944de387de055419f4de187f207dc4b083f49bbf407c1748f0c9bbb07f40fd87a09bb736dc6b24dd9a03a0bb41738ede9baf0accafd4dd38c3216226e7c581096137364ce89069b97062c4cd4dc989d63c7a6e3c38127760cfa5e4ce7d057e434212dc0eb04f256a498b813704b62f226e2c66f1aae3062524c1411491370e33884ba9b8309f4ad481da9b7f576471c4dbd85d240ea6ddc4b92ac523fe9ec84b88b3f23fc2cf9745221e1244891459fac02123c2cf4c8d991a30ea65accb50b7a32e224ac4952c9e197a6dacee505d23fea6d8d01305d23bfa6d7c0472ce536b63a786888f631afc3d8964f0e9627aa6a3c1a51a8d31de3a78c769b571864119858e9b533f0c15990a29b4f0af41578ff89b43584c85f84f91df9367680282e91de1366e33691bc9b2719c4a1c4d81a2460acc7f24d7f8da657da6bcc06d0342120a6b9c05b02a6163a6b8c2e10172) (ReplayFast.packedGroup 6 0x1872156d0eb028e09847318b130de612ec2b49443137236ec1889633061a040c1524221a0b251520dec2ab28560a9c18082210205051e0de8261028e1cc41b781a7055a398c0dd83af1c3a0de419584f50c5235a4589857b0aee2c7411f462984c21cc49ea84bb0e62160422a8b63110a264227ad25f0eda16f427a8b1313ea15dc56e82bb1d4d13d656d841116bd0ebe0de8261028e1cc4314910a837b398c8bc8261028e1cc4396873306de069c3fd81bd096e4f545898d470ad215dc1548379067e197435d890d2cf6502c15582a7232a0fe4007801906162ab46d142a98826106415441bd8e6215ec58981bc86df051c130836f075e4734398858709e90ebe0a38e6304c245e439885870afe12dc887414784c2051c1c18e63055a2b4c1d78261028e0dec19583151c3a18f40c5925f0b7e2b846b48b132cfe15f45e48b1d8d76142c25d89b895c32f14684894119592b4e3b4876d1d510ebe731814704c20e0c8bc863d028e09841bd87fb15a612dc9ea8b1328762434a1595b10f861f241d7842c95a718f488447fb85f63a620a3c1471cc50e6e2e485cb0762324a197cb1d07662d02196c0570c6a1d52154c427084a38c400c820100d5051e1fe863d055a098487784130832109c2128dff03760dfc3fd839b065a0cbc2228ad309764f54ab18d4113ea5a9c1548201028d2b4e2228283009600ac442c06f1b750cbe130837f065a0cbc1ce82830d7624345ae85490ce221bc0278d691a82221403782a9028e00ac6ee80568ff73674a1d8b130b1e2b4c9ea88a515c21fec5b44dff84c20dac6ff91cd221537fe2128419082637fa718c2ab2432338a6ffd1790d762434155942b0032006c03582012222273c25b93d49b3b36742e583b1193d36765b283b3164931ae62983a097930aec487ce3105da37fa156c90f18d619bc5e482ad1cc612eca93947d1cf226e42978fb0855b36741308e63055a39da5e4cbc90d75243e6ce890f0706098284ecb3f0d222d026cecc6b04c242746ce94bb034e398c337947d09761f3473c89b920e23ec26cece6321de36c435d8bc91b3a127c25d8b3f0d221cc45a04bc98a1a39e43108bc8a13b243c84e90cf2976427631e82611cc643bc6358db113e21d945b28693213a2d0259eceff1c660ae4762490f967a398c8758c6b04c244141568e770092062c73195e71cf212ec4dc8fb11b7614bc2998680855b1a9ca4b81b1121e0bec00c864105160ab2882cb3d1cc643ac1308671036239dc0c59104967b09841b58e6321d631ac886822f220a12ec9ea91cd162645e42bc8569214e2cf45a08b3f15ae180c34890d0a21b098473190ef06d60ddc8758c6b068236c44f8876516ca1a4c88486bb09d236d2884d1110d7539967fe84b898d74434130875d1cc6172c884911518d60bb41748e1d21de399288ac90d0d76398c2859116a21b09843ae8e63221a09843ae8e630b964454024911f06f6053435d890d0a22142c4428e7909764ecc4dc8530a23f09843ae8e630b9655f435d890d0a22445e73c84bb137236ec9d99195054d44567318261222a0dec73b86a7292e0bec487801906560a9288ac2610b921d7473185cb06820dac35d84e921de44446da50ef8d4e43ba73bcdb1057e39da889cfc1067d43be209890e9b6b27c48778d9d0cd2224c47494251b6944462be844d221f2c4c9ea51058afa35f45898ffd037b12e49ea41bb837a06ec8824ea985763aa2886c57f1626442e84e93d4a2131aec3388511036231ac1748e64a20f160c1c15105857a393a877cd9d2be227c2876ced324f943ae3ae826092a718444a94179831a05e2874ca810b96293a86bc5431839098686b82610972398c780c30d27b131966328f009cf3430415f8e78a1cf0d74847405982560162871c34306ae421a870c2ff2aad437e1a790c2a1b725fc1eb4c51876216fc62850d7a13a0982867d4d90b25431e9848e62a13b495c35d4443a18e110a591c551298928c61888a8684c309845188e0f215a110a518c261164628c48634e7f97fa2d041dc8b0e964709845188442962746d48bc85b10b661a14a154261962609842218d211c2d0986589844316460a24690826096472c4caf08b13164612ac25390c0964739fc2528e789627431c58996d516464272589cb230fce5b543c3874716252c8e3f396d50f0e1d1c59150c785765cea85acd41054a4f6415381a92c9d28c61448a30a1631b1c99f50ad97fa2bdc1dc8ae6962742b42dd8b12a15b170c1d88c5096470edc1d58b1d0b762c8a852c3b707562ba2850c10b2a0105560aa83f8a13b31341d88b0ea12f1fa43c85095a1220d7486750839f820cf2840ce8701ea41d63f387909d0f0a043f3842c8d5b2ff41dc86ac9b433a1c6d0909a9cef39dc1768e32a0e757d47ea507192fe14ba16bc2d707e9249e30c859285af0fdc16b89268c8f191c1a6836120013e7e841834d1f3d40be3be8387205d41b691d8532a0d70114772506981920c2280dc1f319f53f867d8816327b53ceeb02849922c1212e82d834d1ef1037e99b901b109657a479d80df014a44641598fe0a0cf101c957506586ba561282fc0430bb61fba82cc54d05a52b2e3598d38957b2b2c2a0855715793fb68a482b31fd9413e6b9886e92a3192c9238950a0933abc2778f76a08f0acc881503f889a3f72817c7a11831)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25256dcadb174a16fc56b513580c6216a7ccd0f321ee1d9487c4aaf8a664f645574eb593822f064bf91908b53171439d8195178216a268ac03d00723ad21afcd1506bd1eb688b87ac91eb44d481d914b11ea3e628adc9df23213e16a71852e9eaf3e147ab5139985e0a5c6264227844e08740a05137808a075404a51338026518a896c70f0b6144ae4e08534952315442a98a90a24f171c2e48b4c9a2f00ac4e08d168f5f199c3d7499f9382267c2984f558b123d542b94001844a0002892c3370e220fe2891c209272a464288bc20f04223ad27aad5750b25212e425835b06923d5282ec07b0ba13d6613d899a86bf445c2a5915a86970d2c1af835120b90d2e7ac834b1ef937ae0c38dea960716f42e58b029dbb03f476e4f9182f23572747cf910a96569255cc38f28b52abe298852f022a573a250cab9155d127e12f8259046d0dbe5d585bd174902de05b949484530dbc11484a1093e12ac74744a1845244742508ea0994f0e441c983ef2e9e014a62acc55194e55cc5d64ca7881e10046534d59a2f235642bc95cca24333642078baa93872c4c4e1511f98ee15ca662ccd70a82331256dc5c90b762b6a88dc34921093aa603c84d11e323aa490c5119957a1c7c5645027a04e015a4e0c1111381445e68a915d196d445629a81112d09382ead4827d026e382c0ed5111a7aa26b2794cfc1097d167679493370b3929962a08a64a21f24cc73050b5a202571a2dad0b50b6944362ab8a86a18f431cab44229894e12642528e92843f08a410f8052a04f04f436f4ec98e1e5bb2734d0271cd136fe2808ec909f213ac6df510b8fbe483469f5109817e1afa78bd11909de3c5a1f7c05307de420a882c66d0cd6199c8924f099e1247a2880c34906ba39d415f908ca1df571c7308211059943ae15f8e82a1d306842da90df8f8642d286cc6910dd1422e139971c9e6b07d42fa4deda2e20cec0cd81da9bc708fc91e88ce8143422c05045ef854e341c6f1813c82af055c2f7440998e22e2c2048c569adf16dc4e787c91add131628a858b0bda13122f5c5eb1df237b486b45eb9df20d6c79a43f580f20fd41f985eb191d37b61a68deca1af0acc79c4f3586920acc79a50cf8b1e0904b9650c786ba55aa845c35d0692422a85cd0b906ba0d2484350b9a2020d3c82e50b58f921f3c64049078d4a241a832d3b122f20cba82cc32f22f24652826c6350cbd284e8328a12a083538c4b0972c9997332c7ec5005a1b2284c9ba4ff5a2f212c27a7c22514793cb6320864b0c9a233c6a746af880a104465344f1843a494a1f6c6af07da13c425f45fb8f2e17ea5d1c54317453aa612f83f293b31da43b68f3286b309d44ec43479d520d641a38f4e9d533e0c1a290628e4f314c80840b5816a1c9a2a7c54f024e0ecc5ef4e9981da03943df4e91888a316273bc14d08c12b0e9198ac329dd39ce0c9893c9c631e043a1874513d538be8c89071022a120202ec7dd00b9387652f854316ed37fe5b9840917f537760d48ddc9bef09d437d4ddd822a55e26dac609005136c61d0839f18a6098c3528df69b43098c6fb4d9d816e014a6a3cbfd16220ee45a64c0d8fc2229a516cc0d0a8629da3e8ca2d0fa100060bb821b000200aa526c27504de2932585c411080e2e7a356c6ad161506ee2c785ad037534ce13196b482031bdc0804d09a16e1d9485c4cad8d2630a264bc86926c1324e1d98b1e97f304f472a447bacaa11ea5e4cfc106752f1686f904c967b09fc3f4842c855b06846b4964f0555099612c92c480e311cc0384147855a051c910827f23821f9c91582651cc5110e9d88a9c855b0ab40a3827f23e2077c2218e15030a0a240ec4885910a38ca48fc2d90611221615f8efe8a9f0ee41d58bf8855b051c8e090c6828f051c22142a995ea09861de8c28828f09843ae8147055a3bf49988e0f04c2398c85a8b13061615b42b490e90a9e221448f84b71ad215ec2be82a90705247e22e846b167a1a441de891f15e1153e0a393311cc642d418590e9055a3bf470784bb089a56ec2a78e78967b2bdc60e807b04e24922156c44304c21d740a38e0f24ae56ec18890e9266209843f4830d2c6642d407a82ad01a62dfc2e58acc963b4cdc84f4ae1a7ee2bd2569cc15077a2bba442d3a9077a2bd42ab8a4e8cbb435c54046299fea2bdc1d98ae889eb08bc07a449d98a60e92175cf2d21fe0bac820447ba8d611ec699868307490ebe8f28dd8873713a435d432f8dba0cba1b7d11b06de3a9424d8e9086df12a424e9122828f051c221432f822e0c2215ac44d0d790ab659e8e2f05820ad476742a38762325a0ddc58f200a164a0a3d0eb028e4f5473184bb08a6113425c93d924fa51ec2994147828e069c13081bb1cc62c4c37886f30ce215ec2be837f055a35041518a68855b06ec7318b130afa09842bd83830ad215b415441bd9ce642fa0ddc1bd028e398c58981bb06de43ac13087fb22f212dc2bf8579091a0ab4569839b16810ab61a08e771b6227c46d0836b0eca36d20ddc261028e398c58981a7037635048e694eb0ea635a415186d30de629a430e84bb137217b490b41bb837a09848758e63162645e425b8d470ad2123415681bb065d0ab63fd82a91ced06f61568e63162615f40a382ad1cc62c4c0de836f861a35020dec261028e0c442bd838306fe06f4a1d868507c6) (ReplayFast.packedGroup 6 0x3d40248f4e85af152482641ef83de0b5c25d83cd096201948b3877b0efa19bc24281a7078e0f447788b5d22f23b1c92580930c6a11c4a32830d23ca173c2118043098a13a428485770b3a17ac1fa8eea85af07bc1e882d703de121425d8ec7249612c48b38f4d29c63b9421183c70fce01948bc90cf0b1e015c69e963701265b2c2b9886f1d82010c29981ff1a5617445f284091ab10b5e1e681ee843b08740c741ef85ae12ec33781ef090a243435d87ed2a4e06c4274834106e60efc923831308520f2c197830904be18dc18283f521610c16054901e85af12ec0f7836903aa023c04481d70bce069c48686bb0f9a12c430f87cb0d4214b4a40846b060a0bfc21183c5105a23c4b9682d713222ab40938f8d1f3202a4774452d8962520c296904e8c3f12ec0f78369096224340ea808f0112075c0d38313078a45e430f802b2da212c48fe8d728bcf0f2c0f783698846037a0f7c6f103de1bcc68f81ef06ea1bcc1c384bb0bce27ac258806508e218d41b48577079613169258093008613121b4c6f303de0e1c2f389eb096211b423884bb077e45e4274837306d20dd4242858b0a12144c1e58ec7061a47942ce933105a6278405445e789760efc0f786f30cde0dcc1b48375070e12140d394650d7a305cb3d8a5d248e1524258846b0b560d041e58ec70fe617442ce95bb19c202a22e8d01507eb460c4f741ef884612ec258806522ce069c21483f50086024c0e781ee87eb12ec1868d2b085212c403286f10de6459c6e385d1011e0f144cd85e70d661ad41fa89611f82082401089eb08da04621fac1a70b2634f42c796c107ea247c19645e7a8e6179a2e8c4bb061a34ac21484b108ba1bc437991671b8e01cc92583d30ba20e4c30e892723763c42493d473067a407449345d1ae5a278c09386491bb22b9c2e88be883df37ec2898445005603bc0f7823a8c3f008430f87ee9b8f12ec1c083bf0fd20f2c763924b08521bc418691e5097e082425893ef00ca024c0218dc70bce3c4635986b51e212f865f88b6d0f122f8252ecd5d0eaa2972554c3bf1551419e05681189997379c2758cca9cd31e3c8334dc9852e48c2665c2e71cd11676665859c970f398416695c7216a08445c38b6d080e2e4a2f3c1bb0b26179c2c7446f801e006c23744f39b9213ca813c549204d44b686f912d1901401680287269e5b4c84796941ea23f4e3c88f8cf2a30f02244e54aab8b7a2aaa559c60d0c162aca535ca6b2c5d29b6531860914d932160c2917e9403264464c45ff940231b42ff8c84a2cf53948bf513fa36a543a88fd38f0c162f4a870d14721ce049a823d0b90442431a2f3c6190bce0cb2811c539151540165348d4e9d873b0c4af4fdba08e3f6a6f8d6c909f237c23d7c7af21e5336e2a185bd19b53c5e3ef87db17a5263e6db898f057a37266e48f169cf339e415d82bd1d41263e6db82bd09e51e1e4c787869e23069c25d84b10b1e34f492593d920453b6e53585b29d9712e475a84829d93127c8b3494d87762532747d0df2a313966b048e8e85cb02e417246b986221ae270ac1f51cb105be0d3816e9baf03949d64d71882a4d7a48fc6a31d911aae087891e860f1aac18344e78176139a2f0c2870bc1305e1428c16945f28bc70745b9803216e23b9d5011ae10d461da8772853f0d4414f4bbb9c2a383a560cbbb05c120fe2428ac0886710cc41f4133850604ca534c28714d1269e2aa89a69abf17148d0484186a22102452c8a527a92f2e5e58f1081bf1aec22680de9ab3375c4f740df81be1aec8bf952c81bf1aec289850d0a1213a424286170626243429984bb0962520c8bf8ec70b1e16ac88f842b085215246af8d591c420e0406f8ecb015227bc5328abd0822375a765d0e11db5037e1a091052162037c8024d5f87a6357c76580a905123e32765d0b114263b2a6afd28f21c2357c67d511f8706291c7c6913e899b02942665023a23e197a80bc46f1a2d3c0e80b82e91e053b2e53791871d952f2e174902286730ce45e986011795461e77e91872e522f9a8cdc1270b962b9a8ccc76d0ed20bb4799459d9bb21672884ca472552457a647cc8f277111be237912aa163536c90f4bd9a1625c745ec4a6b84ba098c8844a6594d6155c5328a6aa32f345c2415193932208f28c3cbf10c1a2db2795c011247d06260c48177005534364559528867318343018d0c82ab0cec0aa83388f5b1eb47955183abe6375a2d7c5af00a5422e9e58dc69db70fb402b4881910215342a58a7e9a3336745e89684896f489425b94171a3129361398a4c81533b6c0544307860e54026cec9071b3a5a126fdc1cf011e28f26efcdfb1bbd3b6e17682e71db53b2e5738bed21162f9a523cf831d96291a8a5c08f011200aa6f8c03b1be1439e87383572e0144fe8a38126924f4fbc4934463a2963c8c231913ea2ff12c425d806524c5451e8a3917f2b05439e8739700a2ff1da43b6914ca2fb323c1fc4f8386aa0d4c1ab8f82868f049c1a39560a1a336841cf4d099a1242ca865d0d321961d94868516f9f820cda507d743141d442e348910aa27b52042d847af9f2e44f409f8f210f5e4512255ce9f229212ac8a1516988da1b64297516783e202fa72fc64d1cbd45961c98548941f283c7be510da32214c436c848082b31c4c0ac8eb495232a448868c62a2c35c8c7d3515d9472)) (q (ReplayFast.packedGroup 6 0x302c5f98d5517f50dbe01a831115c10cce2d586830e161d52119c3c5054d087e1198eb3043d03e607c80568337066c755427d873e3d6c93d4253a3ca14a20fdcf1f17561a445d440f79e520dfa073d06d20c9038e8a482bf1d3d0366a4f889d0ca62f22053d4d70705024603c917c8117563c2da40858606331a028cfc10b3900d60288131062200d412980510116021401a817f04fa04c442f405181ce00d60488131006900fe87590f6806b47040488131028e00fc25d8091025607ec03c803f04fa0c440718185039a060c0b98445014e257c1e8830b085608a401a80510ef245c42818ddd01b23eec6268c2f0be20a5c7f740d981b21402028c27d062203dc02883330bde440207bc1271f76313462f8c2f03b213ca028c9ad126a102c1b74035807e08a41e880e303f601e40e6827d012211144af8051030603dc274812b030a029c0b981af023600d44da877922e2571c281d1790ff635ba01ace85006a4372071c27d03b602440fd80791fba038c07487be89e71f8447041fb812204c4084415782ae1824382415798f631c2084c423028d02460ab84f300f2024413181070212257c096926e8123140c0ab84f304fa02440cf81dd030a09f40cf81dd00f2228c0fd86ae8123140c045809102ae24ec279807904fa0c44ac7842d01061f1435d87cd0042345c3be818506f24a2c39981dd067e06c435b825d26b51df63e687ed21c244242f846af8122022c03c827d085a0c2c3e18f2d2481196e32d86af175a101c5cd465b9bfe302a2cecbc92a6a2582279c503011613cc01f83110cb6098c0cd81a103961aec48687cd063e21bc3df8d130b39196e13e89e48a07055c0a344f382ae13cc281461f855e3f9a2daca8d0d2a32b2281d31706220c7c2da44f384ba09f4a10415782ae0c441e883cb0fd9055e28183cb01220f4418883c503aa00fc21190cf1f7601e42c985fd0b1e022c04281cf04fa04b418580531ae6507c0fd8157099213cc2fc861f0be2345c360865b17c62fb45918b6c8cb73764afd8ed50932315230fd1450152196a2fccbe51862313c14b89ee8b6b07ec20d424596d62dcc5bf824516dd140e21180791c151366337877d0ef62d72199cffb054d0b3e3e487c11a6d03669ed840b0a3900fe01f817f01b20b3c09881de859f0c4406c803f04a7099c4e842178f7e257c0ee403f92de04c44b780911b260c444b780910116021406c803f04fa085c2c1850303ba098c0cd81a1033e4434167838304a60dfc4c0830b0f350b3e0cf81a1033618f426c8287066e26041ef8a470be2438210bc96f0122115c10b81cb0afa0b3c91387c3034e16d2167c96f042e061406c803f0622024431e8085025a141488685f9050e0b3c19945f992de0214048812d221a036401f8311039609f4029818503f613643e688ce89b318f44da83338c7a0ccc7dd85f122890cce8719630842f115c188896f0122022c04280d9007e09f40ee858d033606840cf84d904a60dfca1d8333042e27b226cc25d034e1efc30f84d9281617e230fc19f048206840cd863d035e15cc32696ad1222076430f49118c7a271c9ef8910905b20b4b08497ba95a46c43a7922692df03640a349278eda454a488d16106ae584244fd19529220cba3cdc3df186a53ca06cc79b02621e6c04580d9010a09f40bf885f8846266a3cdc0d902fe09f40ed842313751cb61ae91548e0b182c5c940d981b20754211807903061c142268e0b039a09f407b470581b2108c0ea80791ac2382a32dcbe30b8e0f4409342e3a82648ec171879b0be5036632d827d084601e406c804b1396038c6be81db033a066ca0b83110ce2358442f94671d9519e68928dec8cb703646e0456dac16152c7f240d981220364256c50d1b2503661e5803f0b1a024404581cf04fa06bc188811b07a2108c03c83c5095a0904b968fbb024e187c0ec856d12ea25ec478809f015e03642e3893281b3440c7d2915701b23cc230fc679146a271c7dd91551f42339c84244ad84fa15c4488897a807f19cc2c385810c3e077c4b784ad01d600fa256c6730b0e187c0ef896f0b0215ec220865b0e0a12b439683790ce609f40ee8311033e066c12e833f085a1f040d883f88e0b196c2c3861f04fa07740cf81a10e0a1cb418884271a6e24343aa482d855e3fda382c65b0ce6161c30f81df12de16042bd8441095b09f40ee819b033e55940ef81a104ba024404580730e2e0c447fd8735113e474c4168705267212b2416c6792c22076415e90888e0b068416793df03fa1efa32dc6730b0e187c13e81dd033e066c39895651d0e48ac12e8311083606c41fd461f8b02161c81f861f124e187c81f85810b0e19cc13e9439010a022c07581a71389187e1e8861e83f707ec70c461f8796196a2dad2272e2e187c2da465b8ce61cd43bc903f0b0215ec2c383110ce61cd4382865b1a4e0ea438b8441105a01cc042808b0bee12b44dac9c903b112b633c8933067212b45b0482d8ce61cd432d827d208620b2493ced701d65062416c13704fa506402580e3139519e67cf8fbb22a1187e3a791b100ca134c33c44ad8aa21a3c256877482b7098c0ad89c08bd70bf462345e78c2608fa2e8cb0b297e2f4a2e7c7dd0c611676b3d80be8a5b307c54144e59ad226d2116c0f5045a28f2262d0b922e2283a204c46b20e10da650d84e4860b) (q (ReplayFast.packedGroup 6 0x5a04b4a8acd08ba11b45bc82730b7e065431688db0b46209c462855b29862dfc4d0858f02ba070c0e083a9018d1326262844d16e9113e2628b7507ae297c2a9855716e62df4226829f8622297c2a98b731c3a131414f8acd098a2dd422786d10622260c258846b08da13245bf81ef09b31acc51d44c996f211741888a5f04ea260c2de961911b623149948b6f0fd20f1435986b52009113e3688311048a599462c939b03de077a14fc3111c3a2dcc5ba829f16f20e2e23584b0853f12c41888a5f13061174236905d16fe27ac32981ef147509162fe86d113064f8c2688515238645a42278796837f1f843ab84c5006a09fc52f8275053e2df43f48b810c1206fc317842d11b6235c46e830d078a0f2c43b91f510222dac1228b6f16da08d4b2180fd16f22ddc092846b00e612e214fc03500522e020dfc7e10c12297c13a84c50c5e23744088423019f0c345b580fd024a031e03981468053053c52f86090fba131413a862f11ba23b446d8877104e26144d486e90f761edc36180290e2e198c86c8b7f2b1e1c345668b6f230a01ec1d88193019e031c0df94cf071a0e2c14f89052889053e30484c5029e297c13a83fd25c61edcb93414f806a2b34139831116fa0c2c0a744c58a9615345be83a78622297a16bc78d0fba00d4ac78a5f07fa09d43d592c32811053e4eb8b6a820f3f7400a8281006a053c4be81070ba5053e13382d7006a00541928099006a0054711818f02960a042e9810b021a3cbc1f9814f1e560c947ee8311085614144b687c91a6e24348f48b8685af0054140803504ce063c2e98f2b1c46052c08596cd05ae377c65e83978c420eba16bc035002a099c0c7814f0502174c0858e23198e3f7470b8c170a2a161c85c4267802a108c03c828106220b5c00c826723250b5e211817719ce10ac1858079002a0a0418882d7072e0ebc1d384c5182e13246b8858908c213641e385b5210a0d2487f44d9806a0c4426c83d2899305dc03c821f0b0a1fac69790b8898b00ac04388b6874f05dc2c185871ae2118485c897d182d0e5e211816708560c2c1408035072e160c2c384c9074e0f1c3bf874312fa13146ef862119790e9e01a897d27a90e5e2118079002a05dc015816708560c2c18883a71a6e00d43bd83d326624f541cb808718f50e9e673871485af0b5c18887cc85af108c0b383a70b821f2c3e7807919ce10ac01a83110e2a136433793d505ae12c238ac31104ce16222e0c3110ce2549a1d3c4230f960c2caab93b90f9e01e400a8177005625d470a816702ba0a041d48035075e0e9c84185c10b0e42e45f48bf113fa1c522e0cce702ce108c0ae83a9006a17042c490b90bfa2fa45f88715a39e2b9a2e0c1670616108c03c80150b0a1c544d693d90d024a141e385c08e2b1f3c01a8311010e018c51993512bfe06b41e9851d1f7214521d3c17719ce059c18584230e2a161c2c2916b074d1c56185842306221c549c18ab9078e26b47ec8087182e16d439643a7806a162467a872b07a64d441d393d9250a1702673c16708460c442bf857d0af2385461ac7cd1ea9059e0c58ce70262108c1408167186a38020b3cce706160a040a0806100ca07ccb17816699cf0054211807902ee0a0467380e1116d339e00a842300f205dc4ba82810d7e394c0294167806a059c1e94cc7834a38141e94cbd8152132479591e4820f113400a807912ea053c086810704be0c444b687c90f8234dc2c4464f8b9609cc32781c2986b00d42bc91b507a61f9c3a385850efd28ce2428035013201942cf42538e8e13643bf401588460114024830b0022094c9ec8c7b002a0114185825327b2013401a89ad0976385a00ac0150022003c01a8a330e8e1d4c61a4a33809a011425d80450616094c9ec80351466311e70789ac946710ac5198c472d6932b62e48af8988f15fc3bf4a3380920114ad4425380920114ad48252898b00d470b84c5182d094e6238423008a0124185804d002a0044007803504a630d41df8d690b8228cc63dd1e51bc928ce215830b001e0c4454b91e90c822d722e0c035062216d42e089ad21fe458c519911b17c5094e6238423008a01241858011001e00d41e3962f054a26b4ae382531c2d311e022804d096530d60bc83d2982f00d41888c168a3f016c10e851e983f51ac19f493b92760dba60bcae717c62f544a58bec97f70edc9eb4bd3806a0d04523915f1c46185ca0a4025804a3dc25cdc09b028d2e4e297853504c63672591c0570726186a585caa501a22eaa570d50123212b76603855714e92a362a98a7294bb154c53b4a358026006c04b4a1b8796026a4f2c065226d056e12f815a93c711d474749c98b1e247c1998056923f164c48f858e938f0e5c15349c5ab462eaa4ddc455009d016601a805892df15a4001493b8b9649e245fc7e1117d0176139805c92232f2c3b295fa8bbb177465e470b8ce2513a264d16b247a13220d6c1ad0e1630021f5c91127ca0faa488cf7d1e16083487e48bf8fc630a244ec7bb27fd1e663cc8b7290bf00d41888fe08f3315445be40d9a2de2f240f9879901b20fe23cdc0b1162d1df67cd82bf1c951c2e2a58c068e0b03ac3574091921a06c404846af84f21aba0d6c54703591abe98b82368bdf14ec67b459d9e4e3bb445f8f32835b1544609406d80da06b2281cadd0672173449944f397c6) (ReplayFast.packedGroup 6 0x2b3401a8a5f16d603f45b782972c8604945bb807f16e639741528fea838700a41868b7c819f03a4566803514be09d45c085cf11ba20440148b7d078a033a014c02916fe03a4566803514be09d4a6088dd11da4362014c0e9159a00d452f82752982235c43f88dd1022070c5b7841f11b623145c082530e6e1d1c5bc85a72652156c22e802916e21e3c127402981d22b3401a802916ea22bc52f82d70f1a2dec99584bd09a23a5c5bb42d78fc6036c47286c70d8a2dac9d78b7684a72e040748acd0fce0f4401a8a5f04ea530446b887f11ba20440e18b6f11b6231406d80570f16093c42c8b7b27c60b5c38b9738849f03a45668035170200a45ba87e72b1e09fc20f88cb0fc62dc420d83cf16f21cfc99488e508ba1b1c3628b6b16ee465425e84d116f64f8c98941c381d22b3401a8a5f04ea036c0cf83c924aa0c5413f958f0fce0ff415b878b19f22dc420d83db06d6092c92640e981d22df45c087dd04e6036c1d38b7f0386093c52f80290aae01ec5ba825316ee045c8c89177097a2dec9f1878d0bc6092c4db425381d22df42ab8b810fba09cc07f86c5114e46944db85bf10164f8c5bc88af0ad21d1c293845d0b61093e18581c3874e2dfc1278b7301d22df45c0827316d61b1c4d48b7508a2297c0e196d516de17340c982530b8253d2129c3a716fe03a43f385bf16f2094cb5b445181d22df4139855700f638a4b6a8b6e8387093c5b980e916fa036c2a081c316ed0e9e1278b7301d22df45c0827301b6172c34883a716d6381c36387ab14be4bc44d48b7716ea070e0e1810d22ee4f8a1d3c0e916fa0e9c5b794e109a50e9e5c080e916fa1a4413985cb077a093c5b987dd074e01cc4948b790f5606ac3a991df16ed0e9e5c080e916fa172c1d388db122a1c0c38f8b6d077e051a1d3c0e916fa3634269424f97021f740748b7d0aa2255c46e88ed261903a61888a5f00f613141d38b7f08a22de43a387e5048a2e0413980db00ae1e2c1278b732cea03a438b8db516e9093e3ee893d049e37d2074c45116f20e9c5bf831101d2259a262c3a716fe11445bc83a912cd1146122831114be2e043ee82730b7e18c446e881100f60c3426443a7848a175214fc1950b9601ec1de94f4848b0c4406d8983074e131414f8e1d16ea11440e18e5d1a2e22ac12245d58622297c5c087dd0b9609cc31888dd102201ec1de92fb29e9093e1268249049e4e722e6c3b116dd168e0ca85c32bbd134e1858a5e899345ec5b5444f88ba35a206dc0db16fe113c5b985c709922df43688b770622297c06d8b7f089e2dcc3f0807f114d13262d180db16fe113c5b986c10f9e56dc48088b50b9a297c2648acd0e5a14f426988c88993173452f85a301b62dfc360844f16e656dc480881300fa09c44d391a501fa13222e6c5d50b46036c5bf86c1089e2dccadb88fb122a1a3c3ef8035159a59645b785cd10aa209c04083bd1bfa25540e2829516f20d847108b6c8bab168c06d8b7f0d82113c5b995b711f6245401a8acd0b9a1c0a2d1c44f074d036eb6b80db07a22b32269cb7908ba4dea227c983089e2df4269898716fd134e26985a3006a38745bb871514bd113e370844f09a6168c5bb803514be151438a444f889e2dfa2d1c7cf17de1752269c0db1599113e06d8acd006a30cc18940e9889a07ba06dc44f16fe19845be80db14be155c26980e881b7036c36144d38daa1b645bf87c51306134c4d28b7881d32df45bf827313061ba407485a316ea11343cc86db0dae26840f789aa8f3309cc5be86e901d2297c2698b790b462dd43e78b6b242a483c9f188450ad244f2374c6c30dd119862278b7f1306261a227c5cb0cc22df4368844f16ed198613986c129662dcc0748a5f0aae1c543cc40e984e61b043e789830622036c5be8b7f0b961a441de86610f562ddc23592f1098a2dd46bb80e90d7e477a3d5c7e30a824b9476f466196f21754aed92348bab2de436085170da21b745be8b6b08421f8c33084c50aae2dd452f8035021a2b3406d8b7f0e761a441de963b1ad6212448d891308ba231c47295ad27fa17545bd466196fa198439d85bd0f32297c01a8acd267a236c48a8691077a34fa330cb7f0cc2297c01a80db1599134e2df84d28f331cb41388b770dba2dac3688b7d0fbe4d3c99e472d959a2ddc36e8b6b0da22df43ef86c10f9e09d4a598b7317de2de42de934f24251c5613a80ff0e2a172c3968acc8e2b09d438a91a501fe1b0490988d7115e149c22e879900f62b323ccc073240606fc5ba472d8fc21b043e785bd16f2489c9bd856908ba4f8c459471581fe1b043e7880b102222bc46e852724264cf422e85bd159a4dec5bc46e994be2ddc5b985c900fa229c3ee8b808d870c445be87e30d822dcc3cc89570d264b5a06dc31116fa260c06d854116ee1b6436a8c2681b70c445be82730d82036c5bc81950b7e5b5c5c083a9135253d45ba85c180e6495a06dc48506222df408d8983034a168c5ba844d0b8202340438131064230cc01593d90876027c06d95ea8b830c445be85a324ae2dd22d1c6c113522e02269c2730d82155c99f44c996d61b745bb444f8622297c3f0807b114d03a636e8b6b006a2b341888b7d01d2252c5b940e981d204340468281026d0e9e5b987990aa60e9a0e1c4c516ea113c2688b7b09a6260c264829f16fa1f8c2ab8a5f006a)))) (q (q (ReplayFast.packedGroup 6 0x24bc0d1880112e21f0c78448b38056345c26a8da11bdd174618885d117fa0ec445988ed995e0a2c64f48b386161744096813502620ea45fe83b111ca234c0d38087011a1b1c4768b99083258cc8c9899b0f821f142fe805b116523b62e88bfd034e0a2c45b8b9e91cb30e41458c3691a732c41458ca0916700ac13989a92bca150445983d71a2e521465448b399360a2c65545d1826204d4043808d034e2ff42e888b3005117465fe81a7061604c409a88b30ba1094636382508ba30f5401a8311179e2e142e897031e2e23263c782bd128d22de0468087026204d4459c99108324f0a3d4c26b2a651d9e3c787df283a23dc49286e70ece1ea232ac2730ca91aae32f89390d552166486932090ab2f4405a484f8f921f0c09e89c687271f0c1c989608b8f2cf4189407f81fa1f842e3807f257e5012424d22b2dae3e1a416c263060a28f40219042904b167c8d882288f334454a58476fa1be16c239fcaa50b7a2a7a371c35b21e508ae115876f1cd508ae371822b204a1cfc7d7803500c640cc6d784230616176c80c82a51db20f1c6b48a2a8edf0afc81b46e3905a40da115d0370f3240c43b78ed90cda2094b64889710a21cfc7d78283006a018c09a812d10924024211901906160bb411582a51e8e0e541df80150dc5212615e9036905b0af48044825893640da3b7d0370ede1e6615f8e6a8edf1cfc7d780350bb51cfe15990368e6f0ea40a3472d877e491a38ac66f2816549c60c87ec8ddb019425780948db7018c4384005a11a1b6c00282bd20ad016602c8d0c8db70afc73a46c3845e016494b4097812e00d404c44898a224b2a1cdc8d30a263f72079ca411d8d001600286c3211900161cd86db0dd2075484380f3035e108c7778f5d20c60e04b96820b16da08fc00284ad20dd001611591af000903ce50480431ac203cc097961f20de13a4b96907709124cda361c6db07361b0c5048063292e025c800804310491ba636d839b01351b6e1cd81ef008e1b6c0e781d70dd2144451e46e98db60754044839b03de011c7778f5d0796108c831972d1eb2082c1768b6c8db70e6c0f7908d008e024c03186c385663efa1cdc11b0622423483e86c3090a02340968131026a108c77790630cce0bb401c86d7110e213c40388952d9241bc33881b120020e6ca2c46d7806a0d04b9682670ba51b0e3618d930a0a41e42748671008e41f48468035062236bc6d281b120ee3efc78290008d8741f48468035023641bc332849b02624d4c2118eef06164794831804105da13e4b648d952001198628391a6825f010c9878a09025e0ca2317c043261e18940568269240117566a4822f03a6073474845cd97be2f8c5f88a6f1ce62b9a2e0d46b27b255522b8c279011a021c4cd45279eca0d3482544e18a5e4644257904289a74cf42e5951e89930c445cd44c595ce09cc2628bed0992134c348923489a7155c2a5854114de2f945f38691021a1cec2e582730fc224a4424877700e6117448d87b92b5a237c014897917d513263ab90ac898b1d5c85684c5062229bc57385cb0fc201ec8ec44c5862229bc2a68be5062229bc57381950fc21d5c2628be3215a36ca262c7572336113418881ef090a13a458e82bd1de50e2e226838a896f1f9471843eb8852014a1f4c3c504fe2f221f2cdd901d10f6e02281dc874f584415e882c8403104c10042d785d2404a129c6c50d8e3112127c2c718ad0916ae382cd1bca39841088028838700d400a85d2837f25248454187830e013a0a7cca7179104966338be318b62c3c54387dd0c124a32074c23f07d600a206dc31103dd033e15b8d528053033c0748acd006a297c13a80db00522dfc716958f0fce093c5c087dd0836053c5be830d16d603f4092881111ba18bc2fe93e32826216498285710e921ac44b0879e829f03a4566802916fe563c06d8e2d08360f440a387e7006a1b84189814f0d8a2ddc08b81bf04d20f841f283e924aa41a20dfc0e9159a00a45bf83d101b638b40678b6d0fce09fc0ee97091a5e26c20a7c1bf170203a4566802916fe563c0a78b75006a1b8418987dd07a2051c0678a5f04ea093ca6486ed0bfa4f8c4808813234a2ddc2689307232a106cb38818516b506fe0748acd00522dfc01a86e106260f440a387e704fe036c4c186930c7a5b549158b730e5e032404780890f0e1aac10b402980522dcc06781c2805303a45668253048a00a40df8b7916ea06843bc925913d5094e0748acd049e00d452f8b7d04ea033c967802916ee2de4afe886316de1dbc5b5424f849e2de40748acd018e033c01483d116fd033e0748acd006a033c52f40298b7a00a2127c0e9159a093c5b982d716fa094c5bf81a124b21de40df89eb16e90b5e1298b7f049e2dcc0748acd00e600d452f82d7282e0e9c5bb854507b6117446488af08a323dc76f43db849e2dcc16b80e9159a01cca0b83cfae2e15f425943a781d22b340c181730342036c4c1846b13be405c4e78537120e23c216bc0e904fe2b32129c24f16e603a456681a1006a297cb1787472d1e11745c0939916ee2dec1298b7d119222bc46b84e084a703a4566824f16e60684b47965f24b201ccb3a857b0afe09fc25b424f81d22b3401a807f14bd070e2e38028819f09142ab8b7c805303a4566803514be09d40148b7d1702173c46b88dd23ea204406781c301d2) (q (ReplayFast.packedGroup 6 0x4cda187c03905d25162177c2b3020b0bac01a80f9020a035c0988311023612147628fd11f923ecc7e28daf1f9a3f0c14e84f905de344c7e942ef8df20d3c3b28a1085d7041406b82eb0262117407c808d090a069c2288fb31f923f44762845d0622046c7d580a305d20a74338892b1b6244a47e384ef0a3210d45fa831711510a767d582e901463f44333829d09f23f0a175c2eb01ae0414098881485d7117408280d7026204d40968087011a0c4424282eb05de10146db961b061e384c6d4430f911a226440282b3216d0bbe3538285017a1ac491d8f5300564ec4284815329410bae22e810501ae0c3c05182eb2c360acc08280d702361214177836f21450c3e06b895a853b20346d440f981f200d41878daf050e041406b8131010e02341888485053a119449686bb012219bc5e988151b52081c6f44465850e04b409a8fc102620c4418587cd0d761314400833e853b0a741858a1c853b04b40988287026a3f04015829d062202fc185890d0f9a1aec49f880128d6120a14ec287125a0f7c05f40f9806a0c3c6d78287020a04c409a812d010e023435284651f8200ac05d80531fba14249308945053a13941f183110616109c48680f889cb0c446cf8fc12b4e094214ecfc106220a741fc84c5921a1f3460f848288cb0a1c05e8fe2861f0c3c228c31109621016338844d29310c3e08280d70262021c046848505d62054187961b026a04b41438fc10056027c188811b00720dbc7e88fc51f563f3433b82e901ba10d44018341113213942028fcb0b2e119428c892b1f8d101601a857b0c7a22921b7c3110566404c8558d67125642da187cda9025a04d4098811b1f820a1c0158815013e0bbe01d8e13112e20244ae80dc85d713a47ee4253948e049a128c3110616109c7fc41e786f2161c1bd41a3824e13145f4410586220c2c42c40f78fce26ac38680f681af0ea406b87e72d6e021c3ae884926725b540f38c510752035c3f38087109200d43ae933906220234b5b81e718fa5b5408281350c7a1cac0968bc9034e1cbc3c3830b16322bec0d18b0d125a06c4b4841e7806a04d406b83a90c7a1cac096875d2daa2f247438087011a1f9cb5b851f2dae1cbc0d38311076e0eac4d88b250a82152c5908b1f07ae403478c4105a14a3baa06bc0d7006a0c2c1d48135010e023418881a7020a2d945838af716d21b1c0d18b33125a079c3568b2708260a5c21687c10f8a0fe416286b105ea0f5c8fa8b5511ee150449041e7806a0c445b2830b160e2bdc5b481a316660a2c0d9c289024d068e3ed84071191041601a80d702620c2c1d48135025a021c046831107720ecc0828b6716522c6414581a304a62d7c0d9841915c62cd43ef8af9034e16f413792f50f562d3c4008b5683672be45848b35058e1a442de81b316ae4d842a091f508a106ceaa982ea820b00d40d380d702620c2c1d48135025a021c0468311020a42b43148ae515ea0a2c0d184210d8e2bac129878f15e60c3c1b7854b10022b4a082c035026a0ea4128842d0f8a1f043ec83b3034e035c1858087011a0c440d98afd164a1b1c34881050dce2c6c47b892d07f247d416286b126c20f5c59041b384a2079c208840704a600d409a83a9085a1f041dc81a7025a021c04681b3125a0fe414583f70a42192499c41b3806a069c06b8131061604d4043808d0366372c56a41e784a2069c06b830b075204d40968087011a0bbc0d988b703cd0bbe21687c1125a0fe41fb85211bd109463ec83b9006a069c06b830b026a04b4043808d062209444968413082a014c3568afb162a2b440d586c70d221b9c48088df0c9225a2128c3fd006a069c06b813106160ea409a812d010e023418881b30832079c314802915d62b9457a81a3083a1e3c363869104a22b4c400825315e60dbc187425386160ea46a042518f1e183c3b3875b0f4d079e1d98035034e04c418583a9026a04b4043808d0622079c5828adf16622c941639401139a068c4418b5310c220041778b4a83cf1f641d9803506161a440f38aff15aa1b1c373890111f2237c475860d12d21da4a5541e7806a0c2c1d4810515fa2b3c3c48d41160506ce1dc8035062242b457d8b15161a04163ef86c7080e1e3c08240d7877a035a082c9470ebe1d9a06bc035026a04b404683110ba2080c46983d501ae049c2e9841b11c9035e1d485d111a60f541358131061604d40968087011a0c440d383b1080a035c6508c2d1896068c16386c7121633cc4008d0126c2150443488df0f5206cca6040d7862202340438035025a04d409883a90616174446981a7076210141ea826b01ae18a45ee81a30d8e04144d48ad2820b00d4185813117ba18a446983d50ba20ea4043808d1002307408287db03ce10741d489410a820c5471b91cd1845035e1d881a704d60ea406b88ed186d035e06b83d50346094a06bc7db0406447c1288c8701ae310a129c3d51002094c4598c4511db0b1cb71440587aa30a46248d0f193e1014a0082c70346220c430886705de4d84678880119f9234e18888d317fa0ec447648d391a62ff20e0c1c1104e236c4b448e58fda3e0a469c3b10752174401a830b010e234c47282a50c52322c20884131bd123962e88087011a0c4435d812d026a0ea4185828b0346234c0988a0d11ca1b1c1358801195622ce30692d89003554c45941a38042) (ReplayFast.packedGroup 6 0x16be206859a841b1cb436c919104b21b5c13181db0222097c297847508f245a429986510a2e3a94727820d1d2613ac709888d231616bca298e6e841b358472084ef0fe214344a1820c8e5b1b648c882590dae098c0ed825f0a5e11d48b482290e5a1d6c25384a51d36393c6b08e4109de1fc42868239041b3a9c1068ada8eb71b6429786d70d0e1402396c6d90a5e1b5c34389ac8e4b1b5c36c919104b2098c0ed852f08ea1a1c8b491108df31b5c0a346ef9ee6126c7c046e98cce19b488e46d78db2464413186d70dd21b648b483d728211ba636c91910a5e1a1c1eb91690a66193432085af0dd2097c51a967101362794215842314365be419d83f30e6a2722374c6d92322098c36bc25904be0f5c8b4832907b6026a33fc383030306049c545d18c2e29622d7c6d90c961ac4570406f808604c4b3540258ba23e2c0378f9d0cfe16bc01245d3a8a646a418745d18ba2174c728406f80de19fe72885d1857e3ea2037c06f00ca3e3c2e985d080df16bc0378f8f0dde17422e9c67f1f3901be7d482b300de3cfa2e8cfa908ba0c4415e82b31ee23cfc0318a970b5e026c51a81cf0b6e401a05ec063012d00963748fa90d7613a470988971012009408d81311d7e0c3c7a585d31f2a02f4a4b85d0804b1aec7d486e90dae3afc15e802505da2b7236bc6e909d2384c446918b1132010c2858f950dae587c7c746e989363ea2037c06f0d0e16bc04b80431d7e3e747d4806f0dd21214254849b1ca23e2c377c047012d1ba6374806f057a0afc1558f711ca21cb41c785af17c6108cb9646e985d259fc7a545d3897a1ba42e98f3e8dd33e542d78063155e025c4dc801100863e3ca4b8ebf0a323d2c1748c028daf146440294531e7e3d2c50494968cff19fc2868fa70c423e8a33fc5af1b25174e1598fa88ba30acc79f45af9f5217447c584af1f3a011c02d82bd05663dc479f80630126075c30783130b5e4ec42e9460f861a0f14a0f45d387963e322e8cfa90882016c0f782bd1ee116be1a0831306020c0c211842b0b3b053cb964595808659a21a1c343000915c63c68601255d15062a995928a43097c12c82388a3f4734534946a89e70ff488b823f0051139635a8ed113d513163f4830d1e1111960d3825904c602b408a81891d2111462798c08887708c496344358f22425c3e287ef06251016188858504f208f40fa805b26a6161c02284051b461aea202c05b012e019444787c501190e1601d8e0886fb2f8c5f38a6f17be2fb44588be886eb09dc0d38b592796452c912436f945a153429c8a78869345b441743078a5e0c1c2984347857a36a2193c25d17190bae2d78056843b052c10e41e986fa0d1a0a9c05b24ad035e37b8432813f016c0a3408d850210b2043c4bb00b7016c01a80d7084604c41858135025a021c0468311121a4c840a9809f077e0bac1fa409f82a6035c18886bb013e185c3e6903f026a04b40e18715209d054e06b830b0622243499081530e2a0dba0a9c595013e04c406b831106162434990805b207e108c09a812d010e023424283bf02a607a433781b107e907a603c858f07023f7c4f4943a82a70d0409883110d7613a4185890d2642108c1ba83670af20fd49a483d502a644140f491c5111a22e41938df305da57b43b2859c864f57bc7ec876521f650b48304153a20a00d40a98e1303d33f5417695e882a7224c47481530dd21c9437b907f05663ef20a9c89311d2223445c942d284a453c1598ff2813f00d406b830b062204c448693210d761f3481f842300f204d409680870a2a59ec0a9836f0b260efc04f817882a70c4409880d7121a1f3421180790d7640fc28a967b06161ac40438135025a02340a98588813f145452480bb0642585c029405b806a035c81f81e9064e0dd4882830b010e0efc15283cd068202342118079026a04b402d802b013e04c4188811b090a12c435d84e906924cdc6c093311dfa11ac49d4349abd6245c21d43278646035a0f4c3110f9a0c9c0f48311006a04c406b84230ae201e4215830b026a04b4043808d121a1aec9908349070a1b5c1b78eeb17c224b41f9438580f23f0419e814f125a4d320a9c15313d90dbe06b803508560c2c09a8087011a58dc33f83d286930c9c0f4813101ae108c81f8079026a04b4043808d077e0e047e09113005624b4b7280be864f0c4409880d7084615c4014903f0856021c24280f9064e0d0435d84e9266e41ca193c3110e2a035a0f4c3111a2600d409a80d702620c2c8f280b5084615c4014903f025a021c04681e907220c9c17541e9806a04d4098830b23ca02d40c886a726921ac41628423025a0c441c096931d2a1b5c5738bd50d762fac3e5826b0a2a25640f48be71b2e325a193cfdf0b1d0c8e0988135025a099e13381c2862f1eb401442ef8e8e1dacb51414f8412053a175c0791ac6215449687d12d99041601a8daf22520c4449540f9952e34da06bc0d7006a0bac08280f91b5e0acc85540f981ae03e417790c081f30bac01a80f901ae04c409a812d011a0c4408d848505de3b3477f90552156428c7098d8f111a225c866886b10120c3c80983172126344c5c790d500a61be41a78a111b361d8c3e686bb0692342428a80a50bfa1bbc8ba8327064655c409c8385219216b40364349971e1a9c1428509017a48ec56081b728263d5218bc2ed0692))) (q (ReplayFast.packedGroup 6 0xfb638883ee836f1f2c1f641b583ea184c0d38d8309a205bc66b87c90f821f2c79a81f90a961f743d1855b0ad214ec5518cc90a6e09d422e81b504ee45cc59f41b59992156c0d38d9100a606dc49b80e5167e2f1c0da857f0efe33522a5c1f50c2614a454e8d8309a21f2c0fc91770a7709646c889c08a53096c096809922ee1f2c6c1452784964722245c17f1035121e2a6854b150e0c44631447f98ba17c42a18a3088bf02d4170440580f64bec9de43eb8da21b3418883190bbe07ba1cbc54b0a722efa1b8c5011cc6108cae384290a52078c28e42e585ca1a9c850830b05024eac09b42e58d4e016c01a830b26d507a655f81e8858b207cafc41458d763f7454d814506e232cc1868c3b0d960b140608a0326ee1404644880a858b0b947ee8c01028a0c3461d837119662a6c13a87e9072e1e44162936110d2204c8bd80732c920f1405487fb0a010b1660082e5058a02a21cbca9b01fe30045d0835919750dc60a28c011fba0b9418692b528ca02a44fc8a0323d214020a2ccbb1fba0c64172947328ca0514ac7809b06e203d4a3b89f92c7a426419d82ab061a4ad462d862312e6571a1b8cfdd05ca563cb24809b18020c3495a890e828b3f741728cb9028a2cf484b8b370136592407a8ac3077a38ca0a2cfdd06321b4418692b518020b940a2853523224f641b889ad1bca40ac65a80f51dea5a720a2cfdd063251943688429061a30ec95a82e5022a528c0a28c0106e226b46f2882d20550dc6600809b14065be464689ee828b30041728b9327de328c163840702890b967ee837119461aec65d8c0107fa0c3461d82c705ca10645d08ac3119a5002172c2e518010dc6600841305cb0a2462d40e98132043402d803526a62c5c074421d872e377a0e2c1c51daa0b9c176849b1dc50716afd849b1e0503a607493d907e903a604c810d0a6a57dc1fa409980b600d418880e90262108c9a9830b038a14748f2809900c60fd207cc6a10dbd026601a80e900b60264022830b26a60c440988423038a14748f2842b07ea0a2407c941f2b9a17c20e2c31100b604c401a80e906164d4c21180f704a2479410e8065038908762458ed505ce126c243902c838b243423f40e981d207143a383110fce34dc3c041c581d2016c0e2847b1ad1071602d8311276603dc0748e5909d200d47d8811b026204d49a9830b283e071451483b5214e2d44032847f0c961dcc562830f1b52080640488970ffd071628e83bd102a479414e82d70d22324414b8c3c81ef016c0748047006a03dc07481c5006a36bc2db41c581d21d4c3a781c5248e016c8d887470622396402380350502583c9a99607012e5b3c185813108460504ac58201043a15f4510421da7b64ecc7d88381062a0b941fa851d07d65c145144201808e15ec51041c580b603a41888747276600d47d883bd00b603a43a791b106221d1c9d9874b0ea61f0c72c8457008e00d408d8281085a0c2c098812d2c1e4d4cb0380971b4a437c35f8141102a21145c6893f038217c410e86a528ba33742938ce50c8e1a5434885588383106410040f783520262074c0e900b60c4401a8fb101ee0edc2f840f780b60c4401a8fb101ee03a40e083bd2765070601a83111f6207041d88a2883831cc438640f78502016c01a83111f620dc49ed826b01d20ea40e2819500e60edc1de85f1276604b42f78e87198a104c0e0815d0e6203da1b8c0e900b600d41888fb1076e0ef42f8963d276509462a89002838b14ec2ee40e9826203a40ae831100b609442f8830b295a00d47d88073080a0f341b8935327664f541d781c50a3a16d4415853b225e246c22f895518351016188805b04a217c418594ad006a1012074c31100b609442f8830b295a00d40748405a6a610142f7c75d27a910168668efb2152124428e82e923ca403a074c31100b609442f8830b006a3ec41e6935308464f541d793b30a3a16d4074853b0bfa1cec6b542518622016c72c85ef01d610140ae82510846548a128c5ef0622016c72c80eb080a057437a80352c1e0d041448e172a460d341289050880b00d402d85ef26a60c4472c830b01d652b439284050dea3dbc7b18ead05ba12447a182e90a39101601a805b2c0e4d4cb0780eb06820a040228149043a3a1c20293d521291c961a083230bde0c4402d8e59084654922f7c3410502016ca5680350622217c1858131025a4d4c3e385ef0e4a0a2470b4725825a0c2c02d83110e4a108c7b1872d09223dba396c2890a391c963f3834105020c4474383c700a239c22f7d3d51ed63e8421183af0b6914ee2a885ee87d714ec2a88cfe81734a3ca4b87fb01720e541f546f99c760ba473646e39b7a3c8a36cc72f0c79083636b86d90a5e1a1c10685008ca31b8c7cb447994a6155c59f420d8e5a1b648c882590e4a1be436b826303b614bc23a86830d0e0f5c8b48479041a44ec74d875b1f2511e636c91910a5e45a423c84750dae096437c826303b6044412f8687057e1d8c3af86510566390a328c9ad0ca21fc44a18adb059a082c2cd47638d0e192c32086bd0a2626b43108e608ebf192c32084e90d79083636c852f0c961c9439686f90dae464412c826303b611d41eb91690a2e08343af928f1e9202ac34f88d11f12358475e84ef023a174a3afc6830d0e26b43adc1b914a62d0c2ab8b3f0fca1dfc70b8731161e) (q (ReplayFast.packedGroup 6 0x50fcb8647a98f56586a30fc7a910290d1e6d483470c3d1eae15782bd1fdd1ea615782bd1d9d15165318baf0a8a2ed23d3c4e9026254940748029109a41ca3d1c3032bed1e3e5318bb7181a2eba3c0c0451b4a016c932477d980e03445d4477384e24d02278c03506250f86ac783c99c5a0f841e484f108350f2613f87e7033e49541e487cb0ee65c22278c27f0fce58e41e482b7027a0c0c99084f117f10f8613f87e7033e58e492a83c907c233e4029813d06611dce6928e768ed709dc222853a8ecf4f64ae796808ec704440c440c38f92030a3a5ce5906220c62347d4b30d1e154444e472d816a020a394c2770f69005e0cf80168e27449c81546ef808e04aa375d00d1781191e28886468a7709dc4cd4307a7621ac418345078a0e59a2099ca35067502be56e855114fd022e099808b09d21c4c7248d931ee602bc03786ea815f022c27487131c92364c0578f728267022c3a581330e2639243a58f7d1ef2022c27484af00b63e0403c806f048a51dc4fc954b1ebe14ec6e7876d0c7a2aea057ceaf09f23de2045c08b0e523e0415e8f5f0e021434396408b8e2639240578eaf00723e0433382bd05663d7c79c8063012e004402394971ee61bbc7a2844705d2225c404830f0236026c307808a8eb7278c88647298e521cb67bf8f790c423df2394c7131c923e043968f5f0eb61c041f385811eea15d47be80251ef6165c3b290d700c62c4c54b8ce90e521aea3adc7131c92364c0a286ef8dde3de2396c2bd1f0102be3898e491f023de40578513048a1cb2057c7131c9201bc7bb813100863e0433380af0a223dcc3778041088e22348c5875b0ec63d14a2985192c3e3dd23b1cf811c4e435a3adc0af0a221d2e7c087010e5b0af47af40af8e26392409887f301ea02bc11d82771d8d04ce70f81328e270afc7c04701810e07ba375cf7709d63de21f3c05b095e07ba193c2fb07ce1094213832717f1059e2da81fb01a2059c58543bb87764f4a18dd3e713890a76332831a840304c408d8da92c362054100849b05ca0acc14e42018262205408d82e52c3636a427c803b20260b5c10094588487090c79b46afa7b2337a328c0631b72016c005451d8e262d2225aca9d089a1282246c9c10a6110e6214863a87db16f4b0c43718b2e10e209cc139144d099e306856284a309ec11b42458fe6083e09880f283ef587c2cf41c580b6024a0b3c691154504de21481e300a104ce8248f7882570194257809681f30e5468340b7838a02a2028cfdd026604ac09680b703ee0144172842308560c2c1408311121a1c5407c814f2e5a03a460b413383ee0144172842305020c4409b890d066204ca05bc1f700a2083c05b812d04ce0f340b340b78622519c1408137016e0cc4aac870b1b7e12340a2420f83ee0144172842308560c44095872d04ce160c0968245091a0dc4486833083ef0144211842b041e094409581f70e590946140805100b64c5c172842306160c44a338e5504a21402107c05b00a2108c140931705ca0c2c188820f02a60946a33856d1caa3792107c05b00a2108c35782e5015200a43d68fdd03ef1434043412b8256108c10783bf079a0144286808702ce1434172807906160a0409b93170d5e013c4ba8d0703ee0914246865b2b8d0916188890d2ab1083e0958583010e0efc1e680510846083c0b3c09902cd083e172830b0502083a095c3bf079a0144172842306160a0409581670132083e98b8d070265059e02882e5084600d40548e0f02cd04ce18883711bca0944280412b80b625f498b8d07048901467ee80eb02560a0432881c30856144409882e508460c2c1888051041e04cc04393db0be2147420595c682671444098812b06224f644278133096a409c12e85f1059e0fb4b96405182560142328c12b00a20efc7ee85130a2203ac09882e508460c2c188890d054e1c04730820f010e038c6e8865a841f128c12840e3a7c6128c4994051826214040988423062200fc35d8311061610ac4279027059e1f2c9ec81310a2603ac288883f096a01441df874a80a30a0402881c301c61df41078b88848f52d443240518846431c0288a1282cf108c1d4830b006a19443f18bd9048e09cc1378af115ca00a436293710dd62ba447d83bf078e24545738af70d22442c3ba873b0e2e2bcc0b38a128ca30c2c01a831115ea19441e683bf0eb630a2328c31108462fb43b1865100a3108c03c842b06160a0401a8311029a00544ba818f04ce03840284763884601e41858281006a431c42580150ec604c402c821b01c2341c2804763884610ac2c2872c8ebf4cf446d89150b961f84918873d23c24f323adcbdb1b922fda3a7d1f510ea24c23a6caed16022ce45a18ad7139a2caa3a5c90d054d099e14082668e5b041c0464725884637922d2ce251c1d03a607480a881c3038410d87eb0b491bb63ef88348a1f143c94d456d8ada0c441b746dfadb246d419d42878342111414346ab85ca34aa011c0230d550c9e12f832688cb043423243e987960fa20dbc7c1036d0e4e3e783928d43011c376433180ce528a0fbc1f70661191e172920a8c47190475445ef868241020bec17d1bd5177e03c8f908b7300442dc45dd8682433a2acc97f1c5d152e3a691228a77010c4cf40018092000229bc685138509e613c899287df069c3d84287806a20f20acc28702b1) (ReplayFast.packedGroup 6 0x240446f933c83231aec5db89970622298c13a83dd03222ebc06383a515b209fcac7830d07922e0c5cb80fd052e10dc5d0894f0aa62ec48bd85bb101620448fa88dd05f21ecc31844379cba051c51d808f09b6085a1d2cbb707ba06445d787e5074a5adc72e8bb128ca16fca54830d0e922e0c8f48b97076238e21d2c1af07ba13220c8c3dd018e0c44531854304ea2edc8d2880b23ea10dc5cb819107c22b620c8cbb707ba0c44531854304ea469440591f5086e2e5c3a4880f104e03fc186802917061b2c17c9361052a0b1ca3583a5173a2ec40c8828b0b7e2fec5c544378622151453143dd8622298c5db83d1078e2b645cb807b07ba0c4453182750da61b445c18baf2c86150c99991a487bb0c445318bb707a22b6403d83c7172e09d41ee85bf0b922ec45d09635175e10dc1888a63101647d42a2d6430a890f765db83c7172e0f4456c81930622298c03d83a927ae20a440883dd1742154c3b980fd0a8b0c345c143dd8622298c5db83d115b201ec1e38b9703260ea49eb882711b6208c43a827507ba173c5dc43dd976e0f1c5cb83cd17160c445318543175e0c34b1a8b83046a2ec21b8c5bd1b190d863dd86e11e1e2edc1de85cb1a7d01fe2a98275061a01fc5c142ad811249dc0d0827f050e0ab4014830d23d20dc40ee828906c10ab62928bb70112023c93b8035034e068415691e912462c4c26783c51a7657f44d191cd111215148a386ff065616e2156cbb50a4a2edc03996f3172e0ab41d98b830e9e0a5c4298dfc855b09fc1ee8bb50a4a2edc01a8a6300e60ecc15689b68a4b0f4469043dd806a298c044808f034e03ec07f88f1175e2674235889e855b2edc13f803514c602240478073034e09d41ee8bb51e1e4b3c5d7846b2bfa0ab45cb918d1706045c8ca832f11e22674a4843dd84fe0a1c93b830d26422e0c1b88d41172e0a5c7e686211f910dc61868b8300520f142118b97052e1aac4f74361830a2e2a1aec25507b904062c081010257369c2f4410182020dc43d441019cc6011c2c0863d02560d7430f80390b0615d408083610f51040699c82af057a0d5c7f48f3d02023fc21b8c3610ed24ce21b0c5750b06398c023812b06c2475412182b321561fdc864435d8e2e398c098850f1bd20d74883812686c316048ea85e91fa21494731804702563f1433585830aea090c7e58361027e1bdc1b892a68bd3585486a45e5808a1b0c0988625261e02b4134452585665afa1fbc7c1084e0fda267c27f033e149215dc2750d22133c96780c100e60aec08e842305da00fa15dc0731cf2047415d8efe81bb00d40d381a123de489c0ee80651412268a052c11b014a03722b9c58907863d522afc06720cd1506021961e89c7069c68b44df8ca644b2061c1a701862ef226bca190c1a180c563444b956629b221acaed181248c45f9439789ae206216ec54108fd0936334844a82930524230802105ba3f02124c55704ea1f8403d85cb077a4bc49de8e8d0f7a0934124939c86d30e5c78a42fd9746298209ec13d23d10b7617e82dc80370e7434282ab003612fa1a7c17f27a907c62c3823f2e1e27e4a3b8a431ac2012c0f880b10ed612e421c843482930bfca9f40af815e154c56e4125a1a60d3c82940e38d4a0c44b4b8e1f01c6049425881490a5611ac1b48ec7249645fc2f24369896201940d3808f1b9a09a42c9414981c60c4470f86a5096201940929465034e137c271848300223b1c0d081490bda16ac30e4149a6aa17da092c6a52d2e51cc70f84b1024a1a943098dab296211ac1b441258d4a17a407183111c3e5a5c0d384252d8a45fc50a81730291038e70f84ba819f049402c94a90e8e1d0c18881a714761acca3b80cf24561a9407a80e30ae61d243a296d70e624204186827b028e0a9c097822f1a52162c27087a909cb0dbc1d382890bfd049602c81a714761acc1cd908081c7184c98d40598fca033c3bd854906221c840f7941107a2033c395877b0622069c3f285490cde1af409284e510761cc477885130a161c840f7842308520c349d5805901ca34b4000823a80b3040c02c820d0b1611f42b480e31cc1049618881a7019e19bc3f2872b10761dec2a486bd0a162abc21496d5061a157c09282a48abf03e4035855e8e4319bc63c40cf8fca0c440d380cf0a22358452188d52c6e27e431e89872cca120c12284b8819f1f940d38e03019d04966968102819f3d3431e8245062207bca3b89f90de21f9430e82b70452108cac783cd019e049418285ee8d731a94b35850b0d711c6e06a80288dfb437c9e244fd89fa08441c246c5821a09e4b434247848e2422151c2a3077a324a151c2a316991a760bf842e84571cdc1d4830b0622243435d93210f564ce43108617074d029605180a5045517663098d4c8a771d9c340846e883f07cc20a823a87b7003c00c9186871309dc01a969b0112023c51e853a84472d640f88374838f010c111832880fb01f413888db11ba209c40881c7049a1dca14dc0431a89065e0d082770e520f6c8f7402f8e7a107c348855704ea1f7c36284cf1dbe4b3c37e918f005e23ec480807710ee245445a81970ee2399c74b87210e3602942ec869d05361fd41c4879485430a8403847db80d6338a3e8c081076e3eb23e7c1091d0d1f1e17488fc869b1f1c012834d00091f1e1a789d28f6b058c04547b18dae))))) (q (q (q (ReplayFast.packedGroup 6 0x165477d40f7a19a42f40638e7b023604c477d866705ca403c17480a301ee427c8e584f9101903de172900f018e39ec0988efb0252016c08d90bd28723c4c27490b30ba6145c07b420ba17a031c73d8047008a427c05591cb041637c208fd0b30a2e14cca2993ab201d027e094811f013e1982179ce2b1dfd08e6098863682eb05d411c42c3847e000c6ef42ad9256546c29742939d460afc8a6428780ae0f8c2304271868216745234249a7b23982123d4390c8250fa121c36b255108ce1ab8342840f049c3b282d718c907b61b9921c83c71aec48687cd1e3906468bf858e828731dc86f8c82823f012c28340ab828e090c0f680ab09d20642055cf6f015612146c98f6109363d9a055cf67049a3d0c0558ead05d207b40f1805b02861bbc7b08f6b048e047a0f1cc011b26078c7b0414381563ab40f68f6b0962050c08f40ab83da00947b7824d1e86018c098806f10e2176c7b38f65155e121411980ab0d3e3d8c28c88d11ec2144431e85651ed507b63d18f6f049a3d0c03181ed1ece081ca0f91e927b21d447b1849128ca0b0c1a082491d5a133c2ed424989d20ba44439337108e3d848c58248840f1e8c0f686f3049a3d0c1418301040e3ab4138829309b20ab2138c24d1e863ab417487a303da3d9c1888f6f00c644d47b0849b048e0a746008287112e214413842ad85d2121414984e91a3e11341a093371ec10a4e337947b05d23d9c188968306dd081e3d181ed1ece1bcc188866f049a3d0c031828300de21c42ed8f65090a08cc055869f1ec614644688f610a22598c1ae8277002e355c3ed41ed9ede09347a18063052607b41038ead00de21c42ed8f67155e3d94242823301561a7c7b1851911a212d47b04207859e19bc7b7828301820ba42da820719c6340c35286bb09d230441438f60840f12142138c110fda3d7c7b08341040d07b602d813103d90a4e16780630fce3e1a138cf6705d219b405186391c8e1a940208293068214247b682ad004a09c44468d98855b19bc72b82ad06061adc161c6f30c3a48ac68f42ad80c611048f493d91ede19d44868ffb214e1b843ab8760850f3ab41748f6708823d9428a828710ba1f1c91182f107aa47a430884c512190a1e3368807112a21b418796c90a7e514a0c8c063049a3d0c0c88ead0a2201bc43885db1ec23d9c7b28485046602ac34f8d751ec509361729497064e0bec2e38ec6832300e40128f6f0cce06441388803111a0c3c126811b1ec254b489a42719eda0ba405180632312462c1248f6109fa06647af42498a0a1bbc7b38f6528da3d8a0ccc2e9014621341c28341069a080c20d83d507c6109c16882f10279064617480a30cce06442848f611ece3d9414e849b266e22346f88341148e462410194c72445047e7b780250c7a047c3b283270d3630520c8c5fd0a1a160408085751ede3dac51180250c7a2c4c37787651ec6165c67441439ece06647b68581004a047c0c88142833313b427d8198848f13a427c84eb1d5a16547b24233899e45e20f6cead05d216d20f1c4eb09f206667b2806f1d59064e13d841e823f1c5c5238383023d06462778e1f1ec9050e1cd8eac823f1c5c7b7863d285d0476a39921c81af0a9c68396fb1c1901fe17280a880ef355c30e402f805201dc56c8191005e2ec42e281930622298c03d807f04e24c7441188c327fa209c46d88291022534422e81950e761d5c4cc878f2c3248443a080fb1706047c21080c5102e1f84ab681431722175c37b96a90d161a3446088bd03da18fc5dc86c9283901de0c9831114c609d40f1807f032200bc5d88757132e09fc3f4830d00522e0c1198695174201dc3c786d101ae2e5c1e2842d01c646444ef84ce81af03f414b940310f621e44098867023e0ba41794077832208cc346868b0d2a064c1868b83062203d40f18a6300fe00bc5d8873b00ee0ae408e8b970332500c123887b10ea1b2c36488c71226169c99480d7098d047603983c5110a047473c423383260c345c181910fc2078c0178bb111c22e5c1198073238108ce13f81930fd206443f0830d170600bc5d881e311c22e5c1e2842d07fa01fc39d8777123a215c489887f23ea246c409831114c603f40148275023e0b0c1748289052a0bdc5c5926b0f6e0a2c18a83d91739078e0178bb10b7a06420c9c02f176206442de81910eae3c3c5da807f005e2ec439d8d3f1236237c0c9837114c5064e5da807f032200bc5d8873b0eae3c3c69f891b118e237c01a828115b2530c22e819300b64cf41b481e32251064e5da807f032200bc5d8873b0eae3c3c69f891b118e00d456c94c308ba2e8429e8baf2d021b04885407f832601fc5cb41938766064203fc19100fe2b641dc8b8b030a133a03fc3bd032100be0178fdd14c500be01781910d7601fc5d0402f805e0be453181910eae08cc56c85cb00f61e3c235886324222e0c1318193172e1d4c8ef4193877a1cf4b748193052e52da119c02f034249dc156827f050e0c348e091ef00522e0c1198423172e0a5c4f786a708bd00be17c8a63032226645da824915b20684156827f238247bc0ed8b9707520f2c5c5802f175e11ac1e74249976a0be453181910eae3c3c12442f985f20c441b4810d25fe11ac02d828103c7078c6be84b285f306441888bb5006a2b643ab82f9267a236c48a83610dd90be601a8ad90322) (q (ReplayFast.packedGroup 6 0x9fcac78c7306ba07743e988f12a1a066a136c1a304fe10b43e1958f02fe15f40cd92271269068e0f4827f034605ee0bd819b04da0114026822884db077c639835d008e23c42cf93190f5212641a3417b82f610ba0d1cb3d03d209fc21687c500f207940d141e98d3a059a0f2c035003226240319623153a1ea20d1c27f167a00d403c81a303ca190c10b84db153a06c405441e5967a501a0d1c0970451066e0a3801702ce09fc21687c3006a07a40cd93192671066e2cf91352671059e0cd826d167a563c01a814721fe28240b3939b1e15066e136827f085a1f0cac781e9033607640a3826d04fe10b43e181a3056601140f280bd05390ace0bb8a46833709fc0cd818503be133c6f48469148a507c17d82bb067d09b613695e3006a282459e826d04fe01e432d82b3028219fc3998090857709fc21687c107f20ace0c2835c84db563c15d827f085a1f0c59e958f04da00d40f482d084db319c5c4841117c50796ac78b3d02ba09fc21687c30fae00d4022961f065202f49bd81e505660aec1688a87189a317c5c48a911f7609b41d9923485a30b4438f840f14c22e940fd8ba90b7a1b92168c3b9144a005a15dd121024d0ace55f82b283d3068406e85b6834707a402281a2856733645528bab19aa18342ab887c83d309fc21687c324f6563c01a81df06ba28241fb82b318aa37a49238ffb03d10ace0ef8079085e010c51b429d806a45b4ab28a3503bd099e4ef8c7283f307e48f94255a11e1db487b41c5838a025a126d1911a661562105c035088613c20ffc23f1c9a00ba0e9ca1512bd068e04b80631bd102f68e080bd202106660cf91e282ef09fc2678c731f9d047e044808f1259024e1df83cd00e60ea4049811f00b6383c5768bf3181209cc45f85b52345047e0f78a1a8127121404d842305ca12141e6807902624d4c08f8051012602dc2da81990a1205dc51c8178833306b48a2417785ca0efc185941f06821e9a08fc22907960f34211809b05ca04c4049809b0262581c9a9859f07ca01940bc40e78a924a3c05a8cfb05fe0fc2050c18502fe108c01a81cd03a6039c74886f3034e075406380a1045219c42c3881d0afa14143598d3921d20c3409481d5006a047c4da8492823f3c0408f85008253069c4ef9682823f11f428d801918f5028621180e70de61bc4050958f1a3d028606380e702fe05cc0c18423006a07340e98e910de61bc40d381d5023e19c440e857d0a0a1acc8748d39014204a449981fd2826397c1718eb5238211445ca8267015104a64da90fc8143075432d830d238237440698bb31266377c0508be2823f031c073817f08461bcc37881d50b120f0c08f865b061a47040ff8f5512660924730884f26f5047e07386f1018e05fc2c481730306108c0ea8c7f126615a40ea8c7f034e571c01f851d263244ac23f86212171039e0e981d5006a031c3e687150846047c0738a9d23820f448b890c718c62f8c543812705763172073c4f10d7614cc9d8930b0a1647040739179247a443a08fc90d0f9a1aec01a81a704523584338857d125601340bf81730d6e06c41cb8eb51a3a02a49f184aa818f021c0f7844d018d034e0e681d308bd031e04386bb03de19c4a3281a70afa387c0698ffd07ce2064a39949b018e01341868423023e000c124411f834e05dc75a80f78a0237941b740d3810e069c0f786711c3e51942be88190d761af42c394732936031c02684b92e1a3b6c0ea84390846002c379825501a60c946f180f70eae047c6ef80a10ada118a08fc5ff2172188486340f781ee411c2ff40f79bbe02840d140d3879a2aa2063c08703de013433881a70baa191c2888a432cc612242be94730d76519435e89af060a05fc64788cf00b2136c026843907a64adc3858399227d021e81f80868147034c38d409f8ce250e40a34093890a00d417280b71c1d005e0638e7b23aa018c049801701ee069c1898301013e3bec02186db0bb63fd413f819f088a020a04fc017213e0bdc8e580c71cf6384c44b8809111a462404980f706260bc48ea824d201e010417482d128624cdc1ea840104060d0420d9090812704a40638e7b01263bec02186b9002e427c17b91cb219a384c159888d1f9a462c08f809f09621a1c93e8d7f1fea1bcc28f409f818e1b6c73d4093802e427c17b90cd0cca472c85e80c71cf60a7444686f10de646241598fcd00c60934424900f05d2028c99b83410126025c022820b1a3e06648484093802e427c17b91cb018e39ec09490cd05663f34126900f05d24cdc1a086f300c621243788ff509621a1c5348d1f2c61005e0638e7b01ee005c89a91d4802f031c73d804701ee47540318093089a031c73d90bd013e03dc8ea856d1af2069c0638e7b02520bec180900f05d21af477d8951002e598a04fc09f018e39ec02381a702521b4419383070032008468b967922550c9e0638e7b013e1b4402380f7034e1a84925912a860f031c73d809f0da2011c0d383070a6a096408a8216860f031c3778e7a813f0d0c0638e7b064e03dc183809f1472216a183c0f7064e42f477d8307201e0ba40574307818e39ec0948343064e03dc0d3830700ca1a847618c731c3e1a9c3ad4343864e03dc54e90bc864f03dc85e84b5018e39ec25793b101ee0c4a187c2ad09410be63008a7c85ef110407b90bd018e39ec274889109f2) (ReplayFast.packedGroup 6 0x69c25a817d1f0904ee75891591a2a03ac4958a3903ca016c25a4137ad020262075ceb122b204dc36680eb034e309a09bd1591d6203ac0d387e5005a19c468a812508b63bc45654125862259c433883c7079a03ac92381a70fca11341778d571de2066c69c82550d4e049459184231bb25cb41e8830d14a215342fc41258fca0f1c2118de081d70c44320864b0d9e0ad489a967110e503a6119812481c32a142a68c56817702ec02940a58e92262a049c35f2e1a0c6203ec6d30da253b202fc7dd076e17241ff802900be029403e82730682121407083c715021c7c34786950eea134c53f891b0a8e146c46f809281c306bc24296ab0fba01f4070946b052a03a40578a7f12ae1a4c4f988da81d31fa4186867d0b8103860d784852d561f7413985c914f6168c0ca933b104e22842a380af0a36236c049c09302de0be431640a58b921214052405f8b920edc242805f014b002400b405f8b920edc1ff80290fba01f4139848514e202942a385510126017c53e86011a864a9437d40a5876e06bc24296ab29ed01f62e4855300fa514202fc1a70a52017c53f409398260c4453b405f82de146a028c0af10c642c2004c0a5006a024c02f8051021a0c2c0048e0f01d2038407540e98012029401a8e0f0126017c028810d08460c2c07483bf01d703cc4d640e9806a383c18885b500be0f4c60b8ef9071e26b2052c0350126017c028810d0616108c00483c7079a03cc60b8035062214040d680eb005226b4ae3840f195a302a049c13701260f341e380e9006a583c028810d084601e4185842b00120a0460b83230bde02943bd8e170d525a344d240a5879a0f1c1918e711f9e17ba049c051021a0c2c01a813726a6583c2118009062216d47078093077e029460b90ff06b63e82049c03506220f4c082809281d304dc028830b0856108c00483d722521b5c51c86d5287e025c022813b01d20efc01a83111c1e305c3f68a0e827701e44d240e9826e014489486ef006a0024188809307a5002601a80e906160144358810d0f3600249a9813681d3108c1858051021a03a4079813b02620fd209dc30b00a2043407480f302760b9c4bb413b8616014408680e90b3603ce9ec86810a6903a6028810d0616108c01a8311077e0f1c07481371ac2128c07080f31f7604ec0fd840b0f6a427209dc3110e0a1aea070c3bf084601e4140801501c2070a079c13b1df20e3c07995c682770c4401a83a9024e30bc58789e718c61b1c3ef86e711f623dc48a91f5051a04ec74495c7011640840dc838f05920b1c885870320c21ce4420413b85ce39bc15882f481d30c2c21180e8820f57ec17382ed1dc503ce173835b1e9103a609880e8814b0efc03c8281002a070c08387eb043d017e098809a80773f5c6f48059053600ec021813101e621c41228541013603bc02f851303aa075c1058d2307de07d45a3403b80b237a414d8f3b1faa3f64165803b09f209b40d18065012e0114045819d1116142430b88971042202409d80a50c4e04fa052c09b04ca0b94052413f8a1201e401a8611027e146c56e86d70f621acc35a8e8e827f00d404582050bfa01640688aa7154220c42ad842b2b1e0f2c2c7897b0fda1b4468f413b8bfa00a413286270c2206bc5d38bad02ca04fc09d88308347068c284805905360a7410581e52252026a14ec42b06225c3437886b3061a2824a088a1b0a360b849d38d1f12210a6e1f384b084db016479d814484cb099404d41a383463f5a132c2e5061603a212ac44d0ad9094e2988fb90a6907de297848d029a3d020f4c26713024644886856b12fd016602c8f13008e07a451c809683d301640bd81e500b2011c04b80631fad079604c8a9c83c325ec350417b80b212b40bd8311226a068e7ec819d8c423f6a0bdc059062244d47eb40598ce2011c02d844d095e0674608819b00b216042c3857b03c207940bd90e521e2165c0f496630346425a0f4c23f0f5a3c1c017802901aa299a0bdc57b089a161c33880790ada148c0678e1f28ca526c0bd41e5808e19c402d844d095e30440cd80590b02161c2bd81e1033a1d5c0d18255167a08820f0c07909ba16cc510876f29620974131970f0d4e03d405f41a3889a01642c38581095e016c608819b0ce2091411f949b03460dbc18b41a38af6161c33880791c3e51940bdc81905850166257805b1822066c0ce844d0ce205ec2b680590a462afc122949b12210166226817b095e30440cd856d0ce218f41e380590fca2354923949b07e905ee60886e1033a12bc226848521ee43947cc90f90cee198c34b88ef11e622e447481a30116511482d817b1fae018ca32948a834715f42c190f121ea165c37b87fd0ac10676257844d00b643cc187805b089a12bc8798671033615b435e86a71bb203d412290968337387cb86417da0e214c4383870902b505ee1c18abf0c7a094a0b3c08b06aa411205ec27f085a1f1459e807902f6068c0f280bd10e205ea05ec27f085a1f0c03c817b034602f43e28b3d006a077c13281e123e226240ce80b12cca2a740b38017033643cc81c835302fa0b9c1be4167806a2cf413f842d0f8a05ec03c81a31312599454e81df23e2563c1a78167030a08a40ec858721cd068e008829a82f709fc0f4817b034609fcac781f7177607dc9b2819a83ef07a40d18035053a09b40fb429d83d2))) (q (ReplayFast.packedGroup 6 0x1f9c058963700da13da059c2dd0512146a058c22f0fce4264112821b00a600cc0bf80b12c6e2f42058c22f0fce089410d8053006601e402480010d7e08c4117807929c63d34129857323ce4c6a019c225043605fc11c822f04624d640c580790092161c2bf82b100a60acc84c87e70e561cbc3bd916d097602c40c4800100d60abc0198714816301e400c80b301622f4479a8eb52e8e16c450b921918c10ace03c83d30fd6039408e42b18afe161c112821b02fe08e4117823126b201e402480ad132a27044ba80010abe288425982b1069e26b2158c225045e01e40568001009208c49ac8975132a27042af82af00660c4a157c0791de10a760d382af04ee0a744c88b62855f023c4dd808f009612ea151c5bd279e499c1f6429d834e0f6a12ec4af0aea5c5a0d4c6d109c501c60d4807081f3097407c428d8a8e121a05cc6a70171095601a8254848f12bc12342878012286a142c009282101f6188807c8507193431141bf84f606fa13ec63d21c109b62fe84f284cb4f242fa4181834e060212ac2591059093e2428824849b067c13e423d8db21e1a11bc1311a51087e1428ec28433282451a804327360ca480d87ee842b25841ce82868423109cb19867d08c20cf437886452a4d082e15e8f9a804b02ac15e82af1e7900160128005068a0d32102c009013507fe26b89330aaa2d820fdc2830c9a0aac32987091a9d07c60d38a9d09a22a4c0f8864108ae14540fd87cb1b0617cc08189da83f713448bb962104be5a620f8c56f12fe254c486879683df46443e5931a83db0e1cb3d41d7847a08ecb32966c838708cc4ea411f834e047c04785eb07f506e6618824f17c9068e1ac8d850496085446c419d823e48820bdc7dd2b3105beb299656827f05040e2402f805e1aea078d0c5070100be577802f05122c42017c31114aa03c409f83fd0832104c5778b4f005e1814596413f862204fc0b78b4d14aa0efc58f865902762cda09fcb4f01e21fa41888a552c662bbc07a813f005d05be078831114aa58f41e6802f21022bbc5a7813f81a21044785413b803607ba078c7e901e21fc438983cd0cad03c609d8b4501e20c4452a854301fe1fa4b198aef005e0d645a7413b8622006c0f784b108d61d74a2a4101803612c2078c01b01b500c64bf820d0499006e00d810102de18f200dc03100361aec188813b020204f409f84b902f6066c1b7883702de0bb430f819d051212240788d64833b0c4452383831512150c634416f82761aec1888101027a12e4018817b027e16040f883a7005e598c108861e827f1aec188813b020204f401884b9008e018c59e81c4827b59c40a341018d761bcc3388101027a02169ec91791aae021209ec13b02021aec18896710062006c0d386f30de219c470f949b0d7a51cca3280eb0d4604f46f280f5009610c44fc89912cca02b4241827b05d504f61b789ad081213847a841018062006c35d8311027619c425c817b048a066c1b78101293657ca080c6f300c62a5c55a4031827e1aec0d3813b003604f4188867128f6108c0a386ef008e5c341b78031106e05bc26e8289020231c463683a682df148c66d8aaa80631aec188813b003619c4a3d8423028e1bbcb86836f008e04fc0d3813d293600c420c8413005e598c868861f06d603442678a0719c229342258e69153100c633886bb0de21bcc09f8423028e1bbc6ab861d28f605bc0c2835d18e6067420c827f1d6e186440d803113ed0676b4b83870af6192cb8b875482df19c435d8311027e108c0a386ef003651ecb8682a319c2005a09fc13f08461d7209fc6bb062204ec3388d570846006c09e947b028e18f437785812e1a0864272413d8ce2355c30e947b027a12e47fe85ab21d904f6342830d264100ee3d6823f015200a200dc13b00761aec37983110ce21af42a4813f01d651cca4d8e1f0de206740b781a30c32108c2a486a3027a0e0476493b922ca006c1ba833f249614020d1c6a328e6559c211813d070245941b2416f8d760c4409d813f0de619c435e8549033a00ec35180eb1c3e05bc98d802f08461eb20b7c3110de619c435e8549033a03aca4d8e1f02dd06764fc8245152e14020b7c16f000605f6211823e82df3fb4371884f05e223d201dc6bb0de604ec33886bd0a9204fc075947329361dec2c081ed0af614dc2808fed00760914af984f2827f04ec22a9465027e051c3d480630556059626781c4827f1aec18886710d7a526c2be85870b06451c31e967d182a2ac46798ced04ea18046fc82e7207504f60548a1317c904ee04f867108b6003ca1c86bb0de60c441868145085204ec09e85010632108c33891a7103a1aec09f849f046e179c4839682827f108c09d8c750ce2469c40e94390d761bc409f857510865a2430c413f83fe129c1f2413b8ce2355a075c583018d00e61198bc480671d14602401d803a362c0758583006600e471e8e3b0c4238fa05dc0bd013500b64e0802b0176464200ec01d00b603ac01680950da21b741894095834e11bc0e281d322b50076075802d012a043409d801d00ca094a09dc02d012d02560d3813b022a277c04a413b834e04ec03289e5012a18f476181d30e5e07a209dc1a704a503ae09d803d00723ac4075863d0b023aec3108d14827700f475c40eba2b200b409d80971d62456468a80eb125619c4016805b095e) (q (ReplayFast.packedGroup 6 0x5c4c040400d84d616fc4b488db104e4c7446c88ad11ae232c48a88c519de057c0b087dd0c161cec3d287190e3a4ff4a61963b00aa125c33b80b10ace230445d88bd001a226c449863f0196119c22484c30a7213fa058d3150b421304219401f9856042c014801f185258f45f6801515ea002c61082730b7e1bec46d882710ee047c058931d078e2fdc03d823514fe0c2c5ed411f8052007c614963d05622fb2085c0510c12304a00fc02918561f8400a8af504e6002c61085c500a2304c0ca801f0c12236c48a83bb17da10640858bf7076a0acc32788e70545042e00a8af500a2304c00f800b184217143f088db122a0eec5f688c52986117446b88cb0c1209cc0ca828b12922ffc3e2841d021630942ae879303d6306c25e87230ff1042e0058c21002a2bd42e287e100a2304c00f88db122a0eec5f689490f8223149fe855b0bb1014661580510016308400a8af50b7e09cc08585fd0c2e586401488db2b0e209c43b891517da047c5fb828b0f122ffa08fc5bf076a5ba49f482b91231042e615800b1842014439d801515ea06540858153023e0efc5fb815d00520c7430688db1ad6209c43b82532dd105760a9811f077e2fdc61580510fc2002c610801515ea16fc13989ff083207d41a88c2511b618041f6411f821630ac02887e10016308400a8af504e62fb438f805f0b52357c08f8c0682a7042c058411f88ba4a8a085c051002a0ef457a405180a230aa046c01515ea002c61085bf0fa1014661480510052002c610801515ea16fc3c480818016308400a8af50b7e25a446d88270fce06545ff808117da0f34209828b011a2fdc53f83b100f64f5a040c00b1842005457a85bf076e0ffa028c7e701022ffc028867c810358f45f6801515ea02041db80b1802a2bd40058c210b7e005a040cc2b2c7a2fb40058c2107520f1c5fb93fb0846185c0b68c2480a3185c0c980011ae100560288bed079600543ae8c28802b005404084cf17ed02060058c210b7a01445f683cb0766005a028c015006a002c6108051185222fc2de873b01020ea41e28bf7016221d44899373185502c60058c210b7a29fc11a8bdb0162246c46f88c724264ca4b1f90b081630ea49698315279e108c1a54081801630840288c290b7a0d0400a84cf0a9e005a028c27f002a00d40d383e107a231cc0ef81dd00a202c4047831312a20b643df40518016308460385bb00a101c63758f18802b05fc0c2802917da00542078c2a802b09fc0c28bed02fe00a40b9815d006a29fc13a800b1842069c00a8c2b0c1a01c402882af0b7a2fdc614956f0fce563c1a480b117fe1e740a3811f062501c601a8a7f04ea002c61083a907a230a42de950280a30ac400b4015802a1f7461540158016308460385bb006a02bc0bf802902ba29fca02878511b2309441980150bfa184414e81c8802b00d40bf80291856002c6108c070b7602bc3069142801730ac00a802900162bd40288525185101460058af504fe01443a98d69236a0f1426780dd0afe054c8a3405180162bd43bc827f185600d453f827517ee19646038051103647bc0ae8185255202245f6821f1aaa4ba45ff879f184901460058af5006a29fc5fb8c2b07962fb438f82ad1aaa304c5ff8839184a4d9c02884f0802b002c57a803514fe06840bf801507a20f2c1e28c2917da2fdc6aa865917fe301c0c984150c2e0e2200ac00b15ea09dc245400b8016005402883128017005453f800b185209cc99e88dd10220ef42024015801630a400a8071180e0024615805f17da10642da83bd0102430417981ad0182562a038c00b002a069c02d810b061605a40b1810d0d8a14ec038416997ee1d7c614416380b600540d381628217016c0058c29002a069c0d5818f267a235c45782c102d2306c15d8bdb02160a8413c42c180b60c2c5ed82bb2d0e306a15dc44f2659063e00a81a700b606ac0b1816980b61ee4857846b0faa2cea0b1c25b0ad9002e0058c07002a58f45f6805f1855002e3a381a502a61f9cb5b877f0e621cac5f6842302c612ec258805b00ca0f1c005833b1095058e39587310af6161c36f884a802b30ac01481af0fba00540458c291dfa0c7446d882710ee24540b183bf02d1058e6158029002a022c614831d11ae21fc46d891510ee209c0d78efd0fba058c0b4c43d17ed058e15a91cc81171d1c39887e702d100560148c2b035e2fb420781632b0e30a40d283b70576108c045818f13f6005453f831300f6014474142bb815627ec0a342b5862a0cac6c48bfe82a7054c440838b2161054e02d8153097211ac2b642af8b7a16fc1578c2885674b4c9f983ec85630ee41d583b718522fdc157c3e115e90ab6207806c853b028c0688c1284a70b0415c838c847b15348114239847212c2002c34d06ae001211cc44d055908c60e28146845f1aec067811c844b062c14e416d84f607d40b680010475086e9258ec7008e018c0154095808a0252058c7e707a208f2036c7dd0a4e4e92024c36d0b2100ce54e84b509650006117822504624d640c58079043605fc0248239006601b40568995138225d4000855f0972140416e8a9d135a42d43f480b107261dfa058c3d32ac635a4259844d044101b60198225043605fc11c818b045e014c03683d303560e541c890b50c9226b2036c2250436014c019817f047208bc11893592132) (ReplayFast.packedGroup 6 0x1a202fc0fb016614cc2118aaf01b2034cae38067016e1acc3ac897700865aac28b84e901e6154c541805f149d03ce6058bd717e6100c14b88a91cb5034e0598423016e1bcc03386b30eb22abc07d80430de2034c03480cf1bc901a61e9968302225c3403481a702f2177c10689ea81a75a0c088970d0a66152c1e389eb08ea4f541d78465041902ce06c80b70de61bc402180d3017202cc4dc851b084610a418683bf079a03e4683884f054a0a9cad8800f0c9a34b45568dd881a7036405980d901e6019c05b80d302d6146c07d80430de21bcc35a86b30846571c20881a7135a4f5418d86170316437c4ff8d5d1a5903ce1e680d901a605ac28d80fb0b5e0b72069c0d900ce02dc28d80fb08460c3406993ab01e503ee05b80d90086026a05bc0d9153a4be406c80670a0a02da033c74b01b20d7c1d480670086026c07b842308520c3495a810301f603d41668de51b7e297456140fb8e960d7cb4181150222097c04d95c70da2069c0eb81890bfa094406080cf01f6128c2a3802f182a460453b40fb8e960d7cb4180fb0136051466596ab1c1e048453a410381b20d7c3a58067008603dc18692b50136108cae384290da2040c3cc85350b3e4fbc12f865b0c26075a081c1a728e65194b3d86a50e960d7c18692b50852108c379852b02660efc0af93ef0206475c68c8367277606ea0afc1a728e65194b3d95c722260e0477a818b1bca2a3432d413392ee0d7c3a586d1029e42d4081828d0371040e9f7890707e503dea3286d106623c0429a40679b2619c440e8d610e9603641af8e1f2d06097c211825100cd03960f881fe80cf03643388d611c3e019c1af874b29361af402187e9155e15246f285a51359019e70f80d91ac21434033851b00522abc87740679c3e03643388d6100ce2a740d88aaf1bc9019e6b080e500ce03ce05c82cd05da571a072c6b30a1a387c6b080e501e602e473040f392664c140af40e5820e0afc48740db859e306206cc0870011034e251851100ce02a205bc701034e2a7405783130a66045c9d8930b0852108c28486a50a161f340f180d3045202dc4998ddf2cfe3982069c20513ca0a1c1f4972d152102de9e08ddf0c42376205ac40f0f69027630c82c280cf243c2548106808700d413f83d1078a0f2c211830d00fa010c0ea81cd02fe3a4437880f701b208a405b82a722f202e4152806728ca593c29a80a10c2202d404e96510a360a4a04ec0a9013a10349d3871f179502de02181d501b208a407b83c50fd21bc45d9817f04fe00d40e68e91079601f4186842307a202dc06d86b301a6379206dcac3059903660218583014102de85a8156808703dc021409d81520b746f28093854a019c0794043879601f418684230fd20f4413f804303b6410ca0b80f90de202da021c27f07a20f141e5842300fa010c065809d01260c343f4803514120ca4b0f83af04be1bc41f7827103b1032e01a816902ae5cb45078241126a5c5c3779416813b0f2c021807d08460f141e8827f006a02740b4815708b65cb432281331bd9027604983cb00fa0c3421187e907a209fc378809d03b6410ca0b80f9016f09c406d409d80fa108c1e583c507a200d43078a351b2602da049c3cb00fa0c3421183c507a209fc01a8093141603d44fc8255282e0a9406c972d01b5024e1e5804300fa0c3421183c507a209fc01a8093019622ac0818aad013a505c0d482a50cf25cb40ec82dd1d01024e01a81a71d3203948f681c71486164a021c07d061a108c1e583c507a200d40078013054a024c0ea8043008e02dc07b81698bba055e471812681ef0f441e580f6816f0c343f480b701ef1fa40ab40b78de21aac4b080b713de5cb489c4093812603dc02581830fd20f2c1e881570a26164a0abc6f11a3d03de04983cb045e108c049804b04fe060ca0b830d078a003c152807d07960f442ee80db83b226b205acc9519b2334c5538c3f199a3b745d640938306013c22c827f282e0c341e2800f054a01f401a8e1f28ca1404240809280fb036c229844d02d20f2c18684230fd20f141e8827f016a07540e783890de21aac03b87c91bc201f402c844d023a5194a39972d0eaa055c774825d1bbd02d6229844d02d2108c3f483c507a209fc3789309097202d42358d5728e60cb205ac455034e05cc05a80c7139502d62268035031e073405a80f6831f1134a328d1a82e712e4229844d0b062ad43418d1a82d3108c3f480350e02598c3388a430de211340bf8389041e599425c8945156900de023915c806700cc452803682c70dcc6e2811c82c3097c12c8c730c75057e18682de82bb09ec0c98001247901f603e861a82a718046fb411f8c1a068a085c6430ca61a94838407d866e01f48b740cb841e4e6a058c5530aa2296a046c147011e051c3f380891092069cb6b87ef0612008412c821681030934a0f4055808a07141138324803f44cc9c5822713f5005601a83111a69003631e81268017007c1018051001a29fc14e8c13002a2bd40058c21040603d42df854d1e41003600683a900aa016c3e7801505510156006801515ea09840288c13003e182c00a8af504d6002c6108c070b8606b431588d710fe236c413800d07521f9c185808d17da0ec43988bf718560ad4943400d802a2bd400f80511826002c61089bd0b7e182c61589690fba2364475800d1852)))) (q (q (ReplayFast.packedGroup 6 0x28404e803f001e1ea401380b28157082c055408da2920af485f40278ce6011c03181c503f6025c1ae830105f60bc40138581011a02dc01d8d6d1c3e15ec05f8981193102de33980352cc6089439a40b3808e1ea403181c5012e0d7401a830105f60bc40138d510c7a451c09383831c3e02b405f96630a1e0892056c425010502a621187a8814300fc050809c81471ea404080630389028600787a9008e507c0318164813b003c84d82bd223902160ad8bc080fb07a41338b172aa60b6c3ad4073806a0c4466a8b410caa330a035c38306fe104ca1d4067834e045c396832e80c318f48a38039024d017e3538a3b03610006000952880bb005c3c186ac8033090c6398bc88023006400881c480b300bc1db83b1189d013e52b83bd1591012e0bf822280871f743048122807f003c0a3402b822a1d8c290400f8096003c015803f0e02108c05c86bb01d61434288803a807f03640078423085210ac01580b9009600fc04d86db0ca2018c1428287078a02a406582cf19c500fe015800f01b20c4c1818301084610a421580b9009600fc02780a900860f441e283cb0fda055c0a790c6809f00ac00780d906260c0428992c728ce4adc525403f809600ac05c8423009e016401f82e7057e39b202cd03d05ce43da027c02b001e036418983030602108c214842b00860f441e283cb014216d40ab814f1df1010e015800f01b20c4c1818301084610a4215804b07525aac75085b5079a0f1c06d814f218e1732015c00f005602cc35d402b801e036401580430626108c214804b01360a1c14281d5078a032c5098fbb21ee0b9c176903d1e4a0bfc10c4043801e1aec007802b01660a1c38a402b80961402007c04b01b2010c027800f0a02026c226829a801f013c37886f300ba01cc00787011c3e12e4732868700d5003e02580590172003c21180a8801f012c02e807300be013c35a86b30056003c37880430de6069c067850b27aa26e464086fd09be108c281815d0f41017602c804b0172013c02180d900ba1c0404d8e6d05ce108c01f405d834e144410d86f880b3013c359802b001e010c02580d901661bcc0d3809b00be385c7078b13134a033cb3a85690d0e593c2bf8d3127c5013e02586f100861bcc02785010172016402e805f061a213c214861d01f216dc70b93d5019e3d340b180a880bf57148a2405d80961bcc027850100b203dcb2a40599b86021425c404f8056012c007804301b2069c04d842305363b1c02c824504360c348f295f3018e09b2015c00f0086012c06c81a722923fb415f8e9f0136086c14d400f81b2010c02586f1001e160c380809b00565aac74e8e171c1e1614b3a402b80961bc4007842301b2010c2c18701013610ec05480b90a01003e021804b01b200ac04d850101b2010c015809b001e033c37981a7017201743a3854900c2013c02f8ab50a1226e4535405f8de61d1c2a481a70c82269202ec02b2632012c05c800f019e010c37980d900be18742a4878b00c2167c1e385fd075201741e68423142602a42e6405d8e2e108c0548aed1816385c02e405f861a213a015c00f019e010c02586f301b2069c3808e1f0ce214340309473156a526c3518f690e8e1dec2ba802b04363992015d5ff0056108c1e68154805733ac21180a907023baa007c04b00861bcc06c800f00561c04338850d156a526c3a983990aea1154116842300cd00ae06c80430136012c28084230096003c1c7804301b2212c04d83bf024e05bcb7f8e9c801f012c02186f301b20f4c186842908463574015805f0f921a8c03087010452140414a80b9054a341c21a800f003234b407780a880c319c4955405f80960c343798e0d0a0200ae0258423061a010c06c81a701360f9c14d8ec72496011c3558a43005615d405480610b66017a033c0a900bf4cc43d7404b80be1c0422a80b700be1c0433880d9013a028c6ab806707d651cc30985810096160c09d842908461bcc30e807d0dea06fc4cd849f04e25b3c72e80e10a9a2a3c54a8a510aba2a2a025c7010ce203644d98431009608b4056820f2d0612e46ab89450c39028e05b809d01b2017c38081a7014627e40258001132210a4211823a8147017c380809d01d605f2033c06701b20c4a04ec05f0e02113421180d900be1c04b31806706261bc405183e70d56066c2b68dd900fa1c041f381a7008e066c2b696630ce203ac092822109ba0272051c0d900be1c0433880672cc604ec06984b92b8e0b3427784fb0146092470f949b0c32379c9f78a7281a7017c03388fe816f017c059c44d0e0101ae1e189ea80d313bc27d82e92069019e06c805f0e020c3449585330969017e05b830d01b202cc04d806900ce017c28586b10e4a017c35880b701a60364059809b00d2019c285965501e61fa470682a509ce10a403540f3878e36ec0848dd881a7019c02f84d500d2142428580b708460c3495a821c8167010c05b406980ce017c05b80d90a36010c26886d10a12142c35980d901361bcc059842308520c340498e6127c60574ac683d3205e01a2059c0d901361ad40d386b30da2340c2688509084610a418683bf078e4ad468f80691e020e3c29a8283066101a673093e313fa05749ac84612169017e05b80fb008602cc55780d300be0f1c623405f81b2034c0598423016e1bcc02186f100ce0ea402f85cd079a) (q (ReplayFast.packedGroup 6 0xb44c78d46806f1f240a386ef00ca120c4a285ab0322069c04781dd1ffe05fc6e9402f8026038a00ec6f30de2003c0a38065034e007414a868727b221245e181ed0a66327200ec6f30de219bc00781470dde019418881a70dc200dc3ab80cf295228ec02f922b12ce0adcb7796cb0d321acc35284850a2e14cc00e8425086e019c41b861f068e263c8148c0f12d6016401780c5111a0b5c620918b0ec2132c14c8fc680cf003c3ae40378de61bc41c3866f001e051c3778065062235b401b8b9b1d8e004c07187f31aae019c131839f065a11ac186811880cf0c44b4187a9106e263c67040378de21bcc68f83770cde35b41c3800f028e1bbc03281a724d631cc1ae80370d060ccc3aa81ed13d617ec2c581970c3100de007837718e61bcc37883870cde051c30e85491aae004c212841301ba1e8494194ac805b36dca2a8016804b003c2d58311173609fc06e4013889a12c478086b30d6a0c440d3801301b21bcc3788d1f089a003c012820913d631dc7ab917f0e4e4aa2012c44d09621acc35a8311034e004c06c86f30de2347c01290df08e2050c640865f0e1e489c8bf891e804b113400786b3034e004c06c86f30de2347c24284e9005a00140938837266a06bc69e886f068e04e4012402d8622069c35a86b3001e31ac009844d0962051c06c86f30de2347c030806509d245fc0e8817f03963a44016846d043e00dc026852d068e04ac38f884c809b04ac41b861f12ca1d9416b4037862206cc32e402d801e11340a384b1062245fc0e5817f03a2011403286b30d6a069c00980d90de61bc4a41919700ce052c95a80c308362cf2009c44d09621bcc37886b30d6a0c440d3800f028e0194009864d04120f0c1c3837f008a45fc0e890e9039605c4016948280270c4435a86b3089a1bc43798037001e051c0d384b11476013403289eb0c6a004c6428079036e01f47da89dc80fb1ad400786b30622069c22684b1006e051c51d86f10de6019402689eb18ee18d400980791ada06dc642846d2972162c2898b3d00fa005c6ec862880fb003c16989e10f5101e6188844d001e32141bc8413001e113401b84b10d661bcc4f586350f4220dc01b8611001e1ea431083a6802732140d3837f07060f8c25f80130042492c0b080ac809b069c0078c53093a0f041d0946b04ae45fc2168d6d1ead00de22680be805702c423c4003925619c4a938c11121a2a74b1086bb08b21f340d38eb5034a143401580e5015e06c46b080031bbe161c6b6800680630b5c3b289f0805730446b0892b034e19c435d95270a1a12d40159190800719c449587cd0d761434001803108b212d40ac858c8063069c026814d1d6a12d2001c6bb089a01e401880030ce2003c40e850500fa2a4416e8129006e051a03ec03100f206140078b9a80f300c43388441001e0c44043881d004e141477383d703ca051a01cc087047900c6007803306fe000c01883110072387c01f84af2e1a0184226823d003500e601880390a0a0c44007803306fe000c03082dd2d0631cc5cd4039801e00cc1bf800300360a3403040319256003c019837f000619c4220831f0f9a304401890db0be2009a018cc11001e00cc1bf80308067001c608801f8de61bc400381a70006003c22681470b0215ec00f875d147648ac15b967d019217fc1d3401f800e19c4226800f028e1bbc2bd80470de21bcc1c38e1f2936519435e921d0a920de4186800f028e021c0d39321083203d476d8db10ea9001e70f80070de61bc41c38311034e16046b0800f003e1acc4f58a3b041a15ec0a381e1226a36b434487c90be613244e8883727be0e9a00fc00f013d001e2bd801f0b0200e43f6800f03ce19c40d3892b0f9a1aec22c808509d224340d88d610006109c2128b5d00f2001c76d8755137e36c489a803280f30d745cd4039803e1cc4018c44100062a44013401f8b02000c007857b003e079c49582cf0be600d4007814705024d4c05b960f0381007e2c082e51ac219c4495801f00f21f3401d90db0be1007e4958671001e0b3c3f6831f0f9a436c0a384272daa17c406480a8800719c40078003003e24ac01889b1063e1f3486d8099028d00c60d3800f003e00141a08003182215ec49586710fda1f340188a9d1361007e2c38441003e021c013844d01c1007e007915f068215f402680030ce211046b0881d004e141401f81e501a628e429981a7003e01f40fb4003834e0d04338800f0de600e406d80cf0af616042c38a3b00be26c435986a52cfa3da400d80d7047e059c00183530379035e00d86f30de20c44007830d084a04f406b8b930ada01a6034861e807308cc01c800f1e021bbc7314039801e457c0028583068215f4188803901c2141413284b70d6603a40d3867101d605fc226876f014503ae14493e281c3003c002858301d2457c00d84f509f6070a06dc6f30de20d0468f40d9801e28ea069cee707ad032e769852e818f003c31e40bf9e0212c205cc959236102de023813e81674f643d440a3a7aa005a050c10501310236098862e804f009c04e800f1cf21ea43c0808d0b0e061413e408d9cf201343d48063012e1e040bf81d10142097c19883011a0e193434280a31baa233c2be85870b0618f422694130119028673c804d0f52018c04b878102fe069c134899d0b0e160c31e844d011b451c95d808c804f) (ReplayFast.packedGroup 6 0x16c00d804d19824e8c2118047175100e666b87dd00b200ec01c8275196e05ec304806d11b22ea44758047082a4b74652404d99ae00ec01c811b009a2ea4023801b003e04bc0a3401b807600e466b861100b601345d48047082a32940fa89ff18c6301c13d8cc109d21f7450f80c1019a0314aca938900362cfc9c688a7004e41ec03a828f12d5016e3088cd7007600e40da930717524c9c652405999ae0ff401d8039008e2ea4026c11f0015011e01d80390c260eb40b68791167e41d43e08cd5197e0a7c664403b806e2a8a01cc11b1a0a18440f84037801e051c01ac05b001200dc02d803b007200d4b038131062218f4b6b86bb03c6243405c403b806e0c44b6b890d026e1ea403196d5055500e601a8135025a016c0088037008e18cc05280390b0e1cc47e78006807318f401bc035006e0264086813100220c2c3578b17007651ac01c89650c5100e601b809906161abc01c8200807700dc04c805b006a028c9ea830b0d5e4ce201bc03700760c2c059403ba7621abc3d44037806e0c2ca0f87a8806f016c01b8039006a11ec2cf956300e61a44860822b077a39fc185828b0e9900e622080a1004d00de188800b006e009c220830b00fe04c473c85011c6a002201bc30b08460c4473c88590f5100be0098002801b0dec55f800c805b4cc400b402583160e0c1bf84170091008613f83df0291007e0078ef7057a3c9200ec0130d75006e00d861503ea00749ab8cbf0ad2095c3e481fd1b222cbc9e2401d8c2a56546c393d5003a1cbc00986b6803b1854aca80c727a9006e30a84d11e6a07bc28a857d0a41004e00e80250026040400d866f004a004c00f801d0622069c0078021006e1af4a4d8e1f021612e46e7821b1d8e15b43f980688043009400e84b1001e2cf400d8587001e00cc1b6817680371bcc37880250026007c00e8311034e003c016802f0112023c258801b033615b4144803904264a2c0c2820902c202b401084cf014d00de012801d096100be01686f1004a004c00f801d0622069c00780c7061a12c410d924b1d8e011c89591e50fe615b40268522805b009400e84b8804b007c18881a7001e009451d803b0d6a01640168017006e4e9c1d98a051736051c3938063012e0114267402d80761ad400781a7004a28ec37986f1003a00b429a826304ce12549ea402d8622069c00e86f10de600940078a3b00761ad45178059003e4e9c2b187d900be00bc2858509005a3a2c01f89d10e7e0bf43038ab700ba018c66881d31f6d00be00783111736017c01d8311003e158c00781a7004a28ec9d387d9003a1bc437986b5145e0164745803f0e7e019c1a78277005d019e17e8607156e184428a8a092735017e0078147007614346b0800f0622069c0128a3b003e1bcc35a801d0de2016489a805d834e28bc5cd89d11d16187c17e80d10e7d016601d86b5001e0c440d380251476007c00e859f1ac2387cb86851b274e016424784a51e3642ac3b491310b0e001c1768d6d1c35016600e859f001e0c442499135106d00ee00f874b006f00743788535034e003c133802d801e1322012c01f003a069c359810b0e95007e3798025003e0074368853504c609649d881a702165c3401686b509a2024c0078d0307461c446a58cf9085900b600f801d0da2009429a8115276228fa012c00f0f51007e007803f003e1f94a54922b0e9203243d4401f804a19bc00e8311001e00b400984b1293604742c38581003e35b401d85992cc500b6012803f001e1bcc378802d1a3d00be49b81dc805b0c441868b9b01760db404087a8804b00b400791470c7a00940178cd8804b007401284b0805f0c44007863d005a451c5528cc301fe302401f830d173628d405d83590f522eac1088080805b00742cf80258882009a00ec037005e0094009800f28ca00742418065028d00760078147004a004c01782470de200740d3800f00b2190c3378a3b062203d404a83830b265b1459e802c80b3009400986f3003a003c35e86a52d060964216402f801e007484b802f004a0074188805900ba19c48bf405d804a11ac017801d0026016418880f508e6003c4b3949b00ba047413e85230ada2afc6ec810705da46645e6405d831a08c202cc00f167900be007801d167a0094009802f062200fc35080370c3206ec2c5866f0b5601da01bc00f003a425a017c02508e2003c4b38013003a0c444fa8569167a051ca3981a7001e1a842c7858b0cde0474b3d86132936355cb6189dd06f1009600e8311001e2cf45cd401d8622003c0a386ef003a00940178a0920d6587a012c6f3001e051c0328311006e2e6cb0f804518e65a0c63094ad0f9200949134037801e007431e81470dde0c440099473061a109401b861d00b245fc925823700ce350402f833b0d5a01740028dda80cf051c188829080b300dc212801328ca3c04007814700ca069c02c848304ce5a0a02cc1a1244e07742bc817f12de0e9a01bc425001e051c186801328ca51cc00e86ef00ca0c4401b8059090625146a0805f190a077202fd17f2496029a02cc013062200dc20c80f50f9251cc780800f003a18f437986f1028e1bbc0d3846b2d060cb449789c1011e263ca2a8836806f1f24212800f028e004ca3294731e02007431e86f30de21bbc0328311006e11acb41832d04c604441cf87f3005a023c2f084ce805b))) (q (ReplayFast.packedGroup 6 0x3ca358005003a0c2412f82590226043c02d80990ba21444076805b021e044c131805d00920292006c46b0471002e002803f003a0024005844d014d002e0048013003a006c486800b0086113400880692015002e2268013001e0614639827f0086051c267801f209e491c04780470cde008a003c0ed030d00160498009000a001c00c800f097600bc0304005800e003c00c801300c20014005828900f1002e0038019001e018400e8863261614cc284802f002630d2002c00f000a001c00c8061005e12c403286a7251e007431e80130016021c431853309aa005413f8028800b0074003800f0c7a00640098005125601bc258806100ca0084005808710c6045c26a800d002a1094014c08f00d9008600e8005000e0064284806f004208cc0098005125601bc00e8509000e006400780610c7a049c03c80ad10c64c2c36e82ed157e109c2b94021800e006400780610c7a005c4f88207001e18840744005800e003c31e801900260184299806700f2457c00285e5046601f44f8400d8026001c007863d0032457c04282d5001a049c0258ee905da02b2003c0190026001c6cf8d13084e1fb469b890d0d4a5b543a380090042024c82c9482800f003c00380190042004c00e866f001e1fb448687cd0fce5adc216825900e2520a010c5870065006600c802100360cea010c14d02a2003c00f8075028d007e007827f03b9006600480130f9a0064b6a921c8033004c00c800f028e007ca35801d0e1a021421293bf00aa02dc7ab401f8032003c0a3807500261e8cb6a931f010a109c10a401b80261f3200cc013001e47040cf827f03ba023c0a680431112014c05187cd067900260078007828e000600d808b003a003c000817f06ba0022000c00100261f34045800f0836109401a87ed00420064003805900c1001e0458001084a004c3e6800f0042006400f8007083600d43f6801d260e028403040218116000400987cd0836109400784cf008a008404f8e1104d2018c04a4021803e001c045800100261f3420d80350fda1094007805900c2451c9df83390282026c054401f800e022c00080130f9a106c01a87ed084e109400780290156049c074802103324efc1f1801903ba014c19a808d008a020c02c86e2800f022c0008013121a1f3420d80350fda00742898509000e007a014c08b0002004c48687cd083600d43f68425003a003c04b8029005614342898509003e01848a385330332006460493212dee167a01ac4250026003c31e96d51a26367c00c969104be2544021402b8026007402883fd001e1fb4055803b185a5ccc3db8d5a8003004c0008037005606140008013006e00ac0208035005e163a020c035030a133c0574037835e006a01ac0130002016448687cd00be001e29980428003004c045800f0002451c689836d1b3e0ddc3d4801b01020c041ae8951084a228a000c013121a1f3400780370cde017ca93800101961ea2000c08b006e0ddc1b68007013a0104009890d0dd2367c34c83fd003a13a4007824f0002111c446918b0eba336401a8cc318de180433d84cd120500de0078073001e022405780368113003c2678088815f003c03540938026010a045c00f017a022200fc013003a1434007863d00b2093c00f9147011501ce73c87a900e6018c04940ad98ca276468840aba196249c8ab876922a1009630b80248117022c60440a99af607e201ec0270f5211047fa40378156354401e80a9228245343358037003502a6055803d1aa2199c15e801b2176430c01bc1af286500260d38037001100be01b802e800700dc00140a7806e3212015c037005502960d38a00809f00dc02740a3834e0672050c03703fd027e0d382668137069c0e94099834e05d204bc037015d01c60d38070812b069c4964093806e0602045c0371615022601b8b9a810f00dca6d4085806e037a041c1a7138101fe01b8a5680fb00dc88c407b806e2af203cc0371f1901de01b8a6480eb00dc9254073806e2822036c1a7010501a60d3836280cf00dc858405f834e59ea02ec1a72c99016e0d3898c80b300dc54e404d806e2b22023c1a70f7d010e01b8312807700dc5404035806e2a92016c2ab0ea625c200dc03501350056856802c8013185c981812f12c500060078c070076006c000944d1752005466b8411008e002402180bd1546318c59f877d016a34347864047980e00045d48cd7082209bc00d8571199d010e01d8043017a2cfa021d3b70b7e022c664403b800200ec551877d19ae006c667800117520ff413787dd1c8900ee01a810880031aec66b81a70076301c13d8015000205fc49b8193194a010c63189ff07960d72021c1dd07a20f14685403b806a096a000cb3f04e6006c66786010f1a09ec00a8aa30002318c0c5963d083210fc9db8ca502a6101c46b936910fe1c5c0784001967e006c667860104f600541a0840d129a33543f3803b194a10546b881930cfa4d64000403b967e006c6678601081a253466a8aa3002a00ec211809b00f60edc73e403b87aa0d0413d801526b242649a18c90802b00dc01d4009801200d43e780148077006c6678cd70f1a1f742fe8aa304ea00ec65b835f008e3b842f18cc1097a14cc61e80fd0085011e13a824b0087010c06a800a8077006c667861717522a8c66b87dd0c0e301a01cd1ff099d006e01d8cd70072) (q (ReplayFast.packedGroup 3 0x1e00e8009089a002c9bf800f000a1d7400987cd002e010c0a38321014e000c1c185930b1e019c0268425084e144c2d685ab015a039c0184003801e00f405387a929d61d4c1c187a31a96109c02b4001800a002c00e8013001e000420b81f329d60244338866f004900060098043003a185c0028001044a007400a8013001e000ca93818b04f61064b85823f20be051a001c66f001e18f4002801308320212000c01d002a004418083030002004c48680050016003c0018007003214d423b8dd7005900660008013001e016473c4003802611040018026802b004c0d8867105890046002800f00221f14b1940118016) (ReplayFast.packedGroup 2 0x2c0098009001a002c0028009000e00742268013121a1f34000800f0eba000c38b805f0976004492387a900ee01ec033804d00fe1044a734011a36a51ac2bb85db0a29001e0c281a1003d000e004801d089a12ec003800b26fe003c002875d00261f3405380030b26163c027803900d5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40282 : (runProg 6 (evenMask 217) (s40282,get4 s40282 0) p40282).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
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
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h18 h20 h48 h82 h84 h86 h88 h96 h104 h106 h108 h116 h118 h126
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s40282 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3359,Z7422,(R u1 Z3 1)⟩,⟨Z669,Z4460,Z669,Z669⟩,⟨Z1506,(R Z5373 u86 86),Z1506,Z1506⟩,⟨(R u48 Z2351 48),Z6600,(R u48 Z2351 48),(R u48 Z2351 48)⟩⟩,⟨⟨(R u20 Z161 20),Z3593,Z7622,(R u20 Z161 20)⟩,⟨(R u96 (R u79 Z792 79) 96),(R Z4797 u86 86),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1815,(R Z5576 u126 126),Z1815,Z1815⟩,⟨(R u113 Z2633 113),Z6829,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3831,(R Z7726 u108 108),(R u15 Z315 15)⟩,⟨(R u88 Z1161 88),Z4956,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z1948 u54 54),(R Z5837 u126 126),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u49 Z2932 49),Z6981,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z499,(R Z4118 u126 126),Z499,Z499⟩,⟨(R Z1339 u82 82),(R (R Z5087 u86 86) u126 126),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u106 Z2179 106),Z6252,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R Z3119 u116 116),(R Z7125 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3420,(R Z7441 u116 116),(R u65 Z28 65)⟩,⟨Z705,Z4580,Z705,Z705⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5405 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u48 Z2465 48),(R Z6676 u108 108),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨(R u1 Z195 1),Z3656,Z7648,(R u1 Z195 1)⟩,⟨Z960,Z4863,Z960,Z960⟩,⟨Z1833,(R Z5652 u126 126),Z1833,Z1833⟩,⟨(R u118 (R u113 Z2727 113) 118),(R (R Z6866 u104 104) u116 116),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨Z375,Z3868,Z7758,Z375⟩,⟨Z1248,Z4983,Z1248,Z1248⟩,⟨Z1990,Z5950,Z1990,Z1990⟩,⟨Z2980,(R (R Z7017 u104 104) u108 108),Z2980,Z2980⟩⟩,⟨⟨(R u79 Z545 79),(R Z4186 u126 126),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1389 u95 95),Z5148,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2204,(R Z6332 u108 108),Z2204,Z2204⟩,⟨(R Z3175 u126 126),(R (R Z7164 u108 108) u116 116),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3464,(R (R Z7480 u108 108) u116 116),(R u18 (R u1 Z45 1) 18)⟩,⟨Z723,Z4700,Z723,Z723⟩,⟨Z1712,Z5475,Z1712,Z1712⟩,⟨(R u113 Z2525 113),(R Z6728 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨Z247,Z3706,(R (R Z7670 u104 104) u116 116),Z247⟩,⟨(R u20 Z990 20),Z4891,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1879,Z5765,Z1879,Z1879⟩,⟨Z2806,Z6917,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z421 1),Z3980,(R (R Z7820 u104 104) u116 116),(R u1 Z421 1)⟩,⟨Z1288,Z5019,Z1288,Z1288⟩,⟨(R u48 Z2038 48),Z6032,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3042,Z7069,Z3042,Z3042⟩⟩,⟨⟨Z587,(R Z4308 u86 86),Z587,Z587⟩,⟨Z1423,Z5170,Z1423,Z1423⟩,⟨Z2250,Z6460,Z2250,Z2250⟩,⟨(R u127 Z3248 127),Z7332,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3531,(R Z7585 u116 116),(R u65 Z116 65)⟩,⟨(R u79 Z750 79),Z4758,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1774,Z5546,Z1774,Z1774⟩,⟨Z2541,Z6775,Z2541,Z2541⟩⟩,⟨⟨Z275,Z3763,Z7696,Z275⟩,⟨(R Z1072 u86 86),Z4919,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1919,Z5794,Z1919,Z1919⟩,⟨Z2859,Z6942,Z2859,Z2859⟩⟩,⟨⟨Z470,(R Z4058 u86 86),Z470,Z470⟩,⟨(R u18 Z1308 18),Z5049,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R Z2104 u42 42),Z6112,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3082,Z7108,Z3082,Z3082⟩⟩,⟨⟨(R Z616 u108 108),(R Z4366 u126 126),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1479,(R Z5328 u86 86),Z1479,Z1479⟩,⟨(R Z2318 u47 47),Z6532,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u63 (R u48 Z3270 48) 63),Z7354,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3380,Z7426,(R u1 Z9 1)⟩,⟨Z686,Z4480,Z686,Z686⟩,⟨Z1510,(R Z5380 u86 86),Z1510,Z1510⟩,⟨(R u48 Z2362 48),(R Z6620 u116 116),(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨Z176,Z3613,(R Z7627 u116 116),Z176⟩,⟨(R u20 (R u18 Z875 18) 20),Z4817,(R u20 (R u18 Z875 18) 20),(R u20 (R u18 Z875 18) 20)⟩,⟨Z1820,(R Z5586 u126 126),Z1820,Z1820⟩,⟨(R Z2645 u116 116),(R Z6836 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u79 Z331 79),Z3847,Z7733,(R u79 Z331 79)⟩,⟨(R Z1181 u95 95),(R Z4965 u126 126),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u118 Z1958 118),(R Z5862 u126 126),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u113 Z2947 113),Z6986,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u106 Z503 106),Z4132,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1363,Z5105,Z1363,Z1363⟩,⟨(R (R u106 Z2183 106) u108 108),(R Z6268 u104 104),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z7134 u116 116),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3436,(R Z7448 u108 108),(R u65 Z32 65)⟩,⟨Z710,Z4600,Z710,Z710⟩,⟨(R u96 (R u88 Z1649 88) 96),(R Z5415 u86 86),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u48 (R Z2475 u47 47) 48),Z6700,(R u48 (R Z2475 u47 47) 48),(R u48 (R Z2475 u47 47) 48)⟩⟩,⟨⟨(R u1 Z207 1),Z3668,(R Z7655 u108 108),(R u1 Z207 1)⟩,⟨(R Z966 u84 84),Z4868,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1837,Z5678,Z1837,Z1837⟩,⟨(R u113 Z2738 113),(R Z6882 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z380,Z3875,(R (R Z7777 u104 104) u108 108),Z380⟩,⟨(R Z1261 u17 17),(R Z4990 u126 126),(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨Z2015,Z5980,Z2015,Z2015⟩,⟨(R Z2991 u42 42),Z7026,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4262 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1394,Z5154,Z1394,Z1394⟩,⟨(R Z2214 u47 47),Z6408,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R Z3199 u54 54),(R Z7171 u116 116),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3489,Z7569,(R u65 Z66 65)⟩,⟨(R u15 Z731 15),(R Z4728 u126 126),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1736 u42 42),Z5506,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2529 113),Z6737,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨Z255,Z3729,(R Z7675 u116 116),Z255⟩,⟨Z1027,Z4901,Z1027,Z1027⟩,⟨Z1893,Z5776,Z1893,Z1893⟩,⟨(R u63 Z2821 63),Z6922,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4000,(R (R Z7827 u104 104) u116 116),(R u65 Z434 65)⟩,⟨(R u18 Z1293 18),Z5024,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2042,Z6056,Z2042,Z2042⟩,⟨(R u127 Z3051 127),(R Z7079 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z591,Z4318,Z591,Z591⟩,⟨Z1430,Z5184,Z1430,Z1430⟩,⟨(R u48 Z2260 48),(R Z6476 u108 108),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u127 Z3253 127),(R Z7336 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3542,Z7591,(R u65 Z127 65)⟩,⟨(R (R u79 Z757 79) u95 95),Z4763,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1789,Z5551,Z1789,Z1789⟩,⟨(R u49 Z2549 49),Z6783,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z286,Z3771,(R Z7702 u116 116),Z286⟩,⟨(R u18 Z1082 18),(R Z4939 u86 86),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z1924,Z5805,Z1924,Z1924⟩,⟨(R (R Z2882 u24 24) u54 54),Z6962,(R (R Z2882 u24 24) u54 54),(R (R Z2882 u24 24) u54 54)⟩⟩,⟨⟨(R Z483 u42 42),Z4068,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1318,(R Z5056 u126 126),Z1318,Z1318⟩,⟨(R u106 Z2110 106),Z6132,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3087,Z7112,Z3087,Z3087⟩⟩,⟨⟨(R u15 Z622 15),Z4384,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1483,(R Z5334 u86 86),Z1483,Z1483⟩,⟨Z2330,Z6545,Z2330,Z2330⟩,⟨(R u127 (R u96 Z3299 96) 127),(R Z7367 u116 116),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3395,Z7430,(R u65 Z20 65)⟩,⟨Z691,(R Z4510 u126 126),Z691,Z691⟩,⟨Z1520,(R Z5385 u86 86),Z1520,Z1520⟩,⟨(R u106 Z2379 106),(R Z6640 u104 104),(R u106 Z2379 106),(R u106 Z2379 106)⟩⟩,⟨⟨Z185,Z3635,(R Z7638 u108 108),Z185⟩,⟨(R u20 (R u18 Z879 18) 20),Z4823,(R u20 (R u18 Z879 18) 20),(R u20 (R u18 Z879 18) 20)⟩,⟨Z1824,Z5614,Z1824,Z1824⟩,⟨(R u20 Z2665 20),(R Z6843 u108 108),(R u20 Z2665 20),(R u20 Z2665 20)⟩⟩,⟨⟨(R u79 Z341 79),Z3855,(R Z7738 u116 116),(R u79 Z341 79)⟩,⟨(R u96 (R u88 Z1228 88) 96),Z4970,(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨(R u118 Z1969 118),Z5874,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u113 Z2956 113),Z6991,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z512,Z4140,Z512,Z512⟩,⟨Z1370,Z5113,Z1370,Z1370⟩,⟨(R u106 Z2187 106),(R Z6284 u116 116),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u63 Z3136 63),Z7146,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3451,(R Z7461 u104 104),(R u1 Z37 1)⟩,⟨Z715,Z4628,Z715,Z715⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5422,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 (R Z2479 u47 47) 48),Z6716,(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩⟩,⟨⟨(R u65 Z226 65),Z3683,Z7661,(R u65 Z226 65)⟩,⟨(R u20 (R u18 Z973 18) 20),Z4874,(R u20 (R u18 Z973 18) 20),(R u20 (R u18 Z973 18) 20)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),(R Z5707 u126 126),(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨(R u113 Z2745 113),Z6891,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u88 Z391 88),Z3880,(R Z7795 u116 116),(R u88 Z391 88)⟩,⟨Z1267,Z4999,Z1267,Z1267⟩,⟨(R Z2025 u104 104),Z5996,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u106 Z3007 106),(R Z7031 u116 116),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z569,(R Z4284 u86 86),Z569,Z569⟩,⟨(R u20 Z1402 20),Z5159,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R Z2236 u108 108),(R Z6424 u104 104),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3233 63),(R Z7304 u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨Z88,Z3496,(R Z7573 u108 108),Z88⟩,⟨(R u15 Z738 15),Z4737,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1751,Z5515,Z1751,Z1751⟩,⟨(R u113 Z2533 113),Z6747,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨Z261,Z3739,(R Z7682 u116 116),Z261⟩,⟨(R Z1044 u17 17),Z4907,(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨Z1899,Z5781,Z1899,Z1899⟩,⟨(R u127 Z2840 127),Z6931,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4028,(R (R Z7843 u108 108) u116 116),(R u65 Z446 65)⟩,⟨Z1298,Z5030,Z1298,Z1298⟩,⟨(R u48 Z2047 48),Z6072,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u127 Z3062 127),Z7097,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z602,Z4334,Z602,Z602⟩,⟨(R u96 Z1439 96),(R Z5191 u126 126),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2295,Z6496,Z2295,Z2295⟩,⟨(R u127 Z3258 127),(R Z7340 u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨Z139,Z3561,Z7597,Z139⟩,⟨(R u15 Z763 15),(R Z4786 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1799,(R Z5558 u126 126),Z1799,Z1799⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6809,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩⟩,⟨⟨Z295,Z3794,(R Z7712 u104 104),Z295⟩,⟨Z1129,(R Z4944 u86 86),Z1129,Z1129⟩,⟨Z1929,Z5814,Z1929,Z1929⟩,⟨(R u118 (R u88 Z2889 88) 118),Z6972,(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨Z488,Z4086,Z488,Z488⟩,⟨Z1326,(R Z5076 u86 86),Z1326,Z1326⟩,⟨(R u106 Z2116 106),Z6148,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3093,Z7117,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z646 79),Z4404,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1493,(R (R Z5339 u86 86) u126 126),Z1493,Z1493⟩,⟨Z2341,(R Z6560 u116 116),Z2341,Z2341⟩,⟨Z3322,(R Z7385 u116 116),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3412,Z7436,(R u65 Z24 65)⟩,⟨Z697,Z4566,Z697,Z697⟩,⟨(R u96 Z1538 96),(R Z5391 u86 86),(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨(R (R Z2398 u112 112) u126 126),Z6660,(R (R Z2398 u112 112) u126 126),(R (R Z2398 u112 112) u126 126)⟩⟩,⟨⟨(R Z191 u84 84),Z3642,Z7644,(R Z191 u84 84)⟩,⟨(R u20 Z924 20),Z4840,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1829,Z5629,Z1829,Z1829⟩,⟨Z2700,(R Z6853 u116 116),Z2700,Z2700⟩⟩,⟨⟨Z349,Z3862,(R Z7745 u116 116),Z349⟩,⟨Z1238,(R Z4978 u126 126),Z1238,Z1238⟩,⟨Z1978,Z5914,Z1978,Z1978⟩,⟨Z2966,Z7003,Z2966,Z2966⟩⟩,⟨⟨(R u15 Z531 15),Z4155,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1377,Z5125,Z1377,Z1377⟩,⟨Z2192,Z6312,Z2192,Z2192⟩,⟨(R u127 Z3163 127),(R Z7154 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3458,(R (R Z7469 u104 104) u108 108),(R u18 (R u1 Z41 1) 18)⟩,⟨Z719,Z4684,Z719,Z719⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5452,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2515 49),Z6723,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3697,Z7666,(R u65 Z237 65)⟩,⟨(R u20 Z980 20),Z4880,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),Z5759,(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨(R u118 (R Z2802 u86 86) 118),(R Z6896 u108 108),(R u118 (R Z2802 u86 86) 118),(R u118 (R Z2802 u86 86) 118)⟩⟩,⟨⟨Z406,(R Z3911 u86 86),Z7807,Z406⟩,⟨Z1283,Z5013,Z1283,Z1283⟩,⟨(R u48 Z2032 48),(R Z6012 u108 108),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u63 Z3023 63),Z7057,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z580,(R Z4296 u86 86),Z580,Z580⟩,⟨(R u20 Z1409 20),(R Z5164 u126 126),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2241,(R Z6440 u116 116),Z2241,Z2241⟩,⟨(R u63 Z3240 63),Z7323,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3517,Z7580,(R u1 Z101 1)⟩,⟨(R u79 Z744 79),Z4745,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u106 Z1756 106),Z5530,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2537 113),Z6768,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z268,Z3759,(R Z7690 u104 104),Z268⟩,⟨Z1065,Z4912,Z1065,Z1065⟩,⟨Z1906,(R Z5788 u126 126),Z1906,Z1906⟩,⟨(R u127 Z2849 127),Z6938,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4046 u126 126),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1304,Z5042,Z1304,Z1304⟩,⟨Z2053,Z6088,Z2053,Z2053⟩,⟨Z3074,(R Z7102 u108 108),Z3074,Z3074⟩⟩,⟨⟨Z612,Z4350,Z612,Z612⟩,⟨Z1469,(R Z5319 u86 86),Z1469,Z1469⟩,⟨Z2303,Z6512,Z2303,Z2303⟩,⟨(R u63 Z3265 63),(R Z7348 u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3577,Z7611,(R u20 Z155 20)⟩,⟨(R u79 Z786 79),(R Z4791 u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1810,(R Z5565 u126 126),Z1810,Z1810⟩,⟨(R u49 Z2598 49),(R Z6822 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R Z299 u86 86),Z3827,(R Z7717 u104 104),(R Z299 u86 86)⟩,⟨(R Z1154 u24 24),(R (R Z4951 u86 86) u126 126),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1937,Z5826,Z1937,Z1937⟩,⟨(R u49 Z2921 49),Z6976,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u106 Z495 106),Z4100,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R Z1335 u82 82),(R Z5082 u86 86),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R u106 Z2169 106),Z6168,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3097,(R Z7121 u104 104),Z3097,Z3097⟩⟩,⟨⟨(R u79 Z657 79),(R Z4420 u126 126),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1497 u95 95),(R Z5350 u86 86),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2345,Z6580,Z2345,Z2345⟩,⟨Z3327,(R Z7396 u116 116),Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3372,Z7423,(R u1 Z4 1)⟩,⟨Z671,Z4464,Z671,Z671⟩,⟨Z1507,(R Z5374 u86 86),Z1507,Z1507⟩,⟨(R u48 Z2352 48),(R Z6604 u104 104),(R u48 Z2352 48),(R u48 Z2352 48)⟩⟩,⟨⟨Z163,Z3594,(R Z7623 u108 108),Z163⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4798 u86 86) u126 126),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1817,Z5579,Z1817,Z1817⟩,⟨(R u113 Z2634 113),(R Z6832 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3832,(R Z7727 u116 116),(R u15 Z318 15)⟩,⟨(R u88 Z1162 88),Z4960,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z1955,Z5855,Z1955,Z1955⟩,⟨(R u113 Z2940 113),Z6982,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4126 u86 86),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R Z1340 u82 82),Z5093,(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨(R u106 Z2180 106),Z6256,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R Z3120 u108 108),Z7127,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3432,Z7443,(R u65 Z29 65)⟩,⟨Z706,Z4582,Z706,Z706⟩,⟨(R u96 (R u88 Z1643 88) 96),(R Z5406 u86 86),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R u48 Z2466 48),(R (R Z6680 u108 108) u116 116),(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨(R u1 Z200 1),Z3661,(R Z7649 u116 116),(R u1 Z200 1)⟩,⟨Z961,Z4865,Z961,Z961⟩,⟨Z1834,Z5663,Z1834,Z1834⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z6868 u104 104),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R Z377 u24 24),Z3871,(R (R Z7760 u108 108) u116 116),(R Z377 u24 24)⟩,⟨(R Z1257 u17 17),Z4985,(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨Z1993,Z5956,Z1993,Z1993⟩,⟨(R Z2986 u42 42),(R Z7018 u104 104),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4188 u126 126),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1390 u95 95),Z5149,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R Z2210 u47 47),Z6336,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3184,(R Z7166 u108 108),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3465,(R Z7483 u116 116),(R u65 Z62 65)⟩,⟨(R u15 Z726 15),Z4704,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1733 u42 42),Z5479,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2526 113),Z6732,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨Z249,Z3716,(R Z7672 u104 104),Z249⟩,⟨(R (R u20 Z995 20) u24 24),Z4892,(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z1881,Z5766,Z1881,Z1881⟩,⟨(R u63 Z2808 63),Z6919,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z424 1),(R Z3986 u86 86),(R (R Z7823 u104 104) u108 108),(R u1 Z424 1)⟩,⟨(R u18 Z1290 18),(R Z5020 u126 126),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u48 Z2039 48),Z6040,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u127 Z3045 127),Z7070,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z588,(R (R Z4310 u86 86) u126 126),Z588,Z588⟩,⟨Z1424,Z5178,Z1424,Z1424⟩,⟨Z2251,Z6464,Z2251,Z2251⟩,⟨(R u127 Z3249 127),Z7333,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3536,Z7587,(R u65 Z117 65)⟩,⟨(R u79 Z751 79),Z4759,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1783,Z5548,Z1783,Z1783⟩,⟨(R u49 Z2543 49),(R Z6776 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨Z277,Z3764,Z7697,Z277⟩,⟨(R Z1074 u86 86),(R Z4920 u126 126),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1920,(R Z5795 u126 126),Z1920,Z1920⟩,⟨Z2876,(R Z6943 u116 116),Z2876,Z2876⟩⟩,⟨⟨Z471,(R Z4060 u86 86),Z471,Z471⟩,⟨Z1311,(R Z5050 u126 126),Z1311,Z1311⟩,⟨(R Z2105 u42 42),Z6120,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3083,Z7109,Z3083,Z3083⟩⟩,⟨⟨(R Z617 u108 108),Z4370,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1480,(R Z5330 u86 86),Z1480,Z1480⟩,⟨(R Z2319 u47 47),Z6536,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7355 u104 104),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3392,(R Z7427 u104 104),(R u1 Z12 1)⟩,⟨Z688,Z4492,Z688,Z688⟩,⟨Z1517,(R (R Z5381 u86 86) u126 126),Z1517,Z1517⟩,⟨(R u48 Z2363 48),Z6628,(R u48 Z2363 48),(R u48 Z2363 48)⟩⟩,⟨⟨Z178,Z3620,Z7629,Z178⟩,⟨(R u20 (R u18 Z876 18) 20),Z4818,(R u20 (R u18 Z876 18) 20),(R u20 (R u18 Z876 18) 20)⟩,⟨Z1821,Z5596,Z1821,Z1821⟩,⟨(R u20 Z2656 20),Z6838,(R u20 Z2656 20),(R u20 Z2656 20)⟩⟩,⟨⟨(R u79 Z334 79),Z3848,(R Z7734 u104 104),(R u79 Z334 79)⟩,⟨(R u96 (R u88 Z1216 88) 96),Z4966,(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨(R u118 Z1960 118),(R Z5867 u126 126),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u113 Z2952 113),(R Z6987 u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u106 Z504 106),Z4134,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1364,Z5106,Z1364,Z1364⟩,⟨(R (R u106 Z2184 106) u108 108),Z6272,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨Z3124,Z7136,Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3437,(R Z7450 u116 116),(R u65 Z34 65)⟩,⟨Z711,Z4604,Z711,Z711⟩,⟨(R u96 (R u88 Z1650 88) 96),(R (R Z5416 u86 86) u126 126),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u48 (R Z2476 u47 47) 48),(R Z6708 u116 116),(R u48 (R Z2476 u47 47) 48),(R u48 (R Z2476 u47 47) 48)⟩⟩,⟨⟨(R u1 Z213 1),Z3670,(R Z7657 u116 116),(R u1 Z213 1)⟩,⟨(R Z967 u84 84),Z4870,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1838,Z5685,Z1838,Z1838⟩,⟨(R u113 Z2739 113),Z6888,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u88 Z382 88),Z3876,(R (R Z7779 u104 104) u116 116),(R u88 Z382 88)⟩,⟨Z1262,Z4992,Z1262,Z1262⟩,⟨Z2016,Z5984,Z2016,Z2016⟩,⟨(R u106 Z2994 106),(R Z7027 u108 108),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4266 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u20 Z1396 20),Z5155,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2229,Z6412,Z2229,Z2229⟩,⟨Z3200,Z7295,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3491,Z7570,(R u65 Z68 65)⟩,⟨(R u15 Z732 15),(R Z4732 u126 126),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1737 u42 42),(R Z5508 u126 126),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2530 113),(R Z6741 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z256,Z3733,(R Z7678 u108 108),Z256⟩,⟨Z1031,(R Z4902 u126 126),Z1031,Z1031⟩,⟨Z1894,Z5777,Z1894,Z1894⟩,⟨(R u63 Z2826 63),(R Z6925 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4002,(R Z7829 u104 104),(R u65 Z437 65)⟩,⟨Z1295,Z5026,Z1295,Z1295⟩,⟨(R u48 Z2044 48),Z6060,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u127 Z3056 127),Z7081,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z593,Z4322,Z593,Z593⟩,⟨(R u96 Z1432 96),Z5185,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u48 Z2261 48),Z6480,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u127 Z3254 127),Z7337,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3553,(R Z7592 u108 108),(R u65 Z128 65)⟩,⟨(R u15 Z759 15),Z4765,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1796,Z5553,Z1796,Z1796⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6785,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩⟩,⟨⟨Z288,Z3773,Z7704,Z288⟩,⟨Z1084,(R Z4940 u86 86),Z1084,Z1084⟩,⟨Z1925,(R Z5806 u126 126),Z1925,Z1925⟩,⟨(R (R Z2883 u24 24) u54 54),Z6965,(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩⟩,⟨⟨(R Z484 u42 42),Z4072,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1320,(R Z5073 u86 86),Z1320,Z1320⟩,⟨(R u106 Z2112 106),Z6136,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3088,(R Z7113 u108 108),Z3088,Z3088⟩⟩,⟨⟨(R u15 Z634 15),Z4388,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1490,(R Z5335 u86 86),Z1490,Z1490⟩,⟨Z2331,Z6548,Z2331,Z2331⟩,⟨Z3317,(R (R Z7378 u104 104) u108 108),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3397,(R Z7431 u116 116),(R u65 Z21 65)⟩,⟨Z694,(R Z4512 u126 126),Z694,Z694⟩,⟨(R u96 Z1527 96),(R Z5387 u86 86),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u106 Z2381 106),(R (R Z6644 u104 104) u116 116),(R u106 Z2381 106),(R u106 Z2381 106)⟩⟩,⟨⟨(R Z188 u84 84),Z3637,(R Z7640 u116 116),(R Z188 u84 84)⟩,⟨(R u18 (R Z889 u17 17) 18),Z4824,(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨Z1825,Z5615,Z1825,Z1825⟩,⟨(R u20 Z2666 20),(R Z6845 u116 116),(R u20 Z2666 20),(R u20 Z2666 20)⟩⟩,⟨⟨(R u79 Z343 79),Z3858,Z7740,(R u79 Z343 79)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z4973,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u118 Z1970 118),Z5890,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u113 Z2958 113),Z6992,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z518 15),Z4142,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1371,(R Z5114 u126 126),Z1371,Z1371⟩,⟨(R (R u106 Z2188 106) u108 108),Z6292,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u63 Z3140 63),(R Z7149 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3452,(R Z7463 u108 108),(R u18 (R u1 Z38 1) 18)⟩,⟨Z716,Z4640,Z716,Z716⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5425,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2509 49),Z6719,(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3684,(R Z7662 u108 108),(R u65 Z227 65)⟩,⟨(R u20 (R u18 Z974 18) 20),(R Z4875 u126 126),(R u20 (R u18 Z974 18) 20),(R u20 (R u18 Z974 18) 20)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5753,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u118 Z2782 118),Z6892,(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨(R u88 Z393 88),Z3881,(R (R Z7798 u104 104) u108 108),(R u88 Z393 88)⟩,⟨Z1268,Z5000,Z1268,Z1268⟩,⟨(R Z2027 u104 104),Z6000,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u106 Z3011 106),(R Z7035 u116 116),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨Z575,(R Z4290 u86 86),Z575,Z575⟩,⟨(R u20 Z1403 20),Z5160,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R Z2237 u108 108),Z6428,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3234 63),Z7320,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3508,Z7574,(R u1 Z91 1)⟩,⟨(R (R u15 Z741 15) u47 47),Z4741,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u106 Z1752 106),Z5519,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2534 113),Z6764,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨Z262,Z3741,Z7684,Z262⟩,⟨(R Z1046 u17 17),Z4908,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z1900,(R Z5782 u126 126),Z1900,Z1900⟩,⟨(R u127 Z2841 127),Z6934,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4032,(R Z7845 u108 108),(R u65 Z447 65)⟩,⟨(R u18 Z1299 18),Z5033,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R u48 Z2048 48),(R Z6076 u104 104),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u127 Z3063 127),Z7098,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z603,Z4338,Z603,Z603⟩,⟨(R Z1444 u84 84),(R Z5192 u126 126),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨Z2300,Z6497,Z2300,Z2300⟩,⟨(R u127 Z3260 127),Z7342,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨Z141,Z3564,Z7599,Z141⟩,⟨(R u48 (R u15 Z765 15) 48),(R Z4787 u86 86),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1800,Z5560,Z1800,Z1800⟩,⟨(R u113 Z2575 113),Z6812,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R Z296 u86 86),Z3797,(R (R Z7713 u104 104) u108 108),(R Z296 u86 86)⟩,⟨(R Z1150 u24 24),(R Z4946 u86 86),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z1931,(R Z5816 u126 126),Z1931,Z1931⟩,⟨(R u118 (R u88 Z2900 88) 118),Z6973,(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨(R u106 Z489 106),Z4088,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1327,(R Z5078 u86 86),Z1327,Z1327⟩,⟨Z2135,(R Z6152 u108 108),Z2135,Z2135⟩,⟨Z3094,Z7118,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z647 79),Z4414,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1494 u95 95),(R Z5342 u86 86),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2342,Z6568,Z2342,Z2342⟩,⟨Z3324,Z7387,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3415,(R Z7437 u104 104),(R u65 Z25 65)⟩,⟨Z702,Z4568,Z702,Z702⟩,⟨(R (R Z1551 u86 86) u126 126),(R Z5394 u86 86),(R (R Z1551 u86 86) u126 126),(R (R Z1551 u86 86) u126 126)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6664 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨(R Z192 u84 84),Z3644,(R Z7645 u104 104),(R Z192 u84 84)⟩,⟨(R u20 Z925 20),Z4859,(R u20 Z925 20),(R u20 Z925 20)⟩,⟨Z1830,Z5630,Z1830,Z1830⟩,⟨(R u49 Z2712 49),(R Z6860 u116 116),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z353,Z3863,(R (R Z7749 u104 104) u108 108),Z353⟩,⟨Z1241,Z4979,Z1241,Z1241⟩,⟨Z1980,Z5930,Z1980,Z1980⟩,⟨Z2969,(R Z7006 u116 116),Z2969,Z2969⟩⟩,⟨⟨(R u79 Z539 79),Z4168,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1381,Z5128,Z1381,Z1381⟩,⟨Z2193,Z6316,Z2193,Z2193⟩,⟨(R u127 Z3164 127),(R (R Z7155 u104 104) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3460,(R Z7470 u104 104),(R u1 Z42 1)⟩,⟨Z720,Z4686,Z720,Z720⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5464,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2518 49),(R Z6724 u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3699,(R Z7667 u104 104),(R u65 Z238 65)⟩,⟨(R u20 (R u18 Z984 18) 20),Z4881,(R u20 (R u18 Z984 18) 20),(R u20 (R u18 Z984 18) 20)⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),(R Z5760 u126 126),(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨(R (R u118 (R Z2803 u86 86) 118) u126 126),Z6897,(R (R u118 (R Z2803 u86 86) 118) u126 126),(R (R u118 (R Z2803 u86 86) 118) u126 126)⟩⟩,⟨⟨(R u1 Z411 1),Z3915,(R (R Z7809 u108 108) u116 116),(R u1 Z411 1)⟩,⟨Z1285,Z5015,Z1285,Z1285⟩,⟨(R u48 Z2035 48),Z6016,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u63 Z3024 63),Z7058,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z581,(R Z4302 u86 86),Z581,Z581⟩,⟨Z1410,Z5166,Z1410,Z1410⟩,⟨(R u48 Z2247 48),Z6448,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u63 Z3241 63),Z7324,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3521,(R Z7581 u104 104),(R u1 Z103 1)⟩,⟨(R u79 Z746 79),Z4748,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1761,Z5542,Z1761,Z1761⟩,⟨(R u113 Z2538 113),Z6771,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z269,Z3760,Z7691,Z269⟩,⟨Z1069,Z4915,Z1069,Z1069⟩,⟨Z1913,Z5790,Z1913,Z1913⟩,⟨(R u127 Z2850 127),(R Z6939 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z455,(R Z4048 u126 126),Z455,Z455⟩,⟨(R u18 Z1305 18),Z5044,(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2083,(R Z6092 u116 116),Z2083,Z2083⟩,⟨Z3075,(R Z7104 u116 116),Z3075,Z3075⟩⟩,⟨⟨(R Z613 u108 108),Z4358,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1470,(R Z5324 u86 86),Z1470,Z1470⟩,⟨Z2304,(R Z6516 u108 108),Z2304,Z2304⟩,⟨(R u63 Z3266 63),Z7349,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3578,(R (R Z7613 u104 104) u108 108),(R u20 Z158 20)⟩,⟨(R u96 (R u79 Z787 79) 96),(R Z4793 u86 86),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1812,Z5572,Z1812,Z1812⟩,⟨(R u49 Z2608 49),(R Z6824 u108 108),(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨Z300,Z3828,(R Z7720 u116 116),Z300⟩,⟨(R u88 Z1156 88),Z4952,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1939,Z5830,Z1939,Z1939⟩,⟨(R u49 Z2926 49),(R Z6977 u108 108),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z496,Z4104,Z496,Z496⟩,⟨(R Z1336 u82 82),(R Z5083 u86 86),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R u106 Z2170 106),Z6236,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3101,Z7122,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z658 79),Z4422,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1499 u95 95),(R Z5353 u86 86),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2347,(R Z6584 u108 108),Z2347,Z2347⟩,⟨Z3335,Z7411,Z3335,Z3335⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3375,Z7424,(R u1 Z5 1)⟩,⟨Z676,(R Z4466 u126 126),Z676,Z676⟩,⟨Z1508,(R Z5376 u86 86),Z1508,Z1508⟩,⟨Z2356,(R Z6612 u108 108),Z2356,Z2356⟩⟩,⟨⟨Z172,Z3595,(R (R Z7624 u108 108) u116 116),Z172⟩,⟨(R u113 (R u65 Z856 65) 113),Z4814,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1818,(R Z5580 u126 126),Z1818,Z1818⟩,⟨(R u113 Z2635 113),(R Z6834 u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3842,Z7729,(R u15 Z320 15)⟩,⟨(R u88 Z1165 88),Z4963,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u118 Z1956 118),(R Z5856 u126 126),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u113 Z2943 113),Z6983,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u106 Z501 106),(R Z4127 u86 86),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1341,Z5100,Z1341,Z1341⟩,⟨(R u106 Z2181 106),Z6260,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R (R Z3121 u108 108) u116 116),Z7128,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3433,Z7445,(R u65 Z30 65)⟩,⟨Z708,Z4584,Z708,Z708⟩,⟨(R u96 (R u88 Z1646 88) 96),(R Z5409 u86 86),(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨(R u48 Z2467 48),(R Z6688 u108 108),(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R u1 Z201 1),Z3663,Z7652,(R u1 Z201 1)⟩,⟨(R Z964 u84 84),Z4866,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1835,Z5669,Z1835,Z1835⟩,⟨(R u118 (R u113 Z2732 113) 118),(R (R Z6875 u108 108) u116 116),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R Z378 u24 24),Z3873,(R Z7767 u116 116),(R Z378 u24 24)⟩,⟨(R Z1259 u17 17),Z4988,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R Z2001 u47 47),Z5960,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R Z2989 u42 42),(R (R Z7019 u104 104) u116 116),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4254 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1392 u95 95),Z5151,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R Z2211 u47 47),(R Z6340 u116 116),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3196,(R Z7167 u116 116),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3467,Z7567,(R u65 Z63 65)⟩,⟨(R u15 Z727 15),(R Z4708 u126 126),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1734 u42 42),Z5486,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2527 113),Z6735,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨Z250,Z3719,(R Z7673 u108 108),Z250⟩,⟨Z1023,Z4896,Z1023,Z1023⟩,⟨Z1885,(R Z5767 u126 126),Z1885,Z1885⟩,⟨(R u63 Z2814 63),Z6920,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z426 1),Z3990,(R (R (R Z7824 u104 104) u108 108) u116 116),(R u1 Z426 1)⟩,⟨Z1291,Z5021,Z1291,Z1291⟩,⟨Z2040,Z6044,Z2040,Z2040⟩,⟨(R u127 Z3049 127),Z7071,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z589,Z4314,Z589,Z589⟩,⟨(R u96 Z1426 96),Z5181,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2252,(R Z6468 u104 104),Z2252,Z2252⟩,⟨(R u127 Z3250 127),Z7334,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3539,Z7588,(R u65 Z118 65)⟩,⟨(R u79 Z753 79),Z4760,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1786,Z5549,Z1786,Z1786⟩,⟨(R u49 Z2544 49),Z6781,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z282,Z3765,(R Z7698 u104 104),Z282⟩,⟨Z1075,(R Z4937 u86 86),Z1075,Z1075⟩,⟨Z1922,Z5802,Z1922,Z1922⟩,⟨(R Z2880 u54 54),Z6959,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R Z481 u42 42),Z4062,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1315,Z5054,Z1315,Z1315⟩,⟨(R Z2107 u42 42),Z6124,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3085,Z7110,Z3085,Z3085⟩⟩,⟨⟨Z618,Z4374,Z618,Z618⟩,⟨Z1481,(R Z5331 u86 86),Z1481,Z1481⟩,⟨Z2326,Z6540,Z2326,Z2326⟩,⟨(R u127 Z3295 127),(R Z7357 u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3393,Z7428,(R (R u1 Z18 1) u17 17)⟩,⟨Z689,Z4506,Z689,Z689⟩,⟨Z1518,(R Z5382 u86 86),Z1518,Z1518⟩,⟨(R u48 Z2364 48),(R Z6632 u104 104),(R u48 Z2364 48),(R u48 Z2364 48)⟩⟩,⟨⟨Z180,Z3632,(R Z7631 u116 116),Z180⟩,⟨(R u20 (R u18 Z877 18) 20),Z4820,(R u20 (R u18 Z877 18) 20),(R u20 (R u18 Z877 18) 20)⟩,⟨Z1822,Z5608,Z1822,Z1822⟩,⟨(R u20 Z2662 20),Z6839,(R u20 Z2662 20),(R u20 Z2662 20)⟩⟩,⟨⟨(R u79 Z335 79),Z3849,Z7735,(R u79 Z335 79)⟩,⟨(R u96 (R u88 Z1217 88) 96),Z4967,(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨(R u118 Z1967 118),(R Z5868 u126 126),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u113 Z2953 113),Z6988,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u106 Z505 106),Z4136,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1366,Z5109,Z1366,Z1366⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z6276 u108 108),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u63 Z3127 63),Z7137,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨Z35,Z3439,(R Z7458 u116 116),Z35⟩,⟨Z712,Z4616,Z712,Z712⟩,⟨(R u96 (R Z1655 u95 95) 96),(R (R Z5417 u86 86) u126 126),(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6713,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩⟩,⟨⟨(R u65 Z221 65),Z3672,Z7659,(R u65 Z221 65)⟩,⟨Z969,Z4871,Z969,Z969⟩,⟨Z1844,Z5696,Z1844,Z1844⟩,⟨(R u113 Z2743 113),Z6889,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u88 Z385 88),Z3878,Z7786,(R u88 Z385 88)⟩,⟨Z1264,Z4993,Z1264,Z1264⟩,⟨Z2022,Z5988,Z2022,Z2022⟩,⟨(R u106 Z3001 106),(R (R Z7028 u108 108) u116 116),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z562,(R Z4276 u86 86),Z562,Z562⟩,⟨Z1397,(R Z5156 u126 126),Z1397,Z1397⟩,⟨Z2230,Z6416,Z2230,Z2230⟩,⟨(R Z3201 u54 54),Z7296,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3493,(R Z7571 u104 104),(R u65 Z70 65)⟩,⟨(R u15 Z735 15),Z4733,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u106 Z1749 106),Z5511,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2531 113),Z6744,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨Z259,Z3735,(R (R Z7679 u108 108) u116 116),Z259⟩,⟨Z1032,(R Z4905 u86 86),Z1032,Z1032⟩,⟨Z1896,(R Z5778 u126 126),Z1896,Z1896⟩,⟨(R u127 Z2834 127),(R Z6927 u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4012,(R (R Z7831 u104 104) u116 116),(R u65 Z440 65)⟩,⟨(R u18 Z1296 18),Z5027,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R u48 Z2045 48),Z6064,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u127 Z3057 127),Z7095,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z594,Z4330,Z594,Z594⟩,⟨(R u96 Z1433 96),(R Z5186 u126 126),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2262,(R Z6484 u116 116),Z2262,Z2262⟩,⟨(R u127 Z3255 127),(R Z7338 u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3557,(R Z7594 u116 116),(R u65 Z129 65)⟩,⟨(R u15 Z760 15),(R Z4767 u126 126),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1797,Z5554,Z1797,Z1797⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6786 u104 104),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩⟩,⟨⟨Z291,Z3774,Z7706,Z291⟩,⟨(R u18 Z1093 18),(R Z4942 u86 86),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨Z1926,Z5809,Z1926,Z1926⟩,⟨(R Z2884 u24 24),(R Z6968 u116 116),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R Z485 u42 42),Z4074,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1321,(R Z5074 u86 86),Z1321,Z1321⟩,⟨(R u106 Z2113 106),Z6140,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3091,Z7114,Z3091,Z3091⟩⟩,⟨⟨Z643,Z4392,Z643,Z643⟩,⟨Z1491,(R Z5337 u86 86),Z1491,Z1491⟩,⟨Z2338,(R Z6552 u108 108),Z2338,Z2338⟩,⟨Z3318,(R Z7379 u104 104),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3399,Z7433,(R u65 Z22 65)⟩,⟨Z695,Z4556,Z695,Z695⟩,⟨(R u96 Z1529 96),(R Z5388 u86 86),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨Z2383,(R Z6652 u104 104),Z2383,Z2383⟩⟩,⟨⟨Z189,Z3639,Z7642,Z189⟩,⟨Z917,(R Z4825 u126 126),Z917,Z917⟩,⟨Z1826,(R Z5616 u126 126),Z1826,Z1826⟩,⟨(R u20 Z2667 20),(R Z6849 u104 104),(R u20 Z2667 20),(R u20 Z2667 20)⟩⟩,⟨⟨(R u79 Z344 79),Z3860,Z7742,(R u79 Z344 79)⟩,⟨Z1235,Z4976,Z1235,Z1235⟩,⟨(R Z1972 u104 104),Z5902,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2961,Z6995,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z519 15),Z4152,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1375,Z5117,Z1375,Z1375⟩,⟨Z2189,Z6304,Z2189,Z2189⟩,⟨Z3149,Z7151,Z3149,Z3149⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3454,Z7464,(R u1 Z39 1)⟩,⟨Z717,Z4644,Z717,Z717⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5429,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2510 49),Z6720,(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3686,Z7663,(R u65 Z232 65)⟩,⟨(R u20 Z978 20),Z4877,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5755,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u118 Z2791 118),(R Z6894 u104 104),(R u118 Z2791 118),(R u118 Z2791 118)⟩⟩,⟨⟨(R u88 Z396 88),Z3885,(R Z7799 u104 104),(R u88 Z396 88)⟩,⟨Z1273,(R Z5001 u126 126),Z1273,Z1273⟩,⟨(R Z2028 u104 104),(R Z6004 u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z3013 u126 126),Z7055,(R Z3013 u126 126),(R Z3013 u126 126)⟩⟩,⟨⟨Z578,(R Z4292 u86 86),Z578,Z578⟩,⟨Z1404,Z5162,Z1404,Z1404⟩,⟨(R Z2238 u108 108),(R Z6432 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3237 63),Z7321,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3510,(R Z7575 u116 116),(R u1 Z92 1)⟩,⟨(R u79 Z742 79),Z4742,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u106 Z1753 106),Z5522,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2535 113),Z6766,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨Z263,Z3756,(R Z7686 u116 116),Z263⟩,⟨(R Z1048 u17 17),Z4909,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z1901,Z5786,Z1901,Z1901⟩,⟨(R u127 Z2846 127),Z6936,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4040,(R (R Z7847 u108 108) u116 116),(R u65 Z449 65)⟩,⟨(R u18 Z1302 18),Z5034,(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2049,Z6080,Z2049,Z2049⟩,⟨Z3068,(R Z7100 u104 104),Z3068,Z3068⟩⟩,⟨⟨Z605,Z4346,Z605,Z605⟩,⟨Z1447,(R Z5313 u86 86),Z1447,Z1447⟩,⟨Z2301,Z6500,Z2301,Z2301⟩,⟨(R u127 (R Z3263 u95 95) 127),Z7343,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩,⟨⟨⟨Z146,Z3572,(R Z7602 u116 116),Z146⟩,⟨(R u48 (R u15 Z767 15) 48),(R Z4789 u86 86),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1808,Z5563,Z1808,Z1808⟩,⟨Z2594,Z6817,Z2594,Z2594⟩⟩,⟨⟨(R Z297 u86 86),Z3823,(R Z7714 u104 104),(R Z297 u86 86)⟩,⟨(R Z1151 u24 24),(R Z4949 u86 86),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z1933,Z5823,Z1933,Z1933⟩,⟨Z2912,Z6974,Z2912,Z2912⟩⟩,⟨⟨Z491,Z4092,Z491,Z491⟩,⟨Z1330,(R Z5079 u86 86),Z1330,Z1330⟩,⟨(R u106 Z2167 106),Z6156,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3095,Z7119,Z3095,Z3095⟩⟩,⟨⟨(R u79 Z648 79),Z4416,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1495 u95 95),(R Z5344 u86 86),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2343,Z6572,Z2343,Z2343⟩,⟨Z3325,(R (R Z7389 u108 108) u116 116),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3417,(R Z7439 u108 108),(R u65 Z26 65)⟩,⟨Z703,Z4572,Z703,Z703⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5395 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6669,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨(R Z193 u84 84),Z3647,Z7646,(R Z193 u84 84)⟩,⟨(R u20 Z926 20),Z4860,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1831,Z5641,Z1831,Z1831⟩,⟨(R u49 Z2717 49),(R (R Z6864 u104 104) u108 108),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z366,Z3864,(R (R Z7751 u104 104) u116 116),Z366⟩,⟨Z1242,Z4981,Z1242,Z1242⟩,⟨Z1983,(R Z5934 u108 108),Z1983,Z1983⟩,⟨Z2976,Z7008,Z2976,Z2976⟩⟩,⟨⟨(R u79 Z543 79),Z4180,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1382,Z5129,Z1382,Z1382⟩,⟨Z2197,Z6320,Z2197,Z2197⟩,⟨(R u127 Z3165 127),(R Z7157 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3462,(R (R Z7471 u104 104) u116 116),(R u18 (R u1 Z43 1) 18)⟩,⟨Z721,Z4688,Z721,Z721⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5470,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2521 49),(R Z6726 u108 108),(R u49 Z2521 49),(R u49 Z2521 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3703,(R (R Z7668 u104 104) u108 108),(R u65 Z239 65)⟩,⟨(R u20 (R u18 Z985 18) 20),(R Z4882 u126 126),(R u20 (R u18 Z985 18) 20),(R u20 (R u18 Z985 18) 20)⟩,⟨Z1871,Z5762,Z1871,Z1871⟩,⟨(R (R u118 (R Z2804 u86 86) 118) u126 126),(R Z6898 u116 116),(R (R u118 (R Z2804 u86 86) 118) u126 126),(R (R u118 (R Z2804 u86 86) 118) u126 126)⟩⟩,⟨⟨(R u1 Z414 1),Z3976,(R (R Z7818 u104 104) u108 108),(R u1 Z414 1)⟩,⟨Z1286,Z5016,Z1286,Z1286⟩,⟨Z2036,(R Z6020 u116 116),Z2036,Z2036⟩,⟨(R u63 Z3025 63),(R Z7065 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z585,(R Z4303 u86 86),Z585,Z585⟩,⟨(R u20 Z1414 20),Z5167,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u48 Z2248 48),Z6452,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u63 Z3245 63),Z7326,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3524,(R Z7583 u108 108),(R u1 Z104 1)⟩,⟨(R u79 Z747 79),Z4749,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1765,Z5543,Z1765,Z1765⟩,⟨(R u113 Z2539 113),(R Z6772 u104 104),(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨Z270,Z3761,(R Z7692 u108 108),Z270⟩,⟨(R Z1070 u86 86),Z4916,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1917,Z5791,Z1917,Z1917⟩,⟨(R u127 Z2852 127),Z6940,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z459,Z4050,Z459,Z459⟩,⟨(R u18 Z1306 18),Z5045,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2095,Z6100,Z2095,Z2095⟩,⟨Z3079,Z7106,Z3079,Z3079⟩⟩,⟨⟨(R Z614 u108 108),Z4362,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1471,(R Z5325 u86 86),Z1471,Z1471⟩,⟨Z2313,Z6520,Z2313,Z2313⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7350 u116 116),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩⟩,⟨⟨⟨Z159,Z3579,(R Z7617 u104 104),Z159⟩,⟨(R u79 Z789 79),(R Z4794 u86 86),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1813,Z5574,Z1813,Z1813⟩,⟨(R u49 Z2610 49),Z6825,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3829,(R Z7723 u108 108),(R u15 Z308 15)⟩,⟨(R u88 Z1158 88),Z4953,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1942,Z5835,Z1942,Z1942⟩,⟨(R u49 Z2929 49),Z6978,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z497,Z4112,Z497,Z497⟩,⟨Z1337,(R Z5085 u86 86),Z1337,Z1337⟩,⟨(R u106 Z2171 106),Z6244,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3110,(R Z7123 u108 108),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z659 79),Z4432,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1500,(R Z5354 u86 86),Z1500,Z1500⟩,⟨Z2348,Z6588,Z2348,Z2348⟩,⟨Z3352,Z7412,Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3378,Z7425,(R u1 Z8 1)⟩,⟨Z679,(R Z4468 u126 126),Z679,Z679⟩,⟨Z1509,(R Z5379 u86 86),Z1509,Z1509⟩,⟨Z2358,Z6616,Z2358,Z2358⟩⟩,⟨⟨Z174,Z3596,(R Z7626 u108 108),Z174⟩,⟨(R u113 (R u65 Z857 65) 113),Z4816,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1819,Z5584,Z1819,Z1819⟩,⟨(R u113 Z2636 113),Z6835,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3843,(R Z7731 u116 116),(R u79 Z328 79)⟩,⟨Z1171,Z4964,Z1171,Z1171⟩,⟨Z1957,Z5860,Z1957,Z1957⟩,⟨(R u113 Z2946 113),(R Z6985 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z502,Z4130,Z502,Z502⟩,⟨Z1343,Z5103,Z1343,Z1343⟩,⟨(R u106 Z2182 106),Z6264,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R (R Z3122 u108 108) u116 116),Z7131,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3434,(R Z7446 u104 104),(R u65 Z31 65)⟩,⟨Z709,(R Z4588 u126 126),Z709,Z709⟩,⟨(R u96 (R u88 Z1647 88) 96),(R (R Z5411 u86 86) u126 126),(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u48 Z2471 48),(R Z6692 u116 116),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R u1 Z206 1),Z3666,(R Z7653 u104 104),(R u1 Z206 1)⟩,⟨(R Z965 u84 84),(R Z4867 u126 126),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1836,(R Z5671 u126 126),Z1836,Z1836⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z6878 u116 116),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R Z379 u24 24),Z3874,Z7775,(R Z379 u24 24)⟩,⟨(R Z1260 u17 17),Z4989,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R Z2002 u47 47),Z5968,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R Z2990 u42 42),(R Z7024 u116 116),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4258 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1393 u95 95),Z5152,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2212 u47 47),Z6404,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R Z3198 u54 54),Z7169,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3488,Z7568,(R u65 Z65 65)⟩,⟨(R u15 Z728 15),Z4724,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1735,Z5497,Z1735,Z1735⟩,⟨(R u113 Z2528 113),Z6736,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨Z251,Z3722,Z7674,Z251⟩,⟨Z1025,(R Z4897 u126 126),Z1025,Z1025⟩,⟨Z1886,Z5774,Z1886,Z1886⟩,⟨(R u63 Z2815 63),Z6921,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z429,Z3996,(R (R Z7826 u104 104) u108 108),Z429⟩,⟨Z1292,Z5023,Z1292,Z1292⟩,⟨(R u48 Z2041 48),Z6052,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u127 Z3050 127),Z7074,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z590,Z4316,Z590,Z590⟩,⟨(R u96 Z1427 96),(R Z5182 u126 126),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u48 Z2259 48),Z6472,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u127 Z3251 127),Z7335,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3540,(R Z7590 u104 104),(R u65 Z126 65)⟩,⟨(R u79 Z755 79),Z4762,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1788,(R Z5550 u126 126),Z1788,Z1788⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6782,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩⟩,⟨⟨Z284,Z3767,Z7699,Z284⟩,⟨(R u18 Z1081 18),(R Z4938 u86 86),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z1923,Z5804,Z1923,Z1923⟩,⟨(R (R Z2881 u24 24) u54 54),Z6960,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨(R Z482 u42 42),Z4064,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1317,(R Z5055 u126 126),Z1317,Z1317⟩,⟨(R Z2108 u42 42),Z6128,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3086,(R Z7111 u104 104),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z621 15),Z4383,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1482,(R Z5332 u86 86),Z1482,Z1482⟩,⟨Z2327,(R Z6544 u104 104),Z2327,Z2327⟩,⟨(R u127 (R u96 Z3297 96) 127),(R Z7359 u116 116),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3394,(R Z7429 u108 108),(R u65 Z19 65)⟩,⟨Z690,Z4508,Z690,Z690⟩,⟨Z1519,(R Z5384 u86 86),Z1519,Z1519⟩,⟨Z2368,(R (R Z6636 u104 104) u108 108),Z2368,Z2368⟩⟩,⟨⟨Z182,Z3633,(R Z7636 u104 104),Z182⟩,⟨(R u20 (R u18 Z878 18) 20),Z4821,(R u20 (R u18 Z878 18) 20),(R u20 (R u18 Z878 18) 20)⟩,⟨Z1823,Z5609,Z1823,Z1823⟩,⟨Z2664,(R Z6841 u104 104),Z2664,Z2664⟩⟩,⟨⟨(R u79 Z340 79),Z3854,(R Z7736 u108 108),(R u79 Z340 79)⟩,⟨(R u88 Z1218 88),Z4969,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z1968,(R Z5872 u126 126),Z1968,Z1968⟩,⟨(R u113 Z2955 113),(R Z6989 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z506,Z4138,Z506,Z506⟩,⟨Z1369,Z5110,Z1369,Z1369⟩,⟨(R (R u106 Z2186 106) u108 108),Z6280,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u63 Z3128 63),Z7144,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3449,Z7460,(R u1 Z36 1)⟩,⟨Z714,(R Z4620 u126 126),Z714,Z714⟩,⟨Z1659,Z5421,Z1659,Z1659⟩,⟨(R u48 (R Z2478 u47 47) 48),Z6715,(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩⟩,⟨⟨(R u65 Z225 65),Z3680,(R Z7660 u104 104),(R u65 Z225 65)⟩,⟨(R u20 (R u18 Z972 18) 20),Z4873,(R u20 (R u18 Z972 18) 20),(R u20 (R u18 Z972 18) 20)⟩,⟨Z1848,Z5705,Z1848,Z1848⟩,⟨(R u113 Z2744 113),Z6890,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z390,Z3879,(R (R Z7788 u108 108) u116 116),Z390⟩,⟨Z1265,Z4996,Z1265,Z1265⟩,⟨(R Z2024 u104 104),Z5992,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u106 Z3005 106),(R Z7030 u108 108),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z565,(R Z4278 u86 86),Z565,Z565⟩,⟨Z1398,Z5157,Z1398,Z1398⟩,⟨Z2235,Z6420,Z2235,Z2235⟩,⟨(R Z3203 u54 54),Z7299,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3495,Z7572,(R Z87 u82 82)⟩,⟨(R u15 Z736 15),(R Z4735 u86 86),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1750,Z5512,Z1750,Z1750⟩,⟨(R u113 Z2532 113),(R Z6745 u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨Z260,Z3737,(R Z7681 u108 108),Z260⟩,⟨Z1038,Z4906,Z1038,Z1038⟩,⟨Z1897,Z5780,Z1897,Z1897⟩,⟨(R u127 Z2837 127),(R Z6929 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4020,(R Z7841 u116 116),(R u65 Z441 65)⟩,⟨(R u18 Z1297 18),(R Z5028 u126 126),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2046,Z6068,Z2046,Z2046⟩,⟨(R u127 Z3061 127),Z7096,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z599,Z4332,Z599,Z599⟩,⟨Z1436,Z5190,Z1436,Z1436⟩,⟨(R Z2266 u42 42),Z6492,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u127 Z3257 127),Z7339,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3560,Z7596,(R u65 Z130 65)⟩,⟨(R u48 (R u15 Z762 15) 48),(R Z4785 u86 86),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1798,Z5557,Z1798,Z1798⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z6790 u116 116),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩⟩,⟨⟨(R Z294 u86 86),Z3793,Z7711,(R Z294 u86 86)⟩,⟨(R (R Z1100 u24 24) u54 54),(R Z4943 u86 86),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨Z1928,(R Z5810 u126 126),Z1928,Z1928⟩,⟨(R (R Z2885 u24 24) u54 54),Z6970,(R (R Z2885 u24 24) u54 54),(R (R Z2885 u24 24) u54 54)⟩⟩,⟨⟨Z486,Z4084,Z486,Z486⟩,⟨Z1324,(R Z5075 u86 86),Z1324,Z1324⟩,⟨(R u106 Z2115 106),(R Z6144 u104 104),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3092,(R Z7115 u116 116),Z3092,Z3092⟩⟩,⟨⟨(R u79 Z645 79),Z4400,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1492,(R Z5338 u86 86),Z1492,Z1492⟩,⟨Z2339,Z6556,Z2339,Z2339⟩,⟨Z3320,(R (R Z7380 u104 104) u116 116),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3403,Z7434,(R u65 Z23 65)⟩,⟨Z696,Z4560,Z696,Z696⟩,⟨Z1532,(R (R Z5389 u86 86) u126 126),Z1532,Z1532⟩,⟨(R u106 Z2392 106),(R Z6656 u108 108),(R u106 Z2392 106),(R u106 Z2392 106)⟩⟩,⟨⟨(R Z190 u84 84),Z3641,Z7643,(R Z190 u84 84)⟩,⟨(R u20 Z922 20),Z4828,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1828,Z5623,Z1828,Z1828⟩,⟨Z2668,(R Z6851 u108 108),Z2668,Z2668⟩⟩,⟨⟨(R u79 Z346 79),Z3861,(R Z7743 u108 108),(R u79 Z346 79)⟩,⟨Z1236,Z4977,Z1236,Z1236⟩,⟨Z1977,Z5910,Z1977,Z1977⟩,⟨Z2965,(R Z6998 u116 116),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z524 15),Z4154,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1376,Z5118,Z1376,Z1376⟩,⟨Z2191,Z6308,Z2191,Z2191⟩,⟨(R u127 Z3162 127),(R (R Z7153 u104 104) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3456,(R Z7465 u116 116),(R u1 Z40 1)⟩,⟨Z718,Z4676,Z718,Z718⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5441,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2514 49),Z6721,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3690,(R Z7664 u116 116),(R u65 Z233 65)⟩,⟨(R u20 Z979 20),Z4878,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5758,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R (R u118 (R Z2801 u86 86) 118) u126 126),Z6895,(R (R u118 (R Z2801 u86 86) 118) u126 126),(R (R u118 (R Z2801 u86 86) 118) u126 126)⟩⟩,⟨⟨(R Z401 u104 104),Z3886,(R (R Z7800 u104 104) u116 116),(R Z401 u104 104)⟩,⟨Z1282,Z5012,Z1282,Z1282⟩,⟨Z2029,Z6008,Z2029,Z2029⟩,⟨Z3018,Z7056,Z3018,Z3018⟩⟩,⟨⟨Z579,(R Z4294 u86 86),Z579,Z579⟩,⟨(R u20 Z1408 20),Z5163,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R Z2240 u108 108),Z6436,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3238 63),Z7322,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3515,Z7577,(R u1 Z100 1)⟩,⟨(R u79 Z743 79),Z4743,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u106 Z1755 106),Z5523,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2536 113),Z6767,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z267,Z3758,Z7688,Z267⟩,⟨Z1063,Z4911,Z1063,Z1063⟩,⟨Z1905,(R Z5787 u126 126),Z1905,Z1905⟩,⟨(R u127 Z2847 127),Z6937,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4044,(R Z7850 u116 116),(R u65 Z450 65)⟩,⟨(R u18 Z1303 18),(R Z5035 u126 126),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R u48 Z2050 48),(R Z6084 u108 108),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3071,Z7101,Z3071,Z3071⟩⟩,⟨⟨Z608,Z4348,Z608,Z608⟩,⟨Z1452,(R Z5317 u86 86),Z1452,Z1452⟩,⟨Z2302,Z6504,Z2302,Z2302⟩,⟨Z3264,(R Z7346 u104 104),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3575,Z7604,(R u20 Z147 20)⟩,⟨(R u79 Z785 79),(R Z4790 u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1809,Z5564,Z1809,Z1809⟩,⟨(R u49 Z2597 49),Z6818,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R Z298 u86 86),Z3826,(R (R Z7715 u104 104) u116 116),(R Z298 u86 86)⟩,⟨(R Z1153 u24 24),(R Z4950 u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1935,Z5825,Z1935,Z1935⟩,⟨(R u49 Z2920 49),(R Z6975 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u106 Z492 106),Z4098,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1333,(R Z5080 u86 86),Z1333,Z1333⟩,⟨(R u106 Z2168 106),(R Z6160 u116 116),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3096,Z7120,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z656 79),(R Z4418 u126 126),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1496 u95 95),(R Z5349 u86 86),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2344,(R Z6576 u104 104),Z2344,Z2344⟩,⟨Z3326,(R Z7392 u116 116),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3418,Z7440,(R u65 Z27 65)⟩,⟨Z704,Z4579,Z704,Z704⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5396 u86 86) u126 126),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6672,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨Z194,Z3649,(R Z7647 u108 108),Z194⟩,⟨Z937,Z4862,Z937,Z937⟩,⟨Z1832,Z5650,Z1832,Z1832⟩,⟨(R u49 Z2719 49),(R Z6865 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z374 u24 24),Z3866,(R Z7754 u108 108),(R Z374 u24 24)⟩,⟨Z1247,Z4982,Z1247,Z1247⟩,⟨Z1989,(R Z5942 u116 116),Z1989,Z1989⟩,⟨Z2978,(R Z7013 u116 116),Z2978,Z2978⟩⟩,⟨⟨(R u79 Z544 79),Z4184,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1388 u95 95),Z5136,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2198,Z6328,Z2198,Z2198⟩,⟨(R u127 Z3166 127),(R Z7163 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3463,Z7478,(R u1 Z44 1)⟩,⟨Z722,(R Z4692 u126 126),Z722,Z722⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5472 u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6727,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩⟩,⟨⟨Z244,Z3704,(R Z7669 u104 104),Z244⟩,⟨(R u20 (R u18 Z986 18) 20),Z4889,(R u20 (R u18 Z986 18) 20),(R u20 (R u18 Z986 18) 20)⟩,⟨Z1873,Z5763,Z1873,Z1873⟩,⟨(R (R u118 (R Z2805 u86 86) 118) u126 126),Z6900,(R (R u118 (R Z2805 u86 86) 118) u126 126),(R (R u118 (R Z2805 u86 86) 118) u126 126)⟩⟩,⟨⟨(R u1 Z415 1),Z3978,(R Z7819 u104 104),(R u1 Z415 1)⟩,⟨Z1287,Z5018,Z1287,Z1287⟩,⟨Z2037,Z6028,Z2037,Z2037⟩,⟨(R u63 Z3037 63),Z7067,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z586,(R Z4306 u86 86),Z586,Z586⟩,⟨(R u96 Z1421 96),Z5169,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u48 Z2249 48),Z6456,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u63 (R Z3247 u47 47) 63),Z7331,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3525,Z7584,(R u65 Z115 65)⟩,⟨(R u79 Z748 79),(R Z4752 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1770,Z5545,Z1770,Z1770⟩,⟨(R u113 Z2540 113),(R Z6774 u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z272,Z3762,(R Z7694 u116 116),Z272⟩,⟨(R Z1071 u86 86),Z4918,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1918,Z5793,Z1918,Z1918⟩,⟨Z2855,(R Z6941 u108 108),Z2855,Z2855⟩⟩,⟨⟨Z460,Z4052,Z460,Z460⟩,⟨Z1307,(R Z5046 u126 126),Z1307,Z1307⟩,⟨Z2096,Z6108,Z2096,Z2096⟩,⟨Z3080,Z7107,Z3080,Z3080⟩⟩,⟨⟨(R Z615 u108 108),Z4364,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1478,(R Z5327 u86 86),Z1478,Z1478⟩,⟨(R Z2317 u47 47),(R Z6524 u116 116),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u63 Z3269 63),Z7352,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3589,(R Z7620 u116 116),(R u20 Z160 20)⟩,⟨(R u96 (R u79 Z790 79) 96),(R Z4796 u86 86),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1814,Z5575,Z1814,Z1814⟩,⟨(R u113 Z2632 113),(R Z6826 u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3830,(R (R Z7724 u108 108) u116 116),(R u15 Z309 15)⟩,⟨(R u88 Z1159 88),Z4954,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1946,(R Z5836 u126 126),Z1946,Z1946⟩,⟨(R u49 Z2930 49),(R Z6979 u116 116),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u106 Z498 106),Z4116,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R Z1338 u82 82),(R Z5086 u86 86),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u106 Z2172 106),Z6248,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R (R Z3118 u108 108) u116 116),Z7124,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z660 79),Z4448,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1505,(R Z5360 u86 86),Z1505,Z1505⟩,⟨(R u48 Z2350 48),(R Z6592 u116 116),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3355,Z7417,Z3355,Z3355⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40282 ok40282)
