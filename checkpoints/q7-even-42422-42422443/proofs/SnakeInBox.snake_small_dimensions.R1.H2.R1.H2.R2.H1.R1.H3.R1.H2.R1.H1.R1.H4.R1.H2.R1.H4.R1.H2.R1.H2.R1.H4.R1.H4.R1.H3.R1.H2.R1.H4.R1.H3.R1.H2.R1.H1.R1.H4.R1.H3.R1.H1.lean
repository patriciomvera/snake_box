import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s36826 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408241) (lf 1044956066809085964) (lf 57349)) (node (lf 10994736874783047434250) (lf 7379535378184181071888) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 120960373522580) (lf 1117005965339246656) (lf 120960373522580) (lf 120960373522580)) (node (lf 8121147479) (lf 122607895412792) (lf 8121147479) (lf 8121147479))) (node (node (lf 1946263563) (lf 819744752848519196) (lf 91265370996772) (lf 1946263563)) (node (lf 135802102669491) (lf 1134992876326354972) (lf 135802102669491) (lf 135802102669491)) (node (lf 16980353243) (lf 9298276029010826690656) (lf 16980353243) (lf 16980353243)) (node (lf 16980599005) (lf 122610311331932) (lf 16980599005) (lf 16980599005))) (node (node (lf 14429642899) (lf 900818892459933748) (lf 1098969576329019430) (lf 14429642899)) (node (lf 516143) (lf 963880277192015912) (lf 516143) (lf 516143)) (node (lf 7047274535) (lf 122607894986764) (lf 7047274535) (lf 7047274535)) (node (lf 3293453) (lf 9127526442) (lf 3293453) (lf 3293453))) (node (node (lf 1237135) (lf 1080977171206242382) (lf 8560280143281303289912) (lf 1237135)) (node (lf 129207314800843) (lf 963869282075672628) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943791) (lf 12818513956) (lf 16040943791) (lf 16040943791)) (node (lf 3375425) (lf 1044916484389896204) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1335431) (lf 3449251) (lf 6567788569145960087572) (lf 1335431)) (node (lf 1466419) (lf 7896134284241535614992) (lf 1466419) (lf 1466419)) (node (lf 1108007568553951382) (lf 1135043453861691456) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2039929) (lf 1044957722250641476) (lf 2039929) (lf 2039929))) (node (node (lf 11745222795) (lf 1080971123422527516) (lf 1098976173398310948) (lf 11745222795)) (node (lf 35737953558569) (lf 9298122869240100470812) (lf 35737953558569) (lf 35737953558569)) (node (lf 1843297) (lf 105014501638182) (lf 1843297) (lf 1843297)) (node (lf 115457138689183988937637950) (lf 115457848393740) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1269787) (lf 900827140072210486) (lf 882803389405626418) (lf 1269787)) (node (lf 1728707) (lf 1008926169741606952) (lf 1728707) (lf 1728707)) (node (lf 62129454243913) (lf 127556167467020) (lf 62129454243913) (lf 62129454243913)) (node (lf 3490073) (lf 891813890416492600) (lf 3490073) (lf 3490073))) (node (node (lf 6510092321) (lf 1008926176385433690) (lf 107759388000324) (lf 6510092321)) (node (lf 7315431437) (lf 9150512901047276126260) (lf 7315431437) (lf 7315431437)) (node (lf 1974511) (lf 882810541465698342) (lf 1974511) (lf 1974511)) (node (lf 3342663) (lf 909818389160312844) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221666949) (lf 3473791) (lf 7305739396888977145876) (lf 13221666949)) (node (lf 1482805) (lf 783712100156768284) (lf 1482805) (lf 1482805)) (node (lf 104576584825608357357961290) (lf 9150593976835685220424) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 141303956185273) (lf 108858899685446) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3422724115) (lf 119857706909736) (lf 1098987168514752548) (lf 3422724115)) (node (lf 136901614297269) (lf 819754091852234792) (lf 136901614297269) (lf 136901614297269)) (node (lf 106994141370981130044981282) (lf 122609103601738) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105473) (lf 1044916486538067988) (lf 2105473) (lf 2105473))) (node (node (lf 51129237020685) (lf 1080966176089964602) (lf 8117513246216660074546) (lf 51129237020685)) (node (lf 118211393167559) (lf 900815587818078254) (lf 118211393167559) (lf 118211393167559)) (node (lf 136905372803273) (lf 1004403881905946644) (lf 136905372803273) (lf 136905372803273)) (node (lf 3227941) (lf 108860778676294) (lf 3227941) (lf 3227941))) (node (node (lf 10773348927598900822020) (lf 1135043456478969976) (lf 111057922883658) (lf 10773348927598900822020)) (node (lf 15101190289) (lf 9298276004821570879540) (lf 15101190289) (lf 15101190289)) (node (lf 16443662515) (lf 1099000915765919782) (lf 16443662515) (lf 16443662515)) (node (lf 3473751) (lf 891813885987192844) (lf 3473751) (lf 3473751)))) (node (node (node (lf 13356032135) (lf 900809545336029200) (lf 8560199058696801173524) (lf 13356032135)) (node (lf 134702591025331) (lf 7600869292068403839004) (lf 134702591025331) (lf 134702591025331)) (node (lf 9224371956933029609626) (lf 8265123247394833252438) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846315739) (lf 990907373118521426) (lf 16846315739) (lf 16846315739))) (node (node (lf 1946329107) (lf 927848737299611694) (lf 7231925408891845099558) (lf 1946329107)) (node (lf 1126004372998078618) (lf 1135007169977434152) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7315726437) (lf 134149546344511) (lf 7315726437) (lf 7315726437)) (node (lf 17248952545) (lf 828753600028540966) (lf 17248952545) (lf 17248952545))) (node (node (lf 778273) (lf 136350381572160) (lf 8117450199120411656248) (lf 778273)) (node (lf 13490512069) (lf 8265105211006091182126) (lf 13490512069) (lf 13490512069)) (node (lf 68727060930661) (lf 1099000914557960212) (lf 68727060930661) (lf 68727060930661)) (node (lf 3162419) (lf 120955406614616) (lf 3162419) (lf 3162419))) (node (node (lf 127005875364007) (lf 1080943082922639376) (lf 127005875364007) (lf 127005875364007)) (node (lf 14698602707) (lf 8265123232001670463546) (lf 14698602707) (lf 14698602707)) (node (lf 13724936103172250566708) (lf 1004418177570586674) (lf 13724936103172250566708) (lf 13724936103172250566708)) (node (lf 3514795) (lf 108857557303308) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 155655) (lf 3506545) (lf 134148204101644) (lf 155655)) (node (lf 25841409253391) (lf 981863889644290064) (lf 25841409253391) (lf 25841409253391)) (node (lf 1761367) (lf 1080981565829988416) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 909834883244310596) (lf 7986667575) (lf 7986667575))) (node (node (lf 1171471) (lf 107212853215260) (lf 97859890659364) (lf 1171471)) (node (lf 100617327796375) (lf 8265042150715703230492) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103322218653) (lf 12818571352) (lf 139103322218653) (lf 139103322218653)) (node (lf 1153060609606975708) (lf 127558314983528) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 963870385950048390) (lf 981891933230809140) (lf 101162317971498) (lf 963870385950048390)) (node (lf 1441187619047669792) (lf 1117002666804314152) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 6912794663) (lf 108858027065356) (lf 6912794663) (lf 6912794663)) (node (lf 3440913) (lf 134149546344490) (lf 3440913) (lf 3440913))) (node (node (lf 1826959) (lf 1135020368882270286) (lf 1098979471933669432) (lf 1826959)) (node (lf 981897982089117834) (lf 1116991671687970868) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8855513644349823500462) (lf 122610311200804) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3506497) (lf 97859890610188) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1335443) (lf 3187075) (lf 9002758786880050085908) (lf 1335443)) (node (lf 63225878470707) (lf 8043744265628499492880) (lf 63225878470707) (lf 63225878470707)) (node (lf 66526963769431) (lf 8855365006862502707272) (lf 66526963769431) (lf 66526963769431)) (node (lf 66527500640313) (lf 1098986074036666436) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 7600842263877932630150) (lf 1134992876326379548) (lf 101160975794212) (lf 7600842263877932630150)) (node (lf 66524279136297) (lf 8855446047466539712540) (lf 66524279136297) (lf 66524279136297)) (node (lf 12987084341976450695200) (lf 122607492988978) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105567) (lf 9127690252) (lf 2105567) (lf 2105567))) (node (node (lf 10537361555) (lf 1080971125167358006) (lf 7453376416366379712562) (lf 10537361555)) (node (lf 13490495621) (lf 1080987063388209192) (lf 13490495621) (lf 13490495621)) (node (lf 66528037642281) (lf 14966161420) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440925) (lf 990893082218823736) (lf 3440925) (lf 3440925))) (node (node (lf 123156108116112) (lf 1135026965952036954) (lf 1044942872938086468) (lf 123156108116112)) (node (lf 1695823) (lf 8855401024664405458996) (lf 1695823) (lf 1695823)) (node (lf 2105585) (lf 945860936248999974) (lf 2105585) (lf 2105585)) (node (lf 3359055) (lf 1098969576328445964) (lf 3359055) (lf 3359055)))) (node (node (node (lf 2617434119) (lf 131952334995523) (lf 8117396136133673811988) (lf 2617434119)) (node (lf 29140480991253) (lf 900805692213231644) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510733439179) (lf 9298276015816687157320) (lf 121510733439179) (lf 121510733439179)) (node (lf 1121531563521933496) (lf 945866978798223434) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 5570453523) (lf 131952334995496) (lf 111057922768932) (lf 5570453523)) (node (lf 136351858475188) (lf 963869282075574312) (lf 136351858475188) (lf 136351858475188)) (node (lf 1876163) (lf 9127526463) (lf 1876163) (lf 1876163)) (node (lf 8658067521) (lf 9127149604) (lf 8658067521) (lf 8658067521))) (node (node (lf 10478164982626875817996) (lf 109962102112320) (lf 1044932977064869938) (lf 10478164982626875817996)) (node (lf 118211393151111) (lf 1008901980485582894) (lf 118211393151111) (lf 118211393151111)) (node (lf 1117024664621465800) (lf 891794096455729172) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3162407) (lf 1098987169857306694) (lf 3162407) (lf 3162407))) (node (node (lf 56628003282983) (lf 702640711002193936) (lf 9003002010946742485066) (lf 56628003282983)) (node (lf 16174882961) (lf 1080963973643763766) (lf 16174882961) (lf 16174882961)) (node (lf 16846315699) (lf 122608700391466) (lf 16846315699) (lf 16846315699)) (node (lf 3293529) (lf 1044936275599491084) (lf 3293529) (lf 3293529)))) (node (node (node (lf 109960357789828) (lf 963877532305375248) (lf 990873288056700948) (lf 109960357789828)) (node (lf 12416622741) (lf 9150395794262824747036) (lf 12416622741) (lf 12416622741)) (node (lf 68725987057755) (lf 8855446079352376918102) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846119099) (lf 1099000918718709842) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537312403) (lf 981891932828155950) (lf 7453313359374526644262) (lf 10537312403)) (node (lf 1532061) (lf 1008908577555300392) (lf 1532061) (lf 1532061)) (node (lf 7852630117) (lf 105013292728332) (lf 7852630117) (lf 7852630117)) (node (lf 3195139) (lf 945847190340386854) (lf 3195139) (lf 3195139))) (node (node (lf 778263) (lf 927851487487967304) (lf 891813887195267128) (lf 778263)) (node (lf 13490512009) (lf 8855446057362144362542) (lf 13490512009) (lf 13490512009)) (node (lf 1957999) (lf 122607492284452) (lf 1957999) (lf 1957999)) (node (lf 3326259) (lf 1044956068956667996) (lf 3326259) (lf 3326259))) (node (node (lf 1035927981061849222) (lf 6862999522521609830416) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8929206034056095482002) (lf 9150666026733141884986) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16443662517) (lf 122607492759602) (lf 16443662517) (lf 16443662517)) (node (lf 3228003) (lf 111056580591628) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277173) (lf 828743699055018004) (lf 77978150488493595035746308)) (node (lf 11745419407) (lf 1134986279256588304) (lf 11745419407) (lf 11745419407)) (node (lf 103367511432038939215151126) (lf 1080983764853276736) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130775) (lf 1004418178778546244) (lf 16712130775) (lf 16712130775))) (node (node (lf 5301739535) (lf 927848736091652124) (lf 882803388063301668) (lf 5301739535)) (node (lf 9076653869361651925158) (lf 8043708243428550230044) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 794719) (lf 14966390796) (lf 794719) (lf 794719)) (node (lf 1056863) (lf 81372987424780) (lf 1056863) (lf 1056863))) (node (node (lf 5972959253) (lf 1008913530995081268) (lf 7305739413381651562546) (lf 5972959253)) (node (lf 1597507) (lf 1080977167783411752) (lf 1597507) (lf 1597507)) (node (lf 15638257831) (lf 115461539381260) (lf 15638257831) (lf 15638257831)) (node (lf 3178773) (lf 909824990391124018) (lf 3178773) (lf 3178773))) (node (node (lf 2214830097) (lf 1008923977362178134) (lf 909834882774548548) (lf 2214830097)) (node (lf 6241738821) (lf 8043681235024925491252) (lf 6241738821) (lf 6241738821)) (node (lf 13577380161132323242088) (lf 14966161444) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3195205) (lf 5905874956) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1409392645) (lf 3416479) (lf 7453286327881157722132) (lf 1409392645)) (node (lf 102816619602099) (lf 9298122862643030704144) (lf 102816619602099) (lf 102816619602099)) (node (lf 8120901719) (lf 8265105225299742343240) (lf 8120901719) (lf 8120901719)) (node (lf 113643749955258445145505848) (lf 945864779774967878) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1224996691971784716) (lf 100066497314856) (lf 1098979471933243428) (lf 1224996691971784716)) (node (lf 66524816023605) (lf 9298275991627431346204) (lf 66524816023605) (lf 66524816023605)) (node (lf 17248821409) (lf 107764958429252) (lf 17248821409) (lf 17248821409)) (node (lf 2056415) (lf 81372987605012) (lf 2056415) (lf 2056415))) (node (node (lf 12550627475) (lf 1135014320695902262) (lf 8560181060790966075442) (lf 12550627475)) (node (lf 47834058006599) (lf 1135039055815114792) (lf 47834058006599) (lf 47834058006599)) (node (lf 108807751488355205487820840) (lf 81370236092436) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3359007) (lf 891820487486259268) (lf 3359007) (lf 3359007))) (node (node (lf 352291) (lf 1117015860944044067) (lf 909835983628353606) (lf 352291)) (node (lf 16040714443) (lf 8855419039062914973748) (lf 16040714443) (lf 16040714443)) (node (lf 7852679219) (lf 122606687289382) (lf 7852679219) (lf 7852679219)) (node (lf 3539279) (lf 891810587452260364) (lf 3539279) (lf 3539279)))) (node (node (node (lf 9597689991) (lf 89619861667856) (lf 7305793440084505690132) (lf 9597689991)) (node (lf 64325255864357) (lf 1008892084880736284) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510733373595) (lf 9150548944137946316878) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389615731) (lf 1004423676739420234) (lf 8389615731) (lf 8389615731))) (node (node (lf 14161191059) (lf 138551552344104) (lf 134148203937828) (lf 14161191059)) (node (lf 32439015923739) (lf 1116991671687872552) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892547) (lf 120959097962588) (lf 1892547) (lf 1892547)) (node (lf 8657969249) (lf 108860778528804) (lf 8657969249) (lf 8657969249))) (node (node (lf 14832345243) (lf 117653516058659) (lf 990889781804892210) (lf 14832345243)) (node (lf 8486466154191170060422) (lf 7600959373956556062766) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315742763) (lf 945837291984273428) (lf 7315742763) (lf 7315742763)) (node (lf 3506473) (lf 1044946173352017994) (lf 3506473) (lf 3506473))) (node (node (lf 56628540203047) (lf 783705503087001616) (lf 1044956066809086040) (lf 56628540203047)) (node (lf 131955221397648) (lf 8265123229802647207990) (lf 131955221397648) (lf 131955221397648)) (node (lf 68727597867123) (lf 14966161450) (lf 68727597867123) (lf 68727597867123)) (node (lf 3490139) (lf 909834881834975244) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1812045835) (lf 1008913528579162128) (lf 990873289130475540) (lf 1812045835)) (node (lf 1098979476296319124) (lf 837755296893321244) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 68725718605853) (lf 9298239994716249522262) (lf 68725718605853) (lf 68725718605853)) (node (lf 70926889558125) (lf 127556167467096) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12147925125) (lf 1116988376039227438) (lf 8117450189224807006246) (lf 12147925125)) (node (lf 2072757) (lf 113254932676648) (lf 2072757) (lf 2072757)) (node (lf 7852564517) (lf 6375637004) (lf 7852564517) (lf 7852564517)) (node (lf 3318163) (lf 91268592795686) (lf 3318163) (lf 3318163))) (node (node (lf 1319063) (lf 1080973872671359048) (lf 8117477220718175928376) (lf 1319063)) (node (lf 128106595131529) (lf 8855256909476329340980) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584210991) (lf 107758515421220) (lf 7584210991) (lf 7584210991)) (node (lf 3424567) (lf 1099005861554978920) (lf 3424567) (lf 3424567))) (node (node (lf 57728185999399) (lf 7896017190651223769104) (lf 57728185999399) (lf 57728185999399)) (node (lf 16443400389) (lf 1008916274136809536) (lf 16443400389) (lf 16443400389)) (node (lf 16712114357) (lf 1004410481391730744) (lf 16712114357) (lf 16712114357)) (node (lf 3178857) (lf 1098989367538040844) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1335429) (lf 3277175) (lf 81369766330388) (lf 1335429)) (node (lf 1974447) (lf 8265042144118633463824) (lf 1974447) (lf 1974447)) (node (lf 135804116164759) (lf 1117015860944044096) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577781975) (lf 990899676537126980) (lf 16577781975) (lf 16577781975))) (node (node (lf 5301985295) (lf 981891931620196380) (lf 97862440861732) (lf 5301985295)) (node (lf 1515577) (lf 8043744272225569259548) (lf 1515577) (lf 1515577)) (node (lf 1843423) (lf 122605479723028) (lf 1843423) (lf 1843423)) (node (lf 974959) (lf 101164197019660) (lf 974959) (lf 974959))) (node (node (lf 10330573028833030750228) (lf 837769597188259894) (lf 828760195219259442) (lf 10330573028833030750228)) (node (lf 680003) (lf 1008923970718318632) (lf 680003) (lf 680003)) (node (lf 16577781927) (lf 6376062988) (lf 16577781927) (lf 16577781927)) (node (lf 3375385) (lf 1044932979212484658) (lf 3375385) (lf 3375385))) (node (node (lf 532513) (lf 1117010368419266646) (lf 9002920942854914785348) (lf 532513)) (node (lf 6241738765) (lf 9298059832039456702516) (lf 6241738765) (lf 6241738765)) (node (lf 1657395039200723048) (lf 860285396503117862) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3162439) (lf 134148203511820) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630683653) (lf 3539325) (lf 8560090972305744085012) (lf 4630683653)) (node (lf 8929061901273753084066) (lf 9150593946049359642640) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8120901705) (lf 8265123239698251857992) (lf 8120901705) (lf 8120901705)) (node (lf 136905775456441) (lf 122608834773062) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10805715081) (lf 13086752808) (lf 1044942872669356068) (lf 10805715081)) (node (lf 66524816023593) (lf 927837185984806952) (lf 66524816023593) (lf 66524816023593)) (node (lf 942183) (lf 108860778733638) (lf 942183) (lf 942183)) (node (lf 2023615) (lf 891794099207192596) (lf 2023615) (lf 2023615))) (node (node (lf 8043618171440365453450) (lf 963872585778118714) (lf 8117477217419641045042) (lf 8043618171440365453450)) (node (lf 98530627489893313900199942) (lf 8264952088618760306734) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835915977) (lf 1004393986301149204) (lf 136904835915977) (lf 136904835915977)) (node (lf 3490079) (lf 1044942874817134660) (lf 3490079) (lf 3490079))) (node (node (lf 10773132748219717271556) (lf 1135030264486920288) (lf 945866978328461386) (lf 10773132748219717271556)) (node (lf 15101190345) (lf 9150593965840568942644) (lf 15101190345) (lf 15101190345)) (node (lf 7718199347) (lf 105014501408806) (lf 7718199347) (lf 7718199347)) (node (lf 3293523) (lf 990889780730806284) (lf 3293523) (lf 3293523)))) (node (node (node (lf 11208351879) (lf 878301992559493136) (lf 882786898073387028) (lf 11208351879)) (node (lf 11363716797751741530132) (lf 783712101364776988) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 138003407790235) (lf 9298140911126400680014) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980599027) (lf 1098989367538212938) (lf 16980599027) (lf 16980599027))) (node (node (lf 14161240211) (lf 837765199141748782) (lf 1099005860212703268) (lf 14161240211)) (node (lf 12550824091) (lf 981884780365135912) (lf 12550824091) (lf 12550824091)) (node (lf 1990851) (lf 127558315212904) (lf 1990851) (lf 1990851)) (node (lf 17249050865) (lf 127552476479524) (lf 17249050865) (lf 17249050865))) (node (node (lf 14832345237) (lf 123156241842240) (lf 7305793459875714990136) (lf 14832345237)) (node (lf 57729259987013) (lf 9298059828740921819182) (lf 57729259987013) (lf 57729259987013)) (node (lf 137454927306954) (lf 122605479329812) (lf 137454927306954) (lf 137454927306954)) (node (lf 3309867) (lf 990907375869984850) (lf 3309867) (lf 3309867))) (node (node (lf 88859811084653856798556166) (lf 927820693310341136) (lf 134148204101720) (lf 88859811084653856798556166)) (node (lf 12470512453668972421186) (lf 1008908577555349562) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 13724936103172250681444) (lf 882803389875388466) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3408225) (lf 1044942872669356044) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13624270987) (lf 1134996725959720976) (lf 91262283989028) (lf 13624270987)) (node (lf 93696104730989123407855638) (lf 981870486714056732) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389369885) (lf 9298167939321234718810) (lf 8389369885) (lf 8389369885)) (node (lf 14020102025499227619420) (lf 134153237332056) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 712727) (lf 98960341893155) (lf 9002956955159259398182) (lf 712727)) (node (lf 1564735) (lf 131948912050216) (lf 1564735) (lf 1564735)) (node (lf 16443547845) (lf 122606686879756) (lf 16443547845) (lf 16443547845)) (node (lf 3457287) (lf 107761266884650) (lf 3457287) (lf 3457287))) (node (node (lf 1269911) (lf 963883583041880142) (lf 990893079266000952) (lf 1269911)) (node (lf 6107553867) (lf 8855274923874838855732) (lf 6107553867) (lf 6107553867)) (node (lf 16175194343) (lf 111057050353700) (lf 16175194343) (lf 16175194343)) (node (lf 3359035) (lf 801722100888010764) (lf 3359035) (lf 3359035))) (node (node (lf 1333122668064743462) (lf 9150395787665754980368) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 14832672917) (lf 963883575726948416) (lf 14832672917) (lf 14832672917)) (node (lf 9298276040563618513076) (lf 105015709204536) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 3178861) (lf 120952453791756) (lf 3178861) (lf 3178861)))))) (node (node (node (node (node (lf 155653) (lf 3441009) (lf 120953527566348) (lf 155653)) (node (lf 10994736881380117200906) (lf 900799095143661584) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 134155184259220) (lf 1135020364117164096) (lf 134155184259220) (lf 134155184259220)) (node (lf 8121147447) (lf 1099000916973879352) (lf 8121147447) (lf 8121147447))) (node (node (lf 1140957189) (lf 878301993364799516) (lf 990883183660941348) (lf 1140957189)) (node (lf 101717107859607) (lf 7600959364060951412764) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832853149) (lf 9298276037806919712880) (lf 14832853149) (lf 14832853149)) (node (lf 17249050869) (lf 1099000919389798492) (lf 17249050869) (lf 17249050869))) (node (node (lf 12282159239) (lf 927840490224205876) (lf 882803388063301674) (lf 12282159239)) (node (lf 1564859) (lf 981894675969933352) (lf 1564859) (lf 1564859)) (node (lf 7449927719) (lf 107764957872140) (lf 7449927719) (lf 7449927719)) (node (lf 3326221) (lf 120955406614570) (lf 3326221) (lf 3326221))) (node (node (lf 1564823) (lf 1080977173353726030) (lf 990893080339775544) (lf 1564823)) (node (lf 120410416439435) (lf 981883680853590068) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040911055) (lf 6376063012) (lf 16040911055) (lf 16040911055)) (node (lf 3408193) (lf 81371108376588) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597575) (lf 3473785) (lf 7231871355800711905300) (lf 1597575)) (node (lf 32439284441139) (lf 8265069165716397735952) (lf 32439284441139) (lf 32439284441139)) (node (lf 1108007568553853078) (lf 7896134315027861192776) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 66528306077785) (lf 107764958199876) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 13892706443) (lf 1116982328255512604) (lf 882806686598234148) (lf 13892706443)) (node (lf 4362543159) (lf 8265123215508996046876) (lf 4362543159) (lf 4362543159)) (node (lf 12987084341976450695256) (lf 122606687682598) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 2105595) (lf 9127526412) (lf 2105595) (lf 2105595))) (node (node (lf 3959660571) (lf 1008906383028650038) (lf 8117450195821876772914) (lf 3959660571)) (node (lf 1613893) (lf 1080983764853276712) (lf 1613893) (lf 1613893)) (node (lf 62129454243881) (lf 127550328922124) (lf 62129454243881) (lf 62129454243881)) (node (lf 3522841) (lf 909828288926007352) (lf 3522841) (lf 3522841))) (node (node (lf 10805813393) (lf 1080983768276009050) (lf 1098986069003272260) (lf 10805813393)) (node (lf 7315628045) (lf 9298086853637220974644) (lf 7315628045) (lf 7315628045)) (node (lf 17248952553) (lf 1004410480183771174) (lf 17248952553) (lf 17248952553)) (node (lf 3424585) (lf 990883183660941324) (lf 3424585) (lf 3424585)))) (node (node (node (lf 107762072748165) (lf 3506559) (lf 7453313349478921994260) (lf 107762072748165)) (node (lf 31339638579237) (lf 810733698323644444) (lf 31339638579237) (lf 31339638579237)) (node (lf 104575551798932480008470554) (lf 9298167929425630068808) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1153058410315284712) (lf 122608834936902) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 5570207763) (lf 123151745089571) (lf 111056580591652) (lf 5570207763)) (node (lf 12416630964) (lf 98960341893160) (lf 12416630964) (lf 12416630964)) (node (lf 1892581) (lf 115461539823698) (lf 1892581) (lf 1892581)) (node (lf 8658067577) (lf 81372988145684) (lf 8658067577) (lf 8658067577))) (node (node (lf 10477894764999764770828) (lf 1116994973108994106) (lf 8560235103986494619698) (lf 10477894764999764770828)) (node (lf 127008023060679) (lf 927837185984954414) (lf 127008023060679) (lf 127008023060679)) (node (lf 1117024664621465828) (lf 882810540257738772) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3260709) (lf 990900778800218182) (lf 3260709) (lf 3260709))) (node (node (lf 1368103) (lf 1135043458626453624) (lf 1098989367538155594) (lf 1368103)) (node (lf 16174932113) (lf 900819985864589366) (lf 16174932113) (lf 16174932113)) (node (lf 16577880275) (lf 122607894986794) (lf 16577880275) (lf 16577880275)) (node (lf 3178841) (lf 909828284765110284) (lf 3178841) (lf 3178841)))) (node (node (node (lf 79174032212100) (lf 927831143100301328) (lf 909808495837659156) (lf 79174032212100)) (node (lf 12148170901) (lf 8043591149838238384156) (lf 12148170901) (lf 12148170901)) (node (lf 9224371956382669815962) (lf 8855419057754612645974) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846315707) (lf 1004423677276291154) (lf 16846315707) (lf 16846315707))) (node (node (lf 1946329093) (lf 963865988708352046) (lf 801732000385220646) (lf 1946329093)) (node (lf 1532085) (lf 102258876825640) (lf 1532085) (lf 1532085)) (node (lf 7852597349) (lf 134153237495924) (lf 7852597349) (lf 7852597349)) (node (lf 1157563659344281824) (lf 882796795557085222) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 221207) (lf 136352529055808) (lf 8560172056890246201400) (lf 221207)) (node (lf 128106595147973) (lf 9150548926545760272430) (lf 128106595147973) (lf 128106595147973)) (node (lf 8389533805) (lf 105014500835364) (lf 8389533805) (lf 8389533805)) (node (lf 3227955) (lf 127552476479576) (lf 3227955) (lf 3227955))) (node (node (lf 819750800901554310) (lf 1116971880478474256) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16309215443) (lf 8855419042361449857082) (lf 16309215443) (lf 16309215443)) (node (lf 139104933028083) (lf 105015306551346) (lf 139104933028083) (lf 139104933028083)) (node (lf 3539297) (lf 1044943972181000204) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 155659) (lf 3539313) (lf 747678904554389524) (lf 155659)) (node (lf 61026049810471) (lf 1008885487811166224) (lf 61026049810471) (lf 61026049810471)) (node (lf 48934106587207) (lf 1117010363385823296) (lf 48934106587207) (lf 48934106587207)) (node (lf 113038991888536552793096246) (lf 1004413780731969604) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1140973579) (lf 900809546141335580) (lf 101158828195876) (lf 1140973579)) (node (lf 135801968418983) (lf 8855337961075482624028) (lf 135801968418983) (lf 135801968418983)) (node (lf 16980353181) (lf 122610311200831) (lf 16980353181) (lf 16980353181)) (node (lf 1056891) (lf 1099005860212703327) (lf 1056891) (lf 1056891))) (node (node (lf 3825393685) (lf 1008905279020367907) (lf 891820483057057834) (lf 3825393685)) (node (lf 1441222253865320504) (lf 1135017065582231592) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 16040927463) (lf 122608834625548) (lf 16040927463) (lf 16040927463)) (node (lf 3457297) (lf 828760197098307634) (lf 3457297) (lf 3457297))) (node (node (lf 8191210140627507527822) (lf 981902377450422358) (lf 7453376426261984362564) (lf 8191210140627507527822)) (node (lf 1053955576127045770) (lf 1135006070465888308) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1974385) (lf 127556167467044) (lf 1974385) (lf 1974385)) (node (lf 3522881) (lf 101158828146700) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597587) (lf 3219847) (lf 6789203541226405904404) (lf 1597587)) (node (lf 92487031319406406334308386) (lf 8265105194513416765456) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 6510288983) (lf 9150512912042392404040) (lf 6510288983) (lf 6510288983)) (node (lf 113643749955258445950943288) (lf 1098986069003329604) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1187857) (lf 1135014318951071772) (lf 990893079265738788) (lf 1187857)) (node (lf 8120639543) (lf 9150593952646429409308) (lf 8120639543) (lf 8120639543)) (node (lf 12987084341976450662432) (lf 105015709597752) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2105535) (lf 134149546344460) (lf 2105535) (lf 2105535))) (node (node (lf 10537361547) (lf 1116992774085738550) (lf 7748524321546269409330) (lf 10537361547)) (node (lf 15369543813) (lf 1117015860944044072) (lf 15369543813) (lf 15369543813)) (node (lf 62129453998121) (lf 134153237331980) (lf 62129453998121) (lf 62129453998121)) (node (lf 3473693) (lf 1044936277747367992) (lf 3473693) (lf 3473693))) (node (node (lf 1335331) (lf 1080987066810892384) (lf 9003056050843736145988) (lf 1335331)) (node (lf 12322920488879339945998) (lf 9150548929844295155764) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1990771) (lf 945847187588923430) (lf 1990771) (lf 1990771)) (node (lf 3408207) (lf 101158828195852) (lf 3408207) (lf 3408207)))) (node (node (node (lf 4764917767) (lf 138549404860483) (lf 8560117993903508357140) (lf 4764917767)) (node (lf 64324987412517) (lf 927827290380107804) (lf 64324987412517) (lf 64324987412517)) (node (lf 138003542139091) (lf 8043744299713359953998) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153058410315186360) (lf 1004418179181199434) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10134659219) (lf 136350381572136) (lf 120952453791780) (lf 10134659219)) (node (lf 16644513974) (lf 981883680853491752) (lf 16644513974) (lf 16644513974)) (node (lf 1876131) (lf 12818907224) (lf 1876131) (lf 1876131)) (node (lf 8658034801) (lf 97865662087204) (lf 8658034801) (lf 8658034801))) (node (node (lf 10478164982626875768844) (lf 109964249595968) (lf 97863783350322) (lf 10478164982626875768844)) (node (lf 8486466157489772093634) (lf 1080959575597252654) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1117024664621449416) (lf 1004411578487455764) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3211559) (lf 945866981549686858) (lf 3211559) (lf 3211559))) (node (node (lf 56628540153895) (lf 7379400270195359711248) (lf 1044946171472969802) (lf 56628540153895)) (node (lf 16175079569) (lf 1116992771199598646) (lf 16175079569) (lf 16175079569)) (node (lf 16309182643) (lf 122608834625578) (lf 16309182643) (lf 16309182643)) (node (lf 3359067) (lf 101162317971468) (lf 3359067) (lf 3359067)))) (node (node (node (lf 109960827576454) (lf 981874338628845584) (lf 81371108933652) (lf 109960827576454)) (node (lf 16443187381) (lf 9297969746852769595420) (lf 16443187381) (lf 16443187381)) (node (lf 53332555816989) (lf 9150593984532266614870) (lf 53332555816989) (lf 53332555816989)) (node (lf 9298289549712696230074) (lf 120959097602136) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12147925139) (lf 1008901984982138926) (lf 828753596807315494) (lf 12147925139)) (node (lf 2072763) (lf 1080966172666970152) (lf 2072763) (lf 2072763)) (node (lf 7315693637) (lf 81370235961356) (lf 7315693637) (lf 7315693637)) (node (lf 3219847) (lf 91268592631846) (lf 3219847) (lf 3219847))) (node (node (lf 778255) (lf 963880282359513160) (lf 8560181064089500958776) (lf 778255)) (node (lf 128106595147913) (lf 9150593962542034059310) (lf 128106595147913) (lf 128106595147913)) (node (lf 7584211051) (lf 105015708942372) (lf 7584211051) (lf 7584211051)) (node (lf 3391797) (lf 120955406745692) (lf 3391797) (lf 3391797))) (node (node (lf 8486322024707295297670) (lf 810727102059282448) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14832787653) (lf 927851479636181056) (lf 14832787653) (lf 14832787653)) (node (lf 16980582645) (lf 1099000916571226162) (lf 16980582645) (lf 16980582645)) (node (lf 3260771) (lf 990902974870536204) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 1106053) (lf 3309941) (lf 882786895388770324) (lf 1106053)) (node (lf 16040452263) (lf 7600959357463881646096) (lf 16040452263) (lf 16040452263)) (node (lf 103367511432038939215052822) (lf 1117012562409111616) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130743) (lf 107764958036036) (lf 16712130743) (lf 16712130743))) (node (node (lf 5301723147) (lf 963859940924637212) (lf 891810587452260388) (lf 5301723147)) (node (lf 9076653869361651925142) (lf 8265069172313467502620) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778331) (lf 81372987777044) (lf 778331) (lf 778331)) (node (lf 1007735) (lf 9127100428) (lf 1007735) (lf 1007735))) (node (node (lf 5973155861) (lf 1080962877555081268) (lf 7453313365971596410930) (lf 5973155861)) (node (lf 565315) (lf 1117005965339246632) (lf 565315) (lf 565315)) (node (lf 16040911047) (lf 115455096930316) (lf 16040911047) (lf 16040911047)) (node (lf 3277077) (lf 945853787410153522) (lf 3277077) (lf 3277077))) (node (node (lf 4362346525) (lf 1080981569252753494) (lf 8117477227315245695044) (lf 4362346525)) (node (lf 7315480645) (lf 8265042163909842763828) (lf 7315480645) (lf 7315480645)) (node (lf 13577380161132323242088) (lf 134148203995172) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3260741) (lf 120952453365772) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2483134469) (lf 3441021) (lf 7748434233061047418900) (lf 2483134469)) (node (lf 102816619585683) (lf 8265123208911926280208) (lf 102816619585683) (lf 102816619585683)) (node (lf 66526963769417) (lf 8855401035659521736776) (lf 66526963769417) (lf 66526963769417)) (node (lf 113643749955257345633878072) (lf 1004418178912763974) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 149535729000462) (lf 102265520603176) (lf 909834881834975268) (lf 149535729000462)) (node (lf 3825639465) (lf 810743593928343592) (lf 3825639465) (lf 3825639465)) (node (lf 1153045214564941984) (lf 107761267105860) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2056383) (lf 801722106659618836) (lf 2056383) (lf 2056383))) (node (node (lf 14698111123) (lf 102265520652346) (lf 9002902918560800620594) (lf 14698111123)) (node (lf 56630687948871) (lf 1135043453861691432) (lf 56630687948871) (lf 56630687948871)) (node (lf 108807456308923179341512744) (lf 122605478903828) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3408159) (lf 909834885995774020) (lf 3408159) (lf 3408159))) (node (node (lf 417827) (lf 1117015863829921888) (lf 1044943972181147718) (lf 417827)) (node (lf 13893197967) (lf 9150566944242804670516) (lf 13893197967) (lf 13893197967)) (node (lf 7986896979) (lf 990896932522786854) (lf 7986896979) (lf 7986896979)) (node (lf 3162451) (lf 909824986230177804) (lf 3162451) (lf 3162451)))) (node (node (node (lf 10134560903) (lf 783715955024183312) (lf 7453367392674450538516) (lf 10134560903)) (node (lf 64325255864341) (lf 1080949679992406044) (lf 64325255864341) (lf 64325255864341)) (node (lf 138003542139035) (lf 9298122896727891165262) (lf 138003542139035) (lf 138003542139035)) (node (lf 8389615707) (lf 1044957722653294666) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013723795) (lf 810743601377476654) (lf 1044956066809085988) (lf 12013723795)) (node (lf 67623924949035) (lf 1135006070465789992) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892515) (lf 120955406639196) (lf 1892515) (lf 1892515)) (node (lf 8657969217) (lf 111059801817124) (lf 8657969217) (lf 8657969217))) (node (node (lf 10805813397) (lf 117658683621440) (lf 9003001997752602951730) (lf 10805813397)) (node (lf 8486466157489704943750) (lf 7896107279136445759534) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7181262891) (lf 1004418175557320724) (lf 7181262891) (lf 7181262891)) (node (lf 3162411) (lf 111059802095690) (lf 3162411) (lf 3162411))) (node (node (lf 56628003266567) (lf 810727101253877776) (lf 120953527566424) (lf 56628003266567)) (node (lf 131956429406352) (lf 8855446061760190873654) (lf 131956429406352) (lf 131956429406352)) (node (lf 68727329415221) (lf 1004403883919212594) (lf 68727329415221) (lf 68727329415221)) (node (lf 3539291) (lf 945863679390810124) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2885787659) (lf 1080953530431176720) (lf 9003001981259928535060) (lf 2885787659)) (node (lf 1499191) (lf 900805692213428252) (lf 1499191) (lf 1499191)) (node (lf 8389402717) (lf 9298276023513268551766) (lf 8389402717) (lf 8389402717)) (node (lf 68727329366109) (lf 12818677848) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 810733704834072708) (lf 1116999921649516590) (lf 8560172046994641551398) (lf 810733704834072708)) (node (lf 16980025501) (lf 117653516058664) (lf 16980025501) (lf 16980025501)) (node (lf 6778560549) (lf 14965571596) (lf 6778560549) (lf 6778560549)) (node (lf 3326211) (lf 1098969577671262246) (lf 3326211) (lf 3326211))) (node (node (lf 1319055) (lf 1117002669690388552) (lf 909828287046959160) (lf 1319055)) (node (lf 15638012041) (lf 9150404814656219037748) (lf 15638012041) (lf 15638012041)) (node (lf 7449927727) (lf 122608700391460) (lf 7449927727) (lf 7449927727)) (node (lf 3473719) (lf 134149546344556) (lf 3473719) (lf 3473719))) (node (node (lf 57728185999397) (lf 8043591143241168617488) (lf 57728185999397) (lf 57728185999397)) (node (lf 14161584277) (lf 1080973869248479296) (lf 14161584277) (lf 14161584277)) (node (lf 16980549861) (lf 1004411580903374904) (lf 16980549861) (lf 16980549861)) (node (lf 3211625) (lf 115454627168268) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1597573) (lf 3375481) (lf 81371108507668) (lf 1597573)) (node (lf 16174669969) (lf 8855337954478412857360) (lf 16174669969) (lf 16174669969)) (node (lf 135804116066455) (lf 1135030259721961536) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781943) (lf 1004423676336767044) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731956875) (lf 1008895937198424092) (lf 990889780730806308) (lf 9731956875)) (node (lf 35737953558581) (lf 8265105201110486532124) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827035) (lf 12818907172) (lf 1827035) (lf 1827035)) (node (lf 974943) (lf 107761266884620) (lf 974943) (lf 974943))) (node (node (lf 1261056277933637652) (lf 100066497396790) (lf 7305793456577180106802) (lf 1261056277933637652)) (node (lf 1614019) (lf 1080981565829988392) (lf 1614019) (lf 1614019)) (node (lf 15503777959) (lf 14965997580) (lf 15503777959) (lf 15503777959)) (node (lf 3408153) (lf 97865662562354) (lf 3408153) (lf 3408153))) (node (node (lf 794657) (lf 1135024764781297750) (lf 945863681135755332) (lf 794657)) (node (lf 7315480589) (lf 7896134304032744914996) (lf 7315480589) (lf 7315480589)) (node (lf 1657395039200706664) (lf 1004400584578973734) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3211591) (lf 801731996492808204) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630814725) (lf 3359103) (lf 801722104780570644) (lf 4630814725)) (node (lf 8929043885775664726162) (lf 9298167898639304491024) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12691900407449987498056) (lf 8855419050058031251528) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 141303956283625) (lf 990900776048754758) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1187977) (lf 113260637044776) (lf 107759387836452) (lf 1187977)) (node (lf 8120705081) (lf 963865983540641832) (lf 8120705081) (lf 8120705081)) (node (lf 942187) (lf 122608835166278) (lf 942187) (lf 942187)) (node (lf 1958111) (lf 909808497716707348) (lf 1958111) (lf 1958111))) (node (node (lf 1286173) (lf 963877535123947578) (lf 8560199075189475590194) (lf 1286173)) (node (lf 98531217785703672605851654) (lf 9150395804158429397038) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136905372803301) (lf 122605478952980) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522847) (lf 107761267212356) (lf 3522847) (lf 3522847))) (node (node (lf 10773348927599102173218) (lf 1117024659922944112) (lf 8560235117180634153034) (lf 10773348927599102173218)) (node (lf 16174932169) (lf 9298167918430513791028) (lf 16174932169) (lf 16174932169)) (node (lf 16577896691) (lf 122606687453222) (lf 16577896691) (lf 16577896691)) (node (lf 3342675) (lf 97863783038988) (lf 3342675) (lf 3342675)))) (node (node (node (lf 13355835527) (lf 837759150552727568) (lf 9002893894868871446548) (lf 13355835527)) (node (lf 11363716797751741415444) (lf 9297942725255005323292) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 9224371956933029675210) (lf 8855446074954330406990) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599019) (lf 1099000918181838922) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161436819) (lf 95668450885678) (lf 134148204101668) (lf 14161436819)) (node (lf 16845856947) (lf 1008906378532012072) (lf 16845856947) (lf 16845856947)) (node (lf 1990819) (lf 12818907244) (lf 1990819) (lf 1990819)) (node (lf 17249050849) (lf 9127690276) (lf 17249050849) (lf 17249050849))) (node (node (lf 990879889489084564) (lf 123158389325888) (lf 7453367412465659838520) (lf 990879889489084564)) (node (lf 57730333745223) (lf 8265069182209072152622) (lf 57730333745223) (lf 57730333745223)) (node (lf 68727060930667) (lf 1004423673115541524) (lf 68727060930667) (lf 68727060930667)) (node (lf 3326251) (lf 1044950571398529106) (lf 3326251) (lf 3326251))) (node (node (lf 88859811120682653817520134) (lf 963849490866176016) (lf 1044956067077619804) (lf 88859811120682653817520134)) (node (lf 12470404365078690807826) (lf 1080966172667019322) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 112434676557187077582389300) (lf 1004410480989077554) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 3440993) (lf 107759387836428) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13624369291) (lf 89620666974236) (lf 801731996492808228) (lf 13624369291)) (node (lf 93696104730989123407757334) (lf 1008892084880932892) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101305051) (lf 9298276025712291807322) (lf 15101305051) (lf 15101305051)) (node (lf 14020102025499227553884) (lf 134155384815704) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 5838659591) (lf 98966985769012) (lf 1098969576328855590) (lf 5838659591)) (node (lf 532543) (lf 136347495432232) (lf 532543) (lf 532543)) (node (lf 134155989721284) (lf 97862910623756) (lf 134155989721284) (lf 134155989721284)) (node (lf 3490055) (lf 108860778528810) (lf 3490055) (lf 3490055))) (node (node (lf 1269903) (lf 981897979403911246) (lf 1044936275599753272) (lf 1269903)) (node (lf 7181393995) (lf 9150422829054728552500) (lf 7181393995) (lf 7181393995)) (node (lf 16175194319) (lf 122609103093796) (lf 16175194319) (lf 16175194319)) (node (lf 3391803) (lf 828743699054886924) (lf 3391803) (lf 3391803))) (node (node (lf 1333122668064743460) (lf 9297969740255699828752) (lf 1333122668064743460) (lf 1333122668064743460)) (node (lf 16443482261) (lf 981897974504865856) (lf 16443482261) (lf 16443482261)) (node (lf 2023543) (lf 122607895248952) (lf 2023543) (lf 2023543)) (node (lf 3244397) (lf 127550328864780) (lf 3244397) (lf 3244397)))))) (node (node (node (node (node (lf 548869) (lf 3457393) (lf 127550597431308) (lf 548869)) (node (lf 90068884532267569981440010) (lf 927820693310537744) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 134154513055892) (lf 981902372551442496) (lf 134154513055892) (lf 134154513055892)) (node (lf 7986798679) (lf 891820484734795844) (lf 7986798679) (lf 7986798679))) (node (node (lf 1946296333) (lf 89620667170844) (lf 91266713174052) (lf 1946296333)) (node (lf 135802102669479) (lf 7896107269240841109532) (lf 135802102669479) (lf 135802102669479)) (node (lf 16980386013) (lf 14966390847) (lf 16980386013) (lf 16980386013)) (node (lf 17249050845) (lf 127556167499880) (lf 17249050845) (lf 17249050845))) (node (node (lf 14429642887) (lf 963869287243235380) (lf 882806686598234154) (lf 14429642887)) (node (lf 1564855) (lf 1008916274136809512) (lf 1564855) (lf 1564855)) (node (lf 7986798663) (lf 107758515421196) (lf 7986798663) (lf 7986798663)) (node (lf 3375377) (lf 127552476479530) (lf 3375377) (lf 3375377))) (node (node (lf 1826967) (lf 1117005970372755534) (lf 9003002001051137835064) (lf 1826967)) (node (lf 129207314768011) (lf 1008905279020466228) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040911023) (lf 14965997604) (lf 16040911023) (lf 16040911023)) (node (lf 3440961) (lf 1098959680723648524) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1204363) (lf 3506553) (lf 7748380189865518874644) (lf 1204363)) (node (lf 63225878454323) (lf 8855364976076177129488) (lf 63225878454323) (lf 63225878454323)) (node (lf 9076798001593970114710) (lf 8043708267617806041160) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528306077753) (lf 107759388057668) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 11745222791) (lf 1116999920441557020) (lf 891813885987192868) (lf 11745222791)) (node (lf 66524816023607) (lf 8855419025868775440412) (lf 66524816023607) (lf 66524816023607)) (node (lf 12986944728738600517664) (lf 12818907178) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 2105591) (lf 120955406614540) (lf 2105591) (lf 2105591))) (node (node (lf 6107144219) (lf 1008913531129298998) (lf 8560172053591711318066) (lf 6107144219)) (node (lf 11953940559313576148996) (lf 1117012562409111592) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129454227497) (lf 127558314950668) (lf 62129454227497) (lf 62129454227497)) (node (lf 3375389) (lf 945857085945036856) (lf 3375389) (lf 3375389))) (node (node (lf 15100813469) (lf 1080983770423492698) (lf 8560280149878373056580) (lf 15100813469)) (node (lf 1495254456089526340) (lf 8043744285419708792884) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 17248952553) (lf 891817740720455718) (lf 17248952553) (lf 17248952553)) (node (lf 3162443) (lf 1044926379994693644) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1105927) (lf 95668450910254) (lf 7748461254658811691028) (lf 1105927)) (node (lf 31339638579221) (lf 819740897712603164) (lf 31339638579221) (lf 31339638579221)) (node (lf 104576584825608357357961242) (lf 9150666034429723279432) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445854497302812360888) (lf 1098987168514957382) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3422740499) (lf 123156241842216) (lf 990902974870536228) (lf 3422740499)) (node (lf 136351858475188) (lf 900818886352863272) (lf 136351858475188) (lf 136351858475188)) (node (lf 1925349) (lf 115457848500306) (lf 1925349) (lf 1925349)) (node (lf 8658067569) (lf 1098959682066612244) (lf 8658067569) (lf 8658067569))) (node (node (lf 85837127537679366701088780) (lf 1116999922454822970) (lf 9002956961756329164850) (lf 85837127537679366701088780)) (node (lf 118210990497927) (lf 963865983540789294) (lf 118210990497927) (lf 118210990497927)) (node (lf 1080992019110461640) (lf 882786897200971796) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3309861) (lf 1044943974328762438) (lf 3309861) (lf 3309861))) (node (node (lf 30239724216359) (lf 702640709391581200) (lf 8560280153176907939914) (lf 30239724216359)) (node (lf 16175079625) (lf 981884780365217846) (lf 16175079625) (lf 16175079625)) (node (lf 16577880243) (lf 107764957872170) (lf 16577880243) (lf 16577880243)) (node (lf 3211609) (lf 101160975794188) (lf 3211609) (lf 3211609)))) (node (node (node (lf 900799099506311300) (lf 927848735286345744) (lf 9002920916466635718676) (lf 900799099506311300)) (node (lf 16443154611) (lf 8264952078723155656732) (lf 16443154611) (lf 16443154611)) (node (lf 1810525) (lf 9150566962934502342742) (lf 1810525) (lf 1810525)) (node (lf 16846250203) (lf 1044950569250971730) (lf 16846250203) (lf 16846250203))) (node (node (lf 3557007381) (lf 963877534318641198) (lf 9002812839971183280166) (lf 3557007381)) (node (lf 12550840477) (lf 900822184887795752) (lf 12550840477) (lf 12550840477)) (node (lf 7047258181) (lf 134149546344543) (lf 7047258181) (lf 7047258181)) (node (lf 3162371) (lf 891803994811842598) (lf 3162371) (lf 3162371))) (node (node (lf 221199) (lf 138549404860480) (lf 882806689282687032) (lf 221199)) (node (lf 110514274869385) (lf 9298122879135705120814) (lf 110514274869385) (lf 110514274869385)) (node (lf 8389501029) (lf 122606686879780) (lf 8389501029) (lf 8389501029)) (node (lf 3277107) (lf 9127690328) (lf 3277107) (lf 3277107))) (node (node (lf 1035927981531652258) (lf 1134986279256391696) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 16309248211) (lf 8855446063959214129210) (lf 16309248211) (lf 16309248211)) (node (lf 16712114419) (lf 122607492595762) (lf 16712114419) (lf 16712114419)) (node (lf 3162467) (lf 108858899480588) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 286739) (lf 3178869) (lf 81366679322644) (lf 286739)) (node (lf 11142328850567594852366) (lf 1080943082922835984) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48934106587159) (lf 1135024762163740736) (lf 48934106587159) (lf 48934106587159)) (node (lf 16712130803) (lf 945863686705791044) (lf 16712130803) (lf 16712130803))) (node (node (lf 1140973575) (lf 900827138327379996) (lf 107756703268900) (lf 1140973575)) (node (lf 135801968320663) (lf 9150485866255372320796) (lf 135801968320663) (lf 135801968320663)) (node (lf 1135030266232520860) (lf 12818907148) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1056887) (lf 134148204101727) (lf 1056887) (lf 1056887))) (node (node (lf 5972877333) (lf 1008905283517022260) (lf 1044942872669356074) (lf 5972877333)) (node (lf 11806492703664705568800) (lf 981897974504865832) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577798375) (lf 111057050353676) (lf 16577798375) (lf 16577798375)) (node (lf 3490065) (lf 882803392626851890) (lf 3490065) (lf 3490065))) (node (node (lf 1318945) (lf 981902379597906006) (lf 891820485607211076) (lf 1318945)) (node (lf 1053962173196812426) (lf 7600959377255090946100) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 62129856946281) (lf 127550328922148) (lf 62129856946281) (lf 62129856946281)) (node (lf 3547567) (lf 107756703219724) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 3375485) (lf 7231925398996240449556) (lf 7158066364012550996100)) (node (lf 92487031301390908245950482) (lf 8855401004873196158992) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 66526426882121) (lf 9298086864632337252424) (lf 66526426882121) (lf 66526426882121)) (node (lf 113643749955258445950812216) (lf 1099000917779185732) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1224996691971784716) (lf 95668450738216) (lf 1044936275599491108) (lf 1224996691971784716)) (node (lf 35737953542185) (lf 9298167905236374257692) (lf 35737953542185) (lf 35737953542185)) (node (lf 17248821469) (lf 122607895642168) (lf 17248821469) (lf 17248821469)) (node (lf 2056439) (lf 81372987555860) (lf 2056439) (lf 2056439))) (node (node (lf 12550643867) (lf 1116999922186387510) (lf 891810588660383794) (lf 12550643867)) (node (lf 1026930679425286276) (lf 1135030259721961512) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66527500509225) (lf 134148203995148) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490077) (lf 101164197445688) (lf 3490077) (lf 3490077))) (node (node (lf 303139) (lf 1080987063388209219) (lf 1098986069003436100) (lf 303139)) (node (lf 12322920488879339913230) (lf 9298122882434240004148) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7986913395) (lf 1004418176765280294) (lf 7986913395) (lf 7986913395)) (node (lf 3457359) (lf 828760191729549324) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4765048839) (lf 734172510832263184) (lf 828743702544842772) (lf 4765048839)) (node (lf 64324987412501) (lf 963856087935942684) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510733439131) (lf 8265105228598277226574) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153058410180968632) (lf 122609103208522) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10403094675) (lf 138549404860456) (lf 127550328864804) (lf 10403094675)) (node (lf 16644513972) (lf 1008905279020367912) (lf 16644513972) (lf 16644513972)) (node (lf 1925351) (lf 9127583832) (lf 1925351) (lf 1925351)) (node (lf 8658034785) (lf 101164197019684) (lf 8658034785) (lf 8658034785))) (node (node (lf 10537361557) (lf 113260637044800) (lf 1098976173398622258) (lf 10537361557)) (node (lf 7896134315035445444742) (lf 1116988373153087534) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1925227) (lf 909808494965243924) (lf 1925227) (lf 1925227)) (node (lf 3326247) (lf 111059801931850) (lf 3326247) (lf 3326247))) (node (node (lf 56627600613383) (lf 8264843985735028801552) (lf 9003056054142271029322) (lf 56627600613383)) (node (lf 131956429406408) (lf 1135007169977516086) (lf 131956429406408) (lf 131956429406408)) (node (lf 9224480056519836713138) (lf 12818513962) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3391835) (lf 1098979471933243404) (lf 3391835) (lf 3391835)))) (node (node (node (lf 109960827576452) (lf 981891930814890000) (lf 1098959680724205588) (lf 109960827576452)) (node (lf 134702591025301) (lf 819740898383806492) (lf 134702591025301) (lf 134702591025301)) (node (lf 8389369947) (lf 9298167937122211463254) (lf 8389369947) (lf 8389369947)) (node (lf 2072701) (lf 120952655151192) (lf 2072701) (lf 2072701))) (node (node (lf 10537312389) (lf 1008913530592428078) (lf 828753598149492774) (lf 10537312389)) (node (lf 16980074653) (lf 1135009369000722472) (lf 16980074653) (lf 16980074653)) (node (lf 7315693605) (lf 122605478772748) (lf 7315693605) (lf 7315693605)) (node (lf 3285391) (lf 990883186614173734) (lf 3285391) (lf 3285391))) (node (node (lf 86441664369572614215221262) (lf 981894683016511560) (lf 891813888537444408) (lf 86441664369572614215221262)) (node (lf 15638012101) (lf 9298167915131978907694) (lf 15638012101) (lf 15638012101)) (node (lf 7584211047) (lf 122607894986788) (lf 7584211047) (lf 7584211047)) (node (lf 3424565) (lf 1098999264485212252) (lf 3424565) (lf 3424565))) (node (node (lf 31338833174565) (lf 7379508356586416799760) (lf 31338833174565) (lf 31338833174565)) (node (lf 16443482323) (lf 963880277192015936) (lf 16443482323) (lf 16443482323)) (node (lf 139104933028021) (lf 882810542673657912) (lf 139104933028021) (lf 139104933028021)) (node (lf 3309923) (lf 1044946171204288524) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1138821) (lf 3342709) (lf 891794094777729044) (lf 1138821)) (node (lf 1071961176664227982) (lf 7896107262643771342864) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 135804116164807) (lf 1135026961187029056) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880279) (lf 107758515585092) (lf 16577880279) (lf 16577880279))) (node (node (lf 3154239495) (lf 963877533110681628) (lf 909824986230177828) (lf 3154239495)) (node (lf 9076653869361651826838) (lf 8855364982673246896156) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778327) (lf 105013293678612) (lf 778327) (lf 778327)) (node (lf 1007727) (lf 91268592222220) (lf 1007727) (lf 1007727))) (node (node (lf 1261038684136980500) (lf 1135006073083625524) (lf 828760193877082162) (lf 1261038684136980500)) (node (lf 581699) (lf 1135020364117164072) (lf 581699) (lf 581699)) (node (lf 16040911015) (lf 122609640030220) (lf 16040911015) (lf 16040911015)) (node (lf 3293461) (lf 97865662398514) (lf 3293461) (lf 3293461))) (node (node (lf 6509830173) (lf 1080981571400237142) (lf 8560199085085080240196) (lf 6509830173)) (node (lf 5033730061) (lf 8855337974269622157364) (lf 5033730061) (lf 5033730061)) (node (lf 1657386792662171752) (lf 134155384815652) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3293509) (lf 127550328438796) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630618117) (lf 3473789) (lf 801722103438393364) (lf 4630618117)) (node (lf 133603213631667) (lf 8855419019271705673744) (lf 133603213631667) (lf 133603213631667)) (node (lf 6510288969) (lf 9150548940839411433544) (lf 6510288969) (lf 6510288969)) (node (lf 136905775554793) (lf 108864469663814) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 149535729000460) (lf 10939269160) (lf 107758045659172) (lf 149535729000460)) (node (lf 8120639541) (lf 95661806960680) (lf 8120639541) (lf 8120639541)) (node (lf 843877) (lf 122608700948548) (lf 843877) (lf 843877)) (node (lf 2023663) (lf 828743704423890964) (lf 2023663) (lf 2023663))) (node (node (lf 14698111115) (lf 107214866481210) (lf 7748542335944778924082) (lf 14698111115)) (node (lf 56630687883271) (lf 810743594733699118) (lf 56630687883271) (lf 56630687883271)) (node (lf 108807751456828358694338600) (lf 860278798225293332) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3440927) (lf 107761267048516) (lf 3440927) (lf 3440927))) (node (node (lf 1368227) (lf 1117015865977405536) (lf 108858899628102) (lf 1368227)) (node (lf 16040714439) (lf 9298140896832749518900) (lf 16040714439) (lf 16040714439)) (node (lf 7986896947) (lf 1004423674323501094) (lf 7986896947) (lf 7986896947)) (node (lf 3195219) (lf 945853783786012684) (lf 3195219) (lf 3195219)))) (node (node (node (lf 11208302727) (lf 878297594512916496) (lf 7748515297854340235284) (lf 11208302727)) (node (lf 64324987297813) (lf 1116978477548240924) (lf 64324987297813) (lf 64324987297813)) (node (lf 138003407855819) (lf 8265123242996786741326) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615675) (lf 111057922941002) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161207443) (lf 819750800632234030) (lf 120953527566372) (lf 14161207443)) (node (lf 11585104751532957909018) (lf 100059853537320) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1990891) (lf 122610311561308) (lf 1990891) (lf 1990891)) (node (lf 8657838145) (lf 9127526436) (lf 8657838145) (lf 8657838145))) (node (node (lf 121506840682645) (lf 119857706909760) (lf 9003056040948131495986) (lf 121506840682645)) (node (lf 1646665) (lf 8265042160611307880494) (lf 1646665) (lf 1646665)) (node (lf 16040943819) (lf 105013293285396) (lf 16040943819) (lf 16040943819)) (node (lf 3244331) (lf 1098989368880562250) (lf 3244331) (lf 3244331))) (node (node (lf 56628540137479) (lf 79169132494864) (lf 1098999263142838360) (lf 56628540137479)) (node (lf 131956429357200) (lf 900822184887844922) (lf 131956429357200) (lf 131956429357200)) (node (lf 68727597867061) (lf 882803388063408178) (lf 68727597867061) (lf 68727597867061)) (node (lf 3318163) (lf 107758045659148) (lf 3318163) (lf 3318163)))) (node (node (node (lf 5033271307) (lf 1116982327450206224) (lf 9003056024455457079316) (lf 5033271307)) (node (lf 31339772796967) (lf 927827290380304412) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510321693) (lf 8855446081551400173658) (lf 6510321693) (lf 6510321693)) (node (lf 114852675792889672658419804) (lf 7248535640) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1237015) (lf 1135002774548742190) (lf 882796793678037030) (lf 1237015)) (node (lf 2072733) (lf 119852807749672) (lf 2072733) (lf 2072733)) (node (lf 16443580645) (lf 105014500835340) (lf 16443580645) (lf 16443580645)) (node (lf 3350935) (lf 97865662087210) (lf 3350935) (lf 3350935))) (node (node (lf 1564833) (lf 1117002671837872200) (lf 945857082723811384) (lf 1564833)) (node (lf 1044945627757707400) (lf 9297978767246163886132) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449731119) (lf 108858027065380) (lf 7449731119) (lf 7449731119)) (node (lf 3506487) (lf 81366276538380) (lf 3506487) (lf 3506487))) (node (node (lf 1333096278779019300) (lf 8264952072126085890064) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 16443400341) (lf 1117002666804314176) (lf 16443400341) (lf 16443400341)) (node (lf 16980549813) (lf 1004413779926663224) (lf 16980549813) (lf 16980549813)) (node (lf 3309929) (lf 1044950569250865164) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1138823) (lf 3408249) (lf 1098959680723779604) (lf 1138823)) (node (lf 1974417) (lf 9150485859658302554128) (lf 1974417) (lf 1974417)) (node (lf 1108007568553951430) (lf 1117024657037197376) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577650871) (lf 1044942878508122180) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731956871) (lf 1008913529384468508) (lf 1044932977064558628) (lf 9731956871)) (node (lf 31339772813353) (lf 8855401011470265925660) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827031) (lf 9127583780) (lf 1827031) (lf 1827031)) (node (lf 909407) (lf 108860778528780) (lf 909407) (lf 909407))) (node (node (lf 1261056277933719574) (lf 107214598045750) (lf 7453367409167124955186) (lf 1261056277933719574)) (node (lf 1630403) (lf 1117010363385823272) (lf 1630403) (lf 1630403)) (node (lf 9076870068535266164902) (lf 120952655151116) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424537) (lf 1098976174741028914) (lf 3424537) (lf 3424537))) (node (node (lf 4362346513) (lf 1135024766928781398) (lf 990899676335767620) (lf 4362346513)) (node (lf 7315628101) (lf 8265069185507607035956) (lf 7315628101) (lf 7315628101)) (node (lf 16175194345) (lf 860288695038050342) (lf 16175194345) (lf 16175194345)) (node (lf 3260743) (lf 828753594659684364) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10000343173) (lf 3383707) (lf 9002812830075578630164) (lf 10000343173)) (node (lf 8929061900174174208146) (lf 9150666003643397701648) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1794139) (lf 9298140907827865796680) (lf 1794139) (lf 1794139)) (node (lf 141303956283577) (lf 1004423676470984774) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1319057) (lf 117658683621416) (lf 1098986069003108388) (lf 1319057)) (node (lf 8120639529) (lf 1008901980485435432) (lf 8120639529) (lf 8120639529)) (node (lf 942147) (lf 111063493312586) (lf 942147) (lf 942147)) (node (lf 1827007) (lf 81372987981844) (lf 1827007) (lf 1827007))) (node (node (lf 15944730714125) (lf 1008908582051905594) (lf 9002920932959310135346) (lf 15944730714125)) (node (lf 98531217821732469624815622) (lf 819750793988456494) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789388489) (lf 1004400583371014164) (lf 132506789388489) (lf 132506789388489)) (node (lf 3178789) (lf 1098986070345678916) (lf 3178789) (lf 3178789))) (node (node (lf 10773348921001831055364) (lf 1117024662070427760) (lf 945866979670638666) (lf 10773348921001831055364)) (node (lf 13893181585) (lf 9150666023434607001652) (lf 13893181585) (lf 13893181585)) (node (lf 16846332147) (lf 1098983323579875366) (lf 16846332147) (lf 16846332147)) (node (lf 3359063) (lf 1098976173398310924) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11208417415) (lf 89619861864464) (lf 9002902902068126203924) (lf 11208417415)) (node (lf 12416622771) (lf 810733699129049116) (lf 12416622771) (lf 12416622771)) (node (lf 8191345281055680184474) (lf 9150593980134220103758) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599003) (lf 115461539430482) (lf 16980599003) (lf 16980599003))) (node (node (lf 7748434236364146507923) (lf 107214061174830) (lf 882796790993469478) (lf 7748434236364146507923)) (node (lf 16845856923) (lf 1080963973643681832) (lf 16845856923) (lf 16845856923)) (node (lf 8929278100447367282850) (lf 9127690335) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249018097) (lf 134149546344484) (lf 17249018097) (lf 17249018097))) (node (node (lf 270359) (lf 131952334995520) (lf 7748515317645549535288) (lf 270359)) (node (lf 57730333745221) (lf 9150512897748741242926) (lf 57730333745221) (lf 57730333745221)) (node (lf 7584194667) (lf 81371108990996) (lf 7584194667) (lf 7584194667)) (node (lf 3359023) (lf 115457848606802) (lf 3359023) (lf 3359023))) (node (node (lf 88859811120685952352403462) (lf 981863889644093456) (lf 9003056064037875679324) (lf 88859811120685952352403462)) (node (lf 12470512451469747699730) (lf 1116994970222854202) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 13724918087124272316468) (lf 1004411580500721714) (lf 13724918087124272316468) (lf 13724918087124272316468)) (node (lf 3473761) (lf 1098986069003108364) (lf 3473761) (lf 3473761)))) (node (node (node (lf 111061010333835) (lf 85766403588124) (lf 882796790993436708) (lf 111061010333835)) (node (lf 101717107957927) (lf 1080949679992602652) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103322218715) (lf 9150666047623862812768) (lf 139103322218715) (lf 139103322218715)) (node (lf 14020102025498824900700) (lf 1044956066809110620) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 5838921751) (lf 98960543318068) (lf 9003001991155533185062) (lf 5838921751)) (node (lf 516155) (lf 138546787123240) (lf 516155) (lf 516155)) (node (lf 1892455) (lf 122607492284428) (lf 1892455) (lf 1892455)) (node (lf 3178765) (lf 111059801817130) (lf 3178765) (lf 3178765))) (node (node (lf 1564827) (lf 1008919577168183374) (lf 101162318233656) (lf 1564827)) (node (lf 58829979639883) (lf 900818886352961588) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194287) (lf 115455096930340) (lf 16175194287) (lf 16175194287)) (node (lf 3506491) (lf 882786895388639244) (lf 3506491) (lf 3506491))) (node (node (lf 10994520702000933650442) (lf 819734301314039824) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 16443285653) (lf 1008919572671742016) (lf 16443285653) (lf 16443285653)) (node (lf 8121147507) (lf 1044940129259290680) (lf 8121147507) (lf 8121147507)) (node (lf 3285391) (lf 7248478220) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 90119) (lf 3482023) (lf 1099005860212703244) (lf 90119)) (node (lf 1433647) (lf 963849490866372624) (lf 1433647) (lf 1433647)) (node (lf 134155184144532) (lf 1008923970718318656) (lf 134155184144532) (lf 134155184144532)) (node (lf 7986798647) (lf 1004411581708681284) (lf 7986798647) (lf 7986798647))) (node (node (lf 9887580933094851559428) (lf 85766403784732) (lf 1098969576328445988) (lf 9887580933094851559428)) (node (lf 135802102669463) (lf 8043681221830785957916) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101304989) (lf 107764958093380) (lf 15101304989) (lf 15101304989)) (node (lf 16980549853) (lf 127550597431391) (lf 16980549853) (lf 16980549853))) (node (node (lf 14429905047) (lf 963877534721294388) (lf 101160975794218) (lf 14429905047)) (node (lf 1564847) (lf 1080973869248479272) (lf 1564847) (lf 1564847)) (node (lf 7986798631) (lf 122608700391436) (lf 7986798631) (lf 7986798631)) (node (lf 3408145) (lf 9127690282) (lf 3408145) (lf 3408145))) (node (node (lf 1564815) (lf 1135020366734786638) (lf 1044936275868319800) (lf 1564815)) (node (lf 1053962173398212802) (lf 1080962874132135988) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040714415) (lf 120952655151140) (lf 16040714415) (lf 16040714415)) (node (lf 3473729) (lf 91262015537164) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1335435) (lf 3539321) (lf 747678909252026388) (lf 1335435)) (node (lf 32439284424723) (lf 9298086833846011674640) (lf 32439284424723) (lf 32439284424723)) (node (lf 53332287348809) (lf 8265069196502723313736) (lf 53332287348809) (lf 53332287348809)) (node (lf 66528305946681) (lf 122608700719172) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 13892968591) (lf 1134996726765027356) (lf 945857082320945188) (lf 13892968591)) (node (lf 3825655849) (lf 9298140883638609985564) (lf 3825655849) (lf 3825655849)) (node (lf 106390194929471084095537184) (lf 105015306944562) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105583) (lf 127552476479500) (lf 2105583) (lf 2105583))) (node (node (lf 6107389979) (lf 1080963977066709046) (lf 9002893911361545863218) (lf 6107389979)) (node (lf 15369576645) (lf 1135026961187029032) (lf 15369576645) (lf 15369576645)) (node (lf 66528037642313) (lf 7248535564) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391773) (lf 101164197281848) (lf 3391773) (lf 3391773))) (node (node (lf 15100813457) (lf 1117012567442522202) (lf 990899677409542212) (lf 15100813457)) (node (lf 1495254456089526284) (lf 8265105214304626065460) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 1974505) (lf 1004411579695415334) (lf 1974505) (lf 1974505)) (node (lf 3391821) (lf 91266713174028) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4764852231) (lf 100066497421366) (lf 828743701202665492) (lf 4764852231)) (node (lf 64325255864371) (lf 85766202261532) (lf 64325255864371) (lf 64325255864371)) (node (lf 104576584825608357357895706) (lf 9298239987019668127816) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153058410315284664) (lf 1099000917913403462) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5570256915) (lf 123151745310760) (lf 1044946171204288548) (lf 5570256915)) (node (lf 136351858475188) (lf 927840484519739432) (lf 136351858475188) (lf 136351858475188)) (node (lf 1990885) (lf 122609640472658) (lf 1990885) (lf 1990885)) (node (lf 8658067553) (lf 91268592222244) (lf 8658067553) (lf 8658067553))) (node (node (lf 10478164982626875818004) (lf 1135009371618508858) (lf 990889780731117618) (lf 10478164982626875818004)) (node (lf 127008023109831) (lf 981880382318706734) (lf 127008023109831) (lf 127008023109831)) (node (lf 1117020816129425608) (lf 1004410478975811604) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3326245) (lf 108860778840134) (lf 3326245) (lf 3326245))) (node (node (lf 25841275035655) (lf 6641530507245635469328) (lf 990902975944425546) (lf 25841275035655)) (node (lf 15101141137) (lf 1008906378532094006) (lf 15101141137) (lf 15101141137)) (node (lf 16846315731) (lf 107758515421226) (lf 16846315731) (lf 16846315731)) (node (lf 3277145) (lf 990893079265738764) (lf 3277145) (lf 3277145)))) (node (node (node (lf 900799099506311300) (lf 963859940119330832) (lf 9002956945263654748180) (lf 900799099506311300)) (node (lf 134702322573461) (lf 8855247889082935050268) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510321755) (lf 9298140915524447191126) (lf 6510321755) (lf 6510321755)) (node (lf 16846250171) (lf 122609640243282) (lf 16846250171) (lf 16846250171))) (node (node (lf 10182836931262867980292) (lf 981880387217866798) (lf 7231952430489609371686) (lf 10182836931262867980292)) (node (lf 16980074677) (lf 927843783054671912) (lf 16980074677) (lf 16980074677)) (node (lf 7047258149) (lf 134155384979572) (lf 7047258149) (lf 7047258149)) (node (lf 3187075) (lf 909818393321357350) (lf 3187075) (lf 3187075))) (node (node (lf 188431) (lf 138551552344128) (lf 9002893914660080746552) (lf 188431)) (node (lf 15638012103) (lf 9298140893534214635566) (lf 15638012103) (lf 15638012103)) (node (lf 13429788193594314408036) (lf 14965620772) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3309875) (lf 134149546344536) (lf 3309875) (lf 3309875))) (node (node (lf 1035923583015338118) (lf 7379481334988652527632) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698569875) (lf 9150593969139103825978) (lf 14698569875) (lf 14698569875)) (node (lf 16980549875) (lf 1004423675128807474) (lf 16980549875) (lf 16980549875)) (node (lf 3195235) (lf 945866977925742604) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 548883) (lf 3195253) (lf 801722100888141844) (lf 548883)) (node (lf 11142328850567594819598) (lf 1116971880478670864) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 65426915254343) (lf 1008926169741606976) (lf 65426915254343) (lf 65426915254343)) (node (lf 16712130791) (lf 945863680263340100) (lf 16712130791) (lf 16712130791))) (node (node (lf 3154255887) (lf 927831143905607708) (lf 828760191729549348) (lf 3154255887)) (node (lf 7010591510958326464662) (lf 9298059818845317169180) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 9127583756) (lf 1826911) (lf 1826911)) (node (lf 1056879) (lf 134155384815724) (lf 1056879) (lf 1056879))) (node (node (lf 3825475605) (lf 1008905279020490804) (lf 7231952437086679138354) (lf 3825475605)) (node (lf 1441222253865320480) (lf 1008919572671741992) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 15638257863) (lf 122609103093772) (lf 15638257863) (lf 15638257863)) (node (lf 3522833) (lf 891810591881609266) (lf 3522833) (lf 3522833))) (node (node (lf 270365) (lf 1008923975214694486) (lf 7748542345840383574084) (lf 270365)) (node (lf 8634058124478159274122) (lf 7896107282434980642868) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 70926084186217) (lf 12818677796) (lf 70926084186217) (lf 70926084186217)) (node (lf 3178821) (lf 111055640756236) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1089541) (lf 3391869) (lf 7305712375291212873748) (lf 1089541)) (node (lf 92487031319406406267060242) (lf 9150548910053085855760) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 5973401673) (lf 8043744296414825070664) (lf 5973401673) (lf 5973401673)) (node (lf 113643491687329514818043960) (lf 1004413780866187334) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 149534722342924) (lf 98966985670696) (lf 101162317971492) (lf 149534722342924)) (node (lf 4362543157) (lf 9150666010240467468316) (lf 4362543157) (lf 4362543157)) (node (lf 15101304993) (lf 107761266884671) (lf 15101304993) (lf 15101304993)) (node (lf 2056431) (lf 747678911131074580) (lf 2056431) (lf 2056431))) (node (node (lf 14698127515) (lf 1135007172595253302) (lf 8117459203021131530290) (lf 14698127515)) (node (lf 1630279) (lf 1117024657037197352) (lf 1630279) (lf 1630279)) (node (lf 108807751488355205487820872) (lf 134155384815628) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3522845) (lf 1098979473275912248) (lf 3522845) (lf 3522845))) (node (node (lf 319523) (lf 1080987068958376032) (lf 7748542346939895201862) (lf 319523)) (node (lf 13893198023) (lf 8265123228703135580212) (lf 13893198023) (lf 13893198023)) (node (lf 7852679251) (lf 105014501244966) (lf 7852679251) (lf 7852679251)) (node (lf 3490127) (lf 882803388063301644) (lf 3490127) (lf 3490127)))) (node (node (node (lf 9666409167489918418951) (lf 878287698908119056) (lf 9002839851673342902292) (lf 9666409167489918418951)) (node (lf 31339638464533) (lf 981870486713860124) (lf 31339638464533) (lf 31339638464533)) (node (lf 138003542139083) (lf 8855401038958056620110) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056315) (lf 990902975072010314) (lf 2056315) (lf 2056315))) (node (node (lf 12013707411) (lf 138546787147816) (lf 7248478244) (lf 12013707411)) (node (lf 1531963) (lf 1080962874132037672) (lf 1531963) (lf 1531963)) (node (lf 1990887) (lf 14966390872) (lf 1990887) (lf 1990887)) (node (lf 8658034753) (lf 107761266884644) (lf 8658034753) (lf 8658034753))) (node (node (lf 121506572230805) (lf 113262784528448) (lf 8560280139982768406578) (lf 121506572230805)) (node (lf 8486430125394151096454) (lf 1135002771931004974) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742795) (lf 1004413777510744084) (lf 7315742795) (lf 7315742795)) (node (lf 3424553) (lf 990902977823473738) (lf 3424553) (lf 3424553))) (node (node (lf 30239724199943) (lf 9150287701274697891856) (lf 1098989367538319434) (lf 30239724199943)) (node (lf 123159128375440) (lf 8265042165009354391606) (lf 123159128375440) (lf 123159128375440)) (node (lf 2007157) (lf 122610311200810) (lf 2007157) (lf 2007157)) (node (lf 3473755) (lf 891820483057057804) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1138699) (lf 1008895936393117712) (lf 8560280123490093989908) (lf 1138699)) (node (lf 16443154581) (lf 8264961085922410414108) (lf 16443154581) (lf 16443154581)) (node (lf 6241869853) (lf 9150666042126304673878) (lf 6241869853) (lf 6241869853)) (node (lf 68727732084845) (lf 122610311200856) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12147990677) (lf 1080959579020197934) (lf 7453367402570055188518) (lf 12147990677)) (node (lf 1482909) (lf 109955995140136) (lf 1482909) (lf 1482909)) (node (lf 7852564549) (lf 12818087948) (lf 7852564549) (lf 7852564549)) (node (lf 3293443) (lf 1044926382142717990) (lf 3293443) (lf 3293443))) (node (node (lf 1319067) (lf 1008916278633300040) (lf 909828285704781880) (lf 1319067)) (node (lf 13490495625) (lf 819754092523339828) (lf 13490495625) (lf 13490495625)) (node (lf 7584211023) (lf 107764957872164) (lf 7584211023) (lf 7584211023)) (node (lf 3408183) (lf 127552476512360) (lf 3408183) (lf 3408183))) (node (node (lf 57727112241189) (lf 7600869285471334072336) (lf 57727112241189) (lf 57727112241189)) (node (lf 14832787605) (lf 981894675969933376) (lf 14832787605) (lf 14832787605)) (node (lf 16712114405) (lf 882806688410271800) (lf 16712114405) (lf 16712114405)) (node (lf 3342691) (lf 111057922768908) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 945837291111481364) (lf 1204357)) (node (lf 1433745) (lf 8043681215233716191248) (lf 1433745) (lf 1433745)) (node (lf 118211661586583) (lf 1080987063388209216) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880247) (lf 122608700555332) (lf 16577880247) (lf 16577880247))) (node (node (lf 5301723143) (lf 981874339434151964) (lf 945853783786012708) (lf 5301723143)) (node (lf 9076653868811560468630) (lf 9298086840443081441308) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778319) (lf 81372988039188) (lf 778319) (lf 778319)) (node (lf 1007711) (lf 97865662087180) (lf 1007711) (lf 1007711))) (node (node (lf 1261056276323024916) (lf 1135014320561684532) (lf 8117396152626348228658) (lf 1261056276323024916)) (node (lf 614467) (lf 981902372551442472) (lf 614467) (lf 614467)) (node (lf 16577781959) (lf 12818513932) (lf 16577781959) (lf 16577781959)) (node (lf 3326229) (lf 990889783683940402) (lf 3326229) (lf 3326229))) (node (node (lf 270353) (lf 1117010366271782998) (lf 909834884116725828) (lf 270353)) (node (lf 7315628107) (lf 9150485879449511854132) (lf 7315628107) (lf 7315628107)) (node (lf 1657395039200723052) (lf 122606686912550) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3342661) (lf 7248052236) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2483200005) (lf 3506557) (lf 8117369114535909539860) (lf 2483200005)) (node (lf 6863008549520194945170) (lf 8855446040869469945872) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8120967257) (lf 9298122893429356281928) (lf 8120967257) (lf 8120967257)) (node (lf 136905775554745) (lf 108858027212870) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1187983) (lf 4496818216) (lf 990899676335603748) (lf 1187983)) (node (lf 4362543145) (lf 900815587817930792) (lf 4362543145) (lf 4362543145)) (node (lf 942181) (lf 108864470057030) (lf 942181) (lf 942181)) (node (lf 2023647) (lf 882786899952435220) (lf 2023647) (lf 2023647))) (node (node (lf 14698373275) (lf 927843788759089210) (lf 909824987169898546) (lf 14698373275)) (node (lf 98531217821735768226848834) (lf 7379508373079091216430) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 136905372803303) (lf 747678908379611156) (lf 136905372803303) (lf 136905372803303)) (node (lf 3473695) (lf 990899679288590404) (lf 3473695) (lf 3473695))) (node (node (lf 1466531) (lf 1135030262339436640) (lf 990900776921169990) (lf 1466531)) (node (lf 8781650092016033906830) (lf 8855446060660679245876) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8255332435) (lf 1044940128051331110) (lf 8255332435) (lf 8255332435)) (node (lf 3277139) (lf 97862440861708) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13355786375) (lf 819744752043212816) (lf 8560172037099036901396) (lf 13355786375)) (node (lf 11363446580124630417428) (lf 1134992876326158364) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 120410684874907) (lf 8855419053356566134862) (lf 120410684874907) (lf 120410684874907)) (node (lf 8255135803) (lf 122609103372362) (lf 8255135803) (lf 8255135803))) (node (node (lf 12013756563) (lf 878301994572759086) (lf 127550597431332) (lf 12013756563)) (node (lf 11585104751532957843482) (lf 900819985864507432) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1925283) (lf 127552476479583) (lf 1925283) (lf 1925283)) (node (lf 17249050873) (lf 120955406614564) (lf 17249050873) (lf 17249050873))) (node (node (lf 14832378013) (lf 119859854393408) (lf 1098976173398786098) (lf 14832378013)) (node (lf 48933166964805) (lf 8855337970971087274030) (lf 48933166964805) (lf 48933166964805)) (node (lf 16846250187) (lf 81370236518420) (lf 16846250187) (lf 16846250187)) (node (lf 3260715) (lf 115457848442962) (lf 3260715) (lf 3260715))) (node (node (lf 88859811120685952419553314) (lf 900799095143464976) (lf 127550597431384) (lf 88859811120685952419553314)) (node (lf 1728595) (lf 963872580610555962) (lf 1728595) (lf 1728595)) (node (lf 68727329300533) (lf 882810542271004722) (lf 68727329300533) (lf 68727329300533)) (node (lf 3375457) (lf 990899676335603724) (lf 3375457) (lf 3375457)))) (node (node (node (lf 5033517067) (lf 1116999919636250640) (lf 1098959680724369428) (lf 5033517067)) (node (lf 65424633258023) (lf 963856087936139292) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725987057693) (lf 9150593986731289870426) (lf 68725987057693) (lf 68725987057693)) (node (lf 14020102025499227619436) (lf 14966161496) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 450583) (lf 819754099167117364) (lf 9002893904764476096550) (lf 450583)) (node (lf 138550948823196) (lf 123151745286184) (lf 138550948823196) (lf 138550948823196)) (node (lf 15638241477) (lf 91265840758796) (lf 15638241477) (lf 15638241477)) (node (lf 3408135) (lf 101164197019690) (lf 3408135) (lf 3408135))) (node (node (lf 1826977) (lf 963883580894396494) (lf 945857084065988664) (lf 1826977)) (node (lf 1663051) (lf 837768491032854580) (lf 1663051) (lf 1663051)) (node (lf 16175194347) (lf 122608834625572) (lf 16175194347) (lf 16175194347)) (node (lf 3277113) (lf 747678904554258444) (lf 3277113) (lf 3277113))) (node (node (lf 10920940896786378440740) (lf 8855247882485865283600) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 16443482309) (lf 1135017065582231616) (lf 16443482309) (lf 16443482309)) (node (lf 16443547829) (lf 1004418177973239864) (lf 16443547829) (lf 16443547829)) (node (lf 3342697) (lf 115455969345548) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1204359) (lf 3424633) (lf 747678904822841364) (lf 1204359)) (node (lf 16107552912) (lf 9298059812248247402512) (lf 16107552912) (lf 16107552912)) (node (lf 999917328870719638) (lf 1135039055815114816) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9150697582724241866934) (lf 1044942872669577284) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13892722831) (lf 1080953531236483100) (lf 97863783039012) (lf 13892722831)) (node (lf 3825655861) (lf 9150548916650155622428) (lf 3825655861) (lf 3825655861)) (node (lf 1827023) (lf 14966390820) (lf 1827023) (lf 1827023)) (node (lf 909375) (lf 111059801817100) (lf 909375) (lf 909375))) (node (node (lf 1261056277933719572) (lf 900819991971561526) (lf 7748515314347014651954) (lf 1261056277933719572)) (node (lf 1663171) (lf 1135024762163740712) (lf 1663171) (lf 1663171)) (node (lf 1908841) (lf 122610311200780) (lf 1908841) (lf 1908841)) (node (lf 3473689) (lf 882806691161735224) (lf 3473689) (lf 3473689))) (node (node (lf 6509830161) (lf 1008926174237950042) (lf 1044942872669519940) (lf 6509830161)) (node (lf 6241689613) (lf 8855364995867386429492) (lf 6241689613) (lf 6241689613)) (node (lf 16175194345) (lf 1004403883113906214) (lf 16175194345) (lf 16175194345)) (node (lf 3293511) (lf 882796790993436684) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221568645) (lf 3408255) (lf 7231952420594004721684) (lf 13221568645)) (node (lf 8929061901273685835922) (lf 9298275985030361579536) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133398278219) (lf 8855446071655795523656) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905641238713) (lf 1044943972181205062) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1204243) (lf 117660831105064) (lf 990900775847247908) (lf 1204243)) (node (lf 94300641436780481776877608) (lf 1116988373152940072) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 942115) (lf 111059801989194) (lf 942115) (lf 942115)) (node (lf 9445859000902036996286) (lf 990873291009523732) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 18143888187405) (lf 1008913531397734458) (lf 945853784188928050) (lf 18143888187405)) (node (lf 98531217821735768159698950) (lf 837765192497971246) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136904835899593) (lf 828743701672427540) (lf 136904835899593) (lf 136904835899593)) (node (lf 3195173) (lf 909835985507401798) (lf 3195173) (lf 3195173))) (node (node (lf 88255274414891845003001860) (lf 1135039058432458864) (lf 1044946171204403274) (lf 88255274414891845003001860)) (node (lf 16175079631) (lf 9298239976024551850036) (lf 16175079631) (lf 16175079631)) (node (lf 16443662547) (lf 1098969576328912934) (lf 16443662547) (lf 16443662547)) (node (lf 3424599) (lf 882806686598234124) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13355901063) (lf 107212047908880) (lf 8117477200926966628372) (lf 13355901063)) (node (lf 101716973740181) (lf 7379508363183486566428) (lf 101716973740181) (lf 101716973740181)) (node (lf 9224371956933029675162) (lf 9298167932724164952142) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980598971) (lf 115455096979538) (lf 16980598971) (lf 16980598971))) (node (node (lf 1220629) (lf 900827139535339566) (lf 1098969576328478758) (lf 1220629)) (node (lf 138001260109979) (lf 1116992771199516712) (lf 138001260109979) (lf 138001260109979)) (node (lf 1876069) (lf 14966390892) (lf 1876069) (lf 1876069)) (node (lf 17249018081) (lf 91268592255014) (lf 17249018081) (lf 17249018081))) (node (node (lf 270351) (lf 131954482479168) (lf 882806687940509752) (lf 270351)) (node (lf 12101532535098123534404) (lf 9298086850338686091310) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 8389501035) (lf 122605479493652) (lf 8389501035) (lf 8389501035)) (node (lf 3506479) (lf 1098993766927073362) (lf 3506479) (lf 3506479))) (node (node (lf 100617059360903) (lf 1008885487810969616) (lf 1099005860212736104) (lf 100617059360903)) (node (lf 12470512453668770955282) (lf 1135009369000771642) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 13724936101522781798452) (lf 1004413779524010034) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 3490145) (lf 909835981346619404) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1140957195) (lf 783715955829489692) (lf 945847186716147748) (lf 1140957195)) (node (lf 101717107957911) (lf 1116978477548437532) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709890977949) (lf 9298240000213807661152) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980599029) (lf 120953527591004) (lf 16980599029) (lf 16980599029))) (node (node (lf 12282159251) (lf 107214463828020) (lf 1044926380263669798) (lf 12282159251)) (node (lf 516151) (lf 927851479636181032) (lf 516151) (lf 516151)) (node (lf 7047274567) (lf 105015708942348) (lf 7047274567) (lf 7047274567)) (node (lf 3244301) (lf 115457848393770) (lf 3244301) (lf 3244301))) (node (node (lf 1826971) (lf 1008919579315667022) (lf 1098979471933505592) (lf 1826971)) (node (lf 99740291233317385788735498) (lf 927840484519837748) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943823) (lf 122609640030244) (lf 16040943823) (lf 16040943823)) (node (lf 3350935) (lf 909808493555515404) (lf 3350935) (lf 3350935))) (node (node (lf 10994736881380318601250) (lf 837748699823554576) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 134155184259268) (lf 1080977167783411776) (lf 134155184259268) (lf 134155184259268)) (node (lf 8121147495) (lf 105015709368376) (lf 8121147495) (lf 8121147495)) (node (lf 3375473) (lf 134148203937804) (lf 3375473) (lf 3375473)))))))
set_option maxRecDepth 524288 in
private def p36826 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1372801c1b100e6080a7f7c43918613fae218842b085e31027edcbbd176649bc5e04fd79fd63f6c7eb839320053f6e7f58fef07223f6a7f7c3971fd73fbc7f5839d1fa14a068f9928116de0aec5b9528185460aac5c4527f8d5a1a8c325527d8d8a19e293dc399072a469a93cc1b100ee080a3cac7d50f291c563ea87148f6f13c40d687b70f661ff44148743101a06fc93bc2bd0bb91c5e3bf8716a4eb0e741cf8ea8a4e71334267866aa3eb146c8fa52718d661abc35681e1052e060410a526f8d8a194c2b1846d0cf649b62cb926b905e20c440052698d920c32933c4910da212a2932c4ed0aa206c403992410402498e906873ca4c31d84388525fa4861b5c35f525d863a127c24e8352a4b718e432086bea4b3085403c80a70715495e03b82008ec320a43b05255a4aa13c427691aca4ab42ec27490bca4a7036c1f4427985fe09e28f0c2fb23c1494613e91f4a49f04bc0958388a49b20f43ae524b892212a40a292498fb21c9e4188726a48f1664922d20f0f51490e32d865909b948f62aa858883cf06d40f351f5836a47d291dc55707160e1c013866109b948e60b280b0a46f049422352358ae21662917c571038a083a916c66107ca117a8bfc49103424784254917d8f121f7e3f087dea2eb195c09382d4a2df0c0c33385770d7d45a624c84870965445624d83030cd21afa883c041065943ae29c86428ea7172c06d823a8e93139c0df46ed8a12013419e46e786e6019a05cc0b922f613dc0dec1bd22f902e605c8f268cbf1e3c192464d8cbe1afa324c64d0d4a192225fc6d90d1106f691d915e817348dc8bf84cb0992131c2618df901720074012806f037a12e425d84bf0b5e16c48ba911522de457c854917d220e3f1401992350e7a1b9c3a4875304061bb416790eb047e07bc13981db009a45a41b28351082e105414a52238f321e3a8b7c323246e147c27d46f1873e3f120ded17d215248b428f923709f645fc26f916f1f8a00cc0de90eb0dda1d4c373873d246a490412591148ddb02e48838551035a01bc00e84cb0986080410381e6837b02e47e28033220e154428f923709f606b400e84df0992130c28081ef23d21cf437387e509820c548b48365245d02e691b917f09be132c26484c5037a42a40d692390de2457c01f917d005a02e48238037248649148758501247a1cf43a186e70dda1f9491183170a9e1302922d23722fe06f426584c9215248e4378915f007e00b492180b9208e00dc8be81ad09be131426181e7220e081c2a881c10e7a1d0c37386ed0ea6080403b9223a44645ba921c5af0b6245d406d9114a47f19cc2ef5223a4460e3205cd23722fe06f4854923909961324378915f007e00b406791150b62137c8be80b9247e06ee0d681ba817342a40de84cb098637e46fd81ef21d6079c10880b8a48306b401981c0a47f1d0c37688110bbe19cc1fc9178a473132c26482550496411c88a803d019e00b2378d2390e8a1bc43ca90a900760c4c0de84df0992130c192835506b245a41a783af1f8a0e548b75239a15200ec0d684df038106f60de90a900663f120ded239037a42a23fdc8170ff506f602a90eb035e137c0de523d835e137c85481bd83de06f291cd0a9003e011402b916922fa1cf437387e50ea61d2402a90eb035e13fc18a923722fe137c26584c703de076c13991070aa213042d89115047e0b3c10180731f8948de8be9237247242a427c915f00760c4c0d6917d09be132c26191e903de43ac793805503ce441c1038551064a1e3c3738fc50ea601cc10040b98996132401e802d242a02e4031523989f2457c8be84c909860d541ac91691e4e015c1a783af247148ee1d08fc4a46f1d14378879509f2457c91b9239872645ba91bd0a909f2457c01d831309ea45ec26f84c909860c941aa835922d23c9c1d78057069d488e3db88112446177c3399178a46b13dc8bd81ad09be132c26484c7098637e46fd922723d2070482381ef048201040678f2721d608f411d80550512079c16c802d0142062c0a980f2a46718740838292a46302ec033522f875e0d3a916cfc5073645f2915c5c90cd208f2914c0c301cd489e27882550381489630e81070841488e21e844922ea488618c85af01860f7a389c0e70e861ff4389521f8c6a18ec35f521d81f2180490dc11d0c62209639087e1104901b632e845e80d701b4009806aa4331444141805d03d1485e0799215819a032c0c552138ec220a4406521186360d841d7832d098a0e2a8f8c49f0b0e0eda3a6c1b704ce47c237ac6f50e991e7e3ea879ea41f20f43ff47a590521e923ccc6e70f3148364148752a4171bb43db4005800a00043f9c4ff06751bae37587f28ecb1bb43b2479b8dd61e6a904c31d06c20cb23a5c82b0e95481e27b831b06da0cb2902c5a70a89480e41487488eab205c3aa52018336124425491ff816a47f63ee870b900e1c2a8fdc101020a00b28fcc10301fe00b28fbc08f016547d603081e8861f0bec18751f3856a0abc14f8bcaa3e3033c2e0823aa3df47bc8b0839522e147be1cc839f22b547b6095812f071905560aa91730742456a0aac39b072a45920a7c6ab0d52053c0aa818aa3d70d641ae8f40a3d306b40de51e7836a133c11a81eaa3cb479475680331d21479601880371d25478e8f18ffd073e474a8f1c3a1073a3fe28f0c1a10619) (ReplayFast.packedGroup 6 0x4bd45c482cd056e4b52980c48702b54bfe04280b4a5fb15bc2cc52fb89524be63ef8808a5eb0b3497a9296a5ef1ea438252f595a229a40c78bc117120adc40b87850e9e2b441aa81fb1d9a14ac035821d17794bce05d806aa5e314ac91a52ef8aea083a976c51125154bae05992590b314ba60428149016a1cae385872aa5cf482c3c952e58ca61112971c67b25c31ff43ec52dfa59e4b768fe80b2a4f72f0493d8a68a52f4a5c5c48b971fb62ee496ccbc108e64b6296dc09117414b66364819915a20adc96bd2d106193f6e0d28fdaa5ab121c855529797124a5c5cb52d3861e4b463c492b38fbe12a2952c75b0e714a5e5348bc1252e49ec5dc52978d92064c56882b7061a1e243ef847709514a563f487d6a5230144029818a8e6f1bbc39b4fdb89660ee41e2847f1fb547fe8ff92cea50f05b43f5527b87720f141e38ba1177a27e4048856f010a158c362819124d302c42cb92598e1e202a92bc01d00c5492e27792bea47f1fbc260523b8ca6201a91bc0910165489e23b84a6a43b20142cb4fdb97422ef42b78fdaa2ff036c2e5823ca1d719e4274867a8cbf13bc32f4adf863e4a52421c1b125211bd60d786f48f6f09443db4841832a492a41fc31f24b120f6218921c907706d494b483189d248fa417c2fb22fd20ae24c92b290530e6c93d482186024a1a40cd2a515bd205e17d92689023154c92b4807892648da3f9c3150fe51f8601b92268e9306b43a447d5863e48ea3e8c60f21d506e60d681b8841b0c0410641ff836207fa101c1b1040508160d88204840306c4100437f862e0dfa3c6c19d23ed12a624884a8866f0c5419b433d862a0cf213dc2ff04f5076e0d781da83af06bc0eb41d9835e07620eec1af03b9083e180820e837f06b40df41fd836207f20e0c1ad038108be0d9822e845706cc115430d85f60c32185c2fb06150c2617d830887bb0c641ee4339862a0ce219dc31506750cfe18a833e87b30c641ec43db86320f6a221c4930885111e24984468757125c1d5444189261102398c78d0e611e2e3c6878a8e471e34391470f8f1a1c3a0b6c7e102d9013e3f0804e8e5b1f8439647af8fc21eba3bfc7e10fa11c363f0870c8e431f8439040118efe00423a3c77f0e8d1c0e3bf87028ed31dfc3b446ef8faa1bba3e4c7d50f911c063ea87008f731f543dc46f3900e1bca402c80710091eb640387ac8edb20843b647bf90421efa3d1c8210f451ff6418882e8f9b20c43e647a790621e9a3bdc8310ef51dae418876a8fd320f43f446f9907a1be23e5c83d0f951ef641e87bc8f5320f43d44779907a1de2305c7fd0c151fbe3fe88108f8f1ff43e347778ffa1dda37fc8170dfd1f1641587c48e7720a439d46e590521b923d9c8290f651a8642086a08fdb20fc35047eb90861a823f4c83b0d41182e40c860a89831fac26047e78fd213023f2c7e709811cee3f284c08e731fbc26047378fda13020b6c73902d91cd639b816c8e631cec0b646fb8e6a05b237cc73102d9013e37d804e8def1bdc02746f38df2013a008c6f300211bbe37780108dd31ba400846e58dca004216ac2fd05a90b5e17e82d6888b124c2224411892a1042209c49508250eb624b83ac87bf0c641ef44a78922129a251c4910945129624884a4a56b068495a406d893601b2945c1b52515494628d9250a59f067c93352cd8daa478293cc55324f1493e18f924ea4a7172c92952cb89da49028b4c1a522d148ae0db922aa2eb0bf48ba46ed862a1bb2883c31b220d48b624d922c842b0c1c10a43b7893e0eda196c31b0659116e24d845a871f0c7c1c74389863e0e221c3c31f070d0a461828290852b0c1414a4297860a0a5a170c30305c107a60da81e883cb06d40f241eb836a07aa11bc1b7046d08ee0db823a87d30c841f441e3836a078a1a8c31d06a1109624e8424884712742114421893a1082147c305051d0a4e1828292847f06dc11f4239836e08e211ec1b704790d4e18e8352869f0c741a7434b863a0d2a1a6c31d06990e2e18f838a871b0c7c1c6441d893a107220fc49d083d12ce24c84b288c7126c231445f8936117a22ec49b08b9118624d8460a3db0c7c8f652b7863a4ada912c49d24491d4e0db8752a4670c149195219836a4862930c0c1045a498407352c982324b1e3ed871d90421c72399c73302d94b1601c8324a587133c2fc474f90421d3a3b8c8210ee1484e909822ca58300e495fc5dd064a1e5440952bd8e2a204a95dc5190a22191295cc05500c20dd295bc0610a360d4a052c0a5014200b2192c31306494ad624886d5094d4ace24284b2a5634ac415b82a315ad4ac65e182a715dd4abe0c992ad8246051a955c1950fc6051c397c78d0e5d4a4e0d092928957124425552a98af215dc26e52a78fb6207e410881ea54b0af415d82ab15a94a8e2888542a543015494fc03d00c53fc61c983a11fe14a7635286ad0d114a6e190831b08094a6624e86190686108a94bc49d23ea4a2c30c8422a52b0dd41d78352a527124436a84a722fa0c3a948c55100e6130410087ef0eb71dfc3ad4adfa5220adc1518adea5232bec1538bcaa51f006c0118062a51b007c031528b80aa07a2944c5190a2a1afa116c1b30459483e0da851103c91d76907875ca50f023c10746f58a0e16d413b84c103b61bd43f752858d86175433c528389ca14d2937c5850b02)) (q (ReplayFast.packedGroup 6 0x4a0e1ae9282a803066c08c871d0fb612aa9ffc1370cd2117a9fec6d70bd6191a9d3c6c7274d4fee36f8646a7f3121c9fbc6df26054fd697f830ca7e7048c32a82d4a7e3186c14b53ef8d8e11a425453ed833e12aa07ec60901fa09ea9f5c0f90c0210425c4c47917114fa62798324a5c34b8433e53e78fb61f7440f880527cb18c434c859098e710dc2158c72a7c715bc2cb53e18c060aac31551c78556471a9efc2ab01ee180c13d53dda7ba461c31391dea7bb188c31491889fdf3fac7f78c6aa7ab10d49ea53db8a4e2cca97ec52925f910960838424a677066c99d53d98ca62b429ebc19b02394f56215843718694f4e300862ca38f03dc9e751939fae20a48c983a1238d035606c80d503154f461f3848ca38347047fe839523412a9e239847508ce2a9a8f1c3e1083946768f1919ca79f1b340cd843726752f8e32a865317c54f360cc86c9055e0c329b9c303025a062a8f3d1e726e50b5e16b93cb8ef61e0a989c1a126254d2e32b8b72a43b11e42b186c5032a4d2c90e8ad0a6a30644362808526a115262a484c30a9527e60c8870d0e5a27e29e4c08503224d2c9e3d1fd01614dbe9b780b0a78b067c24880b30e0a1c2c37c87dd021a12aa9e1c19101ca4d9c08f53c187c210829dfc0e5031e051a9dec19526954eee329867a8e4304743908774a7334e640a353b988e611e455553b7847a48ac2e5845ea76b0eac9d9c7ad0fb94ec609480e902b54ebe07c816ca75b088c8ba53ab819e08da9d4c10708454e9e25393a5a5c219e2568c6c715a14e8e190831f08b94e8600f80f28df71bec08e539f8e621ec29ced2f701654e6e5348148a7331cb43be4b89824619545c481488df71c7437d521d8fba1a5490e53378ade4cda9cbc6eb0fc94e561f09224a7271bbc3ac53918dd61e429c7d29100c54e3697084a6a7171c743c2830ca7131b6c97a53878f9a1f629c2c19701654e0e187938182924dfe3968788a6fb02440585331a6620c929a8c56326a14dee32b8806a45f15c4917875d0b2d04ae094812b00594de607b811ca6ef16a48b45375865e0eda9b9c28904754dc60c5828904294dbe3858734a6db070c14a5245a48a0eaa9b5c7cd0f554da63d487ff0b2d4d9e99a80b2a6cb12ac963811ea6c70de49b0c7a907554d7e30a86bea6bb0de49adc575075517162e286be841b15d410653598a6a4d5e375873ea6ab47b41db53538f121f7c255482b8db620aa9a8c08f0ae249a29a7c12302914d3604780b0a69711dc9a4c6c7095147de3ee870b23ed4d1e091865505ad182e30584c0a68b1b249a1c30f268319ec99fc7fd0f054cf60d092d2a67712ac963811ca6731b4497192cea66f0ddc1d54bb98da62ee299ac71d0e114cce0b28bc0a6631d1c3cb532fa3fa12aa996d24d0e094cae32b932786f2111a98cc30d25aa0472988c09907592e5e0c98b96a61f19a423152d987c2118a94bc56f261d48e60478bc1861e4bfc0584bb9a5b62ece98385969757158c3628479024a194c1bc867b2632111a5c4c67b14d31cbc41c459b97120bd42cd8bb9262229a2395c1490e5602c25d0c5e70d112e262cd8bb925b22e225cbc47725a52dce0938446967701540f34ad1a5c612a24fcd2390291166e2cd86e1252e2f045c48ad10dc212641e583c5077e27e45cb8ba1033a024405987050e1649343d4878706120c3c15081ed0d1e2dcc41083ab075a0c1459d8379066215f45d98bab0cba187435f4bc1a64e2f02994c51103cd4c9e2cd83cb077e27e45d0809117124c56364819d26294c9607c811ca6471b241875321825e118298fc56f07554c7628d8350a63704942388bbd8ca6111a2cdc59b177a2ee498d86e2977b166c3608bbd15a21b6c5e08b890ac64c744fc819d061e1e1c40285950b2e14ac2b78b9707722e8298ecad1177a166c36d8b891782158c1e38b970a561654405878b033249ea98cc77f106d3f6e09b866908c12dee39187d28b374a5c7ed931d26322b445de8b970a562e240c986d325b61e243c087870e1a1de44028595246a166459d869505d62dec09182d724ca085c05a89f88b2b166c3478594a63b2b445de8fdb172e14ac5e086c50ac6166c40487df263a2ee423984a903422e2298ecfdb172e2b445de852b1782158c362859b10021ff4405878b263a29a40d286c505d22dec32a867b08ca12ca98ecbbd17124b6e0c9927a9fb72ef47ed8bb925b62f0498dd3192623065423a9310a5b71b442b1847325b6066c25452db8fb21f743fe8805262d3f6e5de8fdb25b64c6617a8a68a5b74bd44fc8191010a4b6c3858787171249ee369830e9fb73f6c93d53178cf61a542cb5315861e02cc97fc70d0f114a5e94b82f525fd4c4e36a830ea6232e24969c6d525a54c3e04883aaa61b1c2c0595309900a16628f0c6d523c14bfe97f8bb914d211d49848ad117120b3415b90aaa6134bfc5dc8ad108ca4c22924c149249212a2984cb890daa0adc41752db87724b6c05853078f16202a97fca6915a24c2498689f9031e2e2498387890e1a4bfa986c4652617069c259471b8e4e1c6a984d29715a22e2416682b7090a42aa983c2b706114bd60d3882aa52f2f0494b92f508e62ee2982d2f909554bd694b846525ea4c0e0d284b2a5ab1c843c45297a52e2f0456892d517721b1c0cd8435094e1f8c3c58b8923c30adc8f052d595a2) (q (ReplayFast.packedGroup 6 0x197422d548989ce07048f48249049e07bc78e8f2f1de609f4a4484cf03d152562ec94938ac614baa48c6230a5d4d5e9ab91e880e30c6406380710dc9523e12e823d059e50e4758548d859e50e4764548b84fa07a2a44c241049e08ec13e8f2ea90b521419b54878fe65216a2083da884b18742125483898a130c1d7834f290300741c5547f80663a6aa3ad47503811d2e3a5873ea8fb10e4555547b89e600ec0e0547989e216c40df9477845a51d63b0873ca8e7064c9c15471819216e41ef546d9b6e1faaa30c78b104d384e3c5830c99df1b3c18647118dca1c425bdccef04422dec27984f1196e38a413082671bda350c0898e129a571d1c3f04d11899e131c2a34ce9864a4b9c1ee4b7ba8c233a45bd81131a2d2dee681946116f633a4650803b288e06bc6888cff28e234ac12a946d0fc151c618183050b82098411c546d8b5e030c39e87450e861ecc38a87ef07ba48a42ee85df031e1b0c41e546186060c1413193aaa4d3158c9344b7b99420c0c18281ef1a0600ec5bd874d28c24eac2d5824104be1d243a187ef1a5633fc31285dc96f733a4681803b0626328428081ef288e06bca3687490e7a1d143a187150f2a1fbca38832506ba39743d980c30b5e48a439d83dd07be17742ef818f01f20dec329846f100e18945bd811ca8e300ec65081ef0e921d143ca8303060a34ac2e08325047e32341aa946f802e007c918546d86060c14120825504721704695546b89fe14ca652c305059532866508d35194951a601d8c9aa8cf01cc6e254658fe638763cc878f064936be2a992a524f1020604086e4994b36bc6528e1d09ce13946b74e1d9c3a13cc6c54ca59b5e329465047c18f5a1f02a30c303060a033c11f482581f24f4c4128118a83717c4322540fa8362b02742c62125020b1c6f64d998c9617e2690c4d50bf1336e9ab853099a3157c39d4cbd80764cc40df4ca586060c141838ca5197a334400f823f099e0792668c305060e078a65ec305060e078c02a8ca6996f0c0c1828e29287a375a652cca51c3a32c674283a11a413296652940f19613296652940f19b5329665b8551194932de1c98cbd196e16e46684cbda81e32f2668c305060e078c0f2940f003a1334661838d08920e746684cb787260c4ca3081b30fca1e6c6cc8305060e078c0f2940f008a00742668cb7197a0e2c1ac946387521fcaa30cd99060a0c1c27e84ff03d6015465b4ca5a81e3292a2fc03b28bb4cc48f44daf994236bc1838305098607929cbd3970a69516e9ab8532a8b3154439d545784820b0aa2ac4cd071536be65086ab060a1ae46d7832d281e0db46d9864b103232aaa29c43718c1513620580c30b5e0f726d2c4e3049a3692a25c33d07ba5106905879ca6b3139c9ac8748a85710ac63b54118daa119c4174dbd886210dc5154db9945e10ac51c4db38d560c1435c8db29b6f125c04c816c8dd31e6c3744db385960b0c2f886429b5f0c14183801303c536962d894509b431ee43a24d99860a0c1c28d806103d534d61828307241d33d62a08642994332846d08d991a6a33d46db8d6389ee0db48834cf59ac6139c67a87430fde32846d08d991a6a504412083fd1b7a36bca20945099eb358c67a941104824b2c6dc4ca19942514c6d94ca19b3234d46b1941104820fe46d084f3007607043a28795194236946b1803b09e636bc6d4c357064932866d4942b1b6e143c1b38ca0a877169c1e64ca183061ae4210835100ae3282a15cd991a6a358ca0882411b5e50eca13c4e700760d7499881c09b5336641f78d349b3b13fc19b4d999b52513439e87610e861fbca0882411ac600dc3a2871501ce509c6cc944b1b793666a15819328220904a2085df0bba1b2415d830d1b3a1e1412e87711b324f7c116544d9ac600dca088241289a0702a29c39d1b71513e27c9449807e0dbc196542ba822513ca1594491b79514631185dca85751046b1942b1b6e139ca088241289e00dc0e087430fde51442ee544fa82234d4134944ea8a3188c6d7544fa82209bc6b1942b1b6e36740f986ab0d7236f4322862515f551362768db8a8975044a24c26b1b3a044c6d754418b6251046cc4da9818603046d494471b3150ae650942b19e9511e1818305288b036c2e5823ea85736e41d0942aa88700fc196544186060c142d585af047e036c6d4543f860e507293bc5b101820a9c1168761101a49daa1ec5c1047150ee1fc8da0a873154480146ff8dfe1d02a1bc6230b3550d635586b90c9550ce01d93e8a85b143c1a854178b7203241ee5413a86206faa08c305282e50b46cc941116de2b0415b9412a85b358ca0b86ab060a1ae4a168dbd04962dbc56094191b3a0ae4323859aa8631774a17c7ef0e8550b667a8db907420e8c6d083f71b65509e65094271b6e358c279942b9b4250a601f9206a84f139c6b15417860a0b0ca0b54258b621772a11c4f10b6250862ee88150e8e0702a0fc307017650762d3821ea82f505c6ce941b854e0a8c5615419860a0b0aa0bcd63282236641828243282550562f582f6a8270b0c6ce541186060c1411c93ab0b8234d46de82551ac5503e182830700aa078a9f5c43127d5503617e86550fd1502e3698bc1833a2f022e2c5c90b89502632a867aa80f02140c88148a80b1a9421152b3a5661faa9adc09926b5500e90584c0a76b067c04893b50955) (ReplayFast.packedGroup 6 0x10e42b18085187e0f0c50c45739b7a36e20e6c0c7021a15cc0e685a504aa13c42d7803f002a4b2c39e87450e861ecc3f783df0bba10f42a5838d07363d322d2c02f0ae6043427881cd04aa06b42d7803f06321f8439e87450e861ecc38a87ef07be0f7491485df0bba124c07c813f027a050436186530a96180433d8833106e1efc3bf8413088e01d43778047199205b22a5c7b908620f720ecc04d03b107362b9810d09e216bc194803f008200bc00981cd19c2070439e87430f661fbc1ee85dd08123af420586231d7250b476041cd821a13c42d7803f008200bc0e68eb504a207043a187ef0a9617720e6c015008200fc0638573021a13c42d78329065600bc00c801700260c6c0e691e90e7a48343d983dd08123af42058eb906a2133c2d241cd9932325435084dd0b92522c0e68eae8d4313c42d78319099e1a841c68ebb04ba13f426781ad047a0b3c6d78eb08d4316bc21e83df0f761d6c2d24573821a13c40d680c70b5e0ca4195803f008200bc00b801500260c6406480c31d6615cc39e81c123d209041288eb50d420e2c1c6922b1d861bdc26784fd291e1d543f385511d611bde64c8c950dee3b040f7948b1d5d1bde2a285470af6496a350cebb07363b0a302c511291515ce00a8041007e031c06180c91d66043400b920d0f6615cc1288eb51d86523c2678605071a0e6c75d46058b5e0ca401f8041002610f41ec840906a23ae42058ebc8ae716bc278802f008200fc06181c10e861fbc2ee85730a963ad22b9c017008200fc06180c91d6648342b985a5a91e3b0a2b9c03f008216bc278802f03821d0c3f785dd06520cac26786210b4a3af22a5c6271d79031e08685af06520cac01f8041005e005c2a684cd09aa031c06480c31d663ab4278854b0e7a1d0c90687ef1d7a15cc2ee86210b4b188c2a38ec08ae7090411e82cf20063ac22a5c4f11932325426a84cd03820904128823d04763ad416d827d1d5e47a40e6c1ef1d82151c2a2859f24b5031e08680c709aa15342d78329007e0104017801700260c642a58ead1d7606b427880750ae61cf40e0824119c2094411e823b1d6a0b3c13e8eb11d5e400c8f48daf0eb207343774573899a153418c87b30e761b941ee8409066a52622a5c10d099a16bc194832b007e152c12685730b4a1ecc4068ed51b4a3b6430284e91db5181626685dd0c42151a2b9c10d09e2152c12681b30a9a16bc01783190fc21cf43a287430ec21ecc39d87150fde08b41ee92290bbe177415586a1027e1b0c27f883c8a9700fc2a585730c0a34ac30284f104aa00fc2a58573018e15342d7802f06321eec40a873907ba177435083350fc21cf437280751ea51a861948013099a10241a8803f08623d02302c03f0a963b6a2d2c329007e004c1ee85a51da915ce0d68eda8a9700fc2a58573035a3b222b9c4e90a9a16bc18c86050ae61cea302c54b007e1cf43f08ec88ae7152c01780c7099a16bc194803f00260c643d983dd08120d442b986e5066a0e6c79f457380ea3bf22a5c02f09d215342d783190362152c07dc0fb0e75152e03981b1005e13a426a854d0b5e0ca401f801700261cf43f0854b1d9503ee03981b1241a400c07d8200818f13542a685af065200fc020802f002e004c35080c71d5a3b6c76480c309d206c4039854ba6f6400c167823d04ba3b3401f80411d5a044c76a40fb86321ecc37283df07ba03ec04a81d3066a45d43bd86f6818f1a841108013002e00bc020803f06560ca42a5854d0b5e0c640d684f10c0a070406180c70e7a1d0c64b8c931d863ac4906873b0fde499480185df0bba15cc32a86c30bfe1fb43bd82d48d4300fc02087690c0a03240618eb28c0b13c40098017005e010401f832b0652152c2d781c10e861fbc2ee85df0d8606b42a683190e7a1cec3d984cd07be0f7424984090ca60d4478386051df6102c78046058c0a06b403992650dca0c042b980fb012a074c19a86f30d413c1e7838f4700e60cd437247698026005c0178041007e0cac194854b099a15342d783191d5a3b6c7648ecb018613a40d8807326f608041038ed50b4a0f743dd920b0ed20044260822d03a609cc0f58ec68b4b102420585a4a6f713342a683190eb21d543dc86ef0fce0f7420483350b49152e2a58ce199c2092c1268eac99c33acc12a8eca8a97090426a84cd0b5e0c6411e823b059e0c0c2a58ead1db63b240618253036201cca1c8ecd0eb209f43dc86ef1d8e0f7402684090b4b0d44768454b8aae1554266854d035a0954278825119323b0c7588eb5287209f43aa8eaf0fce1404a508ec0821b0ca4195803f008200bc00b801500263b1476e8ce719c6528c7aa8f73021a1cf49659489048209241278f711e3a3cbc2a585a5099a15542ab94a08b4b338c673838b071a15ec915925b0a8e133c286823d0b4a4452086c03f00823b140618edd1ee6528c7aa8017002a48343d9810d0482092478e8ce1071a10f41ef85ab2935338626a949a821b1ecc906803f005e010476280c31dba3dcca5181ad19c2339418c8713027e04f40a08f67021a3c24039943924ca1b9404a816d0e621df43e9949f26f60f7aa51c03f07363dcaa50d25b0a8d527e2db85b905a9152e2a2854b099e142c11e82db24b5526e11e82cf29355276287834ea93750e478447138e264b2aa4cc3511d711d9e3dc8766a92f)))) (q (q (ReplayFast.packedGroup 6 0x522a95ac50109fe34ae28f94ce896b13fc2808e4d1c8e188c25a84b9093a126c28f832124a620cc676948d07e64ad2419c4ff0a0239347238623096a12e42ee880d0ec213f4a6492c11a560d946d38ddd2516030441952c18c4612d425c835d2581393627f8501096a12e427e849d0936509c719832124a60fd41f885bf1c9a34ac1f4803906ba02fc00f832524ba1e3c6d38cbb1bba1d84a695427a99a13fc28084b5097213f428f9427291a516c061803729920d946d3928b04e609f46ee94750459534e419928aa84f34aca13948ca9a3037ca6754cd8a0213fc28f94cd299f372441852b59a5600ec95a54cd8a0213fca6394cb822652fa6cdcddd256e366a719c49d093e36b495b8e32a993127424f8cbb256e328aa63c49d093e37cc95b8d9e9063127424f8830a98b07bc651548d893a127ca4654c1893a127c3f354bb8932127464ac4371929516e1fe8ced9b9233b2a2cc35b06b2385a8ffc19f23fd49060d884e128b137a6157938b0231372621f8d331b9210fc6f483a31b1137a61fc83a11ae5156e2ad852e9b9310fc6c84d3b8b5e177221fc43f19b234ec6e48d5f248237a4a538e66a483127424f850109fe52ea6f4d24109ce06b424d849f1bd215341c3524180e600cc273849b093e1bf439e91e9248207bc1208cdf1b7600f495080ab010e04ec1c49391804a03ca6f4c319241a1cec80185b90b5e0b3c6f48e891d1d372621f8cd91b92393401984e70932126c24f8389070e0074266945b0b16087410c83cf03ce0d5469c81ef2721516e24c849f07a602ec64c4dc99a7610fc66c849b093e529c1c48387003a1334262925d07460e846e483f91ba3512466a4dc98066139c0d68e071a56384418a8dc90e7a47a40f794c09b931544906873b287216e42d782cf1bb63a247164d3b9a7637441d183a11b9e0fe46e4541380aa36ba9c8d45b23d1388606780f29a9f4e44192443f887e353ca09839b1c41530e1b28d76a98332d475c8da2a82753047108d7b07f60fbc7258cd909c2504c35486b704d2190c16654139cb616bc66c8df503e618941289412a98300cc01a83f91ae5388672b83f91c4152e6128859aa96b02ec1e7548d8a0213fca25cd65256e35da95ac35d257d394e0d086d5061a45f495a4d4f887e353c729944b072a351aa25ccd90d521adc1fb8d611ab2190c31183eb296a102c6a94e539a96394c6a383651931394e1ca8d4e887f10fca464e4d893a127c28084ff1a724adc6a54cc1951a11ac620443fa896394c21f839919b2396ca5c8cc10c463932a5cc6a90d6e190a660ccd91c9a0fcc72594b929820d6c66083651c5d530624c849d188210ac61a54b98932127424d83611c5e102c632846718d54e7e9cf83aaa8571ebc1d5532f8122067c99780b29a57127424f850109fe368c95b8e06887f512c7298cd90d52127435b849f0c8653047058e2d1c2e188ca618da3285610fca5c8e1106aa0d6c6958e07099e0d2aa15d42b1c2d52e628081af0c46138c18b843f1c2234aca5c85ab0fca1bac29a81ef1ae5530e7168e170c46138c18b849d0936127c95b8e0709fe50ac21f8e110642494c6958ddb297216ac0d9873b101a17741258d72a857126424e849b28563192a60c39f289552fe24e849f1b624adc71c54bd80aa01a2a5dcdbb256e390a723c49d093e370495b8e46a973126424e849f06fa314662e842b18a134ae24e849b1a5552de067823ca897394c66c849d0936394474184e3289652dc70d94b91cc60c849298de71cde16c41ae8623257e092c6c454b99ca2394ca5b83d707fd52de66c8e830d521adc1f98e630c8639bc31194b5081638f41b28cd4a96b127424d849f18ca0de4628544ba96a000400180351c3633541f983651cc639bc71e85af08160d6ca2554b5893a127c28084ff1b6a4adc71e54b3a5f2165a729ce53291b356c1cc8d4ea483139c9204e5387fa394c1fe83a30742386a744c5c1019e099c11e4e539cae38861ca8e269a4b4b9ca38433b809a142419d4cd999b252347104cd99a4a3364729839b1d11336624d849f070e1314a248cd8a96310dc62854af83361b3425394ada54e18c2964c0f9033610ac36392c9094d52ae15e883ca953015c92e4365893a127c02b83650699529e24e849b093e0e241c38025294b13541f454a38b8208f2a50c49d0936324aa4fc5eb05994af695e85de9b3317046cc420d81320832a4dc19529334e0c254548f818616bc39b548d9a4a0e847445489a6120c329c1d2f90b314dee369830aa6134c243c35343902e4cce99f8678885b10b42198b18a63b004c261832c9e0f188424c849d086e3fba75cc0551b7b00f46d7c0bb00c534ae06883e8999309f41614c9588622e9a649c32124a520ce139822c9063342c95b8cf88fcf015c1a644898db61224981476988f202140c886c526664e0a39cc4b506491bde36486532685193612691748b4b018498e41cd8dba192a086c6d90c99031e0e6803f00823ab408680c70b4a090406185af002a0f5c20186f71da60e3421e848309020f7c3dd875b05ee523476d46f7807e0e6c76d45a5807e010475680c30b5e005476d85a50f720f7c21e838d0d41169601f8edb09d2010475685af065200bc00a8813106217742ef8ed71daa1694350c39b1da5169606185af07160e3421e847b07be1eec38b9229086e) (ReplayFast.packedGroup 6 0x53b60cc94ec88270cc420954ed886e53aaa6ec0cf0475208ea6e8822a9d71b549a9d353259953a62428688a9cf18948ec54e5890e0f4aa71c0d507d152b6a5684aaa18b431485b8397216543161c9839d21890dae1b58057293953861b9806a9007180c2c88631103e200aa6fc7dd29bb20142c854dba9b642cc1cd8f8ca9b70e841c98f8e8e231c4407351cf803a01928d6d1ad239e0e5480454d989fe210aa6bc057069d53560608dbaa9a7206c316465f8626197a389c0330e2549de1299276904b10c4412536583364d92a2dc43528b551e61259478a7b311a49ec51e780ba479a9bcc19726f148e60ce9238907f0c1c41f54d1806647a2674c4e519d1372e1268dca821b0c0c08654cf84da50626dbc3011b6d4d7604c935ca657049c995534d833a4d32969c19f25a551fe01d947ea647064c9914811836220423f0c1ad0fc1533603985510401532e224838ca75318749d454c78a16143435f548b8906522aa5fc60304f1523625493b30759522e1f09474a5c31b442b192e1277951d6097845ea8bb093c1298edca8b70a9c9eb54518a5a149c464544f80be0d32a25c17902e2056aa13c513069d504e02d818aa8070b040f252c5a58a092c124905ca58b40bc12a91329bfb32840f781ed1bf94b062e2823ca57f127c04f818aa56b066408c52b3932e10ac4d9528384460962931c57f09b920be36a882ea4a702442b783aca42701ec228838c9fd71a9c35786889e0f1b5c3214e4d88ce4b3a719c5f10c9137460ca81469b83064c9a74dbb8b6208b26d8c255049a35a2674c359258904460888ce91a360fdc73783a31ced33a60888ce91b2f13e41fb8dd099d310fc0888499093a05dc0bf849b08ca33a420583fd02b634ac23a846f18c134ae24c849d09362a642338a9a99d304441f884f92892331a088c51f0222372468d8d970a3e044467683f51b9234ac272843f28b233f468a8cf30b720324205803b19d136b63d983dc9b37102ca0b4d978a3e0444676843f28b237246958c350e9a09f468d84e5096a33cc680803b03e618a46a79282990b098411d45b7849236122d9c5bf07d1044661a85b3093a126c08885bf07d2005ca0941119a5610fca2c84e500720c943c886eb022216dc25a852f0a66188415e8cc11bf516de2c585b70b6504462d98d2b087e51642728039064a1e4437584b5022210c4297858b0b6f126424f8d96822316dc0898c350b660154695843f28b2139401c83250f261f1c3c78799096a126424e849b093e0cdc0888c61186210ec3108c8518d20f240318379002a0e246608df4990b126424e852916310446a2c84e500720c943c886eb02221e3c3cc84b5066e0cf40238009086e14bc2b786d109521f5c3d483ab0f660de41ed83951a2916de06f8465080116ce695843f28b2139401c83250f2e1c5c06f832f0a3e0dd42d984650802333c24d85bf093a0fa405f832124a612640898cad1952327c12480e71b5a09ac5c745b38b660fb466a45b3887e0cbc28f83751a5651642728039064a1e44375878f0f661e6424c849d199e331c20580c31862066c25a848f086e10ac2978cc7190a0cdc1ee856f0da216cc2db92b29a5732d424e849b1a5638442df83e9002e504c61a4d2b9b36037c70b843f093212741eb840b1ae634ac08981111be209ac5d3840108ca4b4c5c04d9b8a3e37246834cf98b8217e2660c26b059930d66d8851f1982366c6d18c351b9233e26cdcd9b09ca10fc1ad83250f221bac660843f06b612d424c849f1e0e14bc2c583cc9b5b10ac7f580e50be22e4a6cdc03b1ac9365e05d83d2998310fc18a84b50a3e365c0d88cf91b9233046dd84e10aa2366c1fb83eb1b8236b4061840b0b5e38bea0183dc9b3736ec67c83a11b4533066da8cc11b460e7c67c4cc186de328a61ac43f06b6037c3548499093a05dc0bf86b70936147c61a8db519f2056c0a08a8515122a1c214846919822a3c2f58642986b10fc1ad86a9093a1adc28f83f70c86366c61a83eb081636b26e5c0c10b62484c6d24da7835a1f8493188109b3737043118db09a571aa435b851f0482095412782491a5637047018deb04fa190c1634d2b8492093c120944f1b4637c46648dda90671e7c3a244d1893a127ca25443fa992126c24f843f099a133c26888151b4e01546bb81ad09ce20c41aa836f1c0e00ec69583250f1e1e5c9068747106607cca63826b038209246cd827d03c608ec10380251b960e3c4088e2e906720546bb883106de381c01d835509ce5172418c0bb0932127c1e7481586d25302268c43f09a2127424f851f1c8e138c4188815256e0d94a6094bf1b460d5431194d11c8e20c424e849b19da101401c9253257e09346cd4831893a126c2d785b11c66494c6cd48158a3e533c7238d7704aa138ca5f9451102a1d1c0d687e11a5510fea548d77106220cc6cd8e4d298e147ca65843e906752a46d38055030a1adc1108833052607a2419d4a91b4e4a2c59d8d771a5600dc12484e7040e369c4188dcb00e6070439e920d0ec2080425d8832896b147c27e850109fe5324a5484b5299d3936a549426896b140427f94c9096a13f46d3948d0492093c6cd92c1298d366e24e849f1b3512d627f8501096a52fa419c27304fa3774060822c896b3934a6684ff0a0213f425a92b501be20cc20294c906ca509e6d392c180aa)) (q (ReplayFast.packedGroup 6 0x579460c52fb8da24bec2cb561d95de0aec5845547886e551ab05d60b2b59537e36894df0951586e577882f1609586613082969de33b6c79681ed1de1585e7b18eeb03de3b52780d2651e01585678292651d4d584e7b78edb03de3bc2b08d60b24f5583e0d08195148d583674e83591d4d582e98395e2ac133bb476b81ef1ed11cde0268736a8f73a540f78ea6a66351ec279803b2661264e4c9842b1355581e3f78756ac0b139c8ef4eef9dc23b6476381f11d993b8677081f303da3bba770cee11e55580e27584e521ad580627384ed09e646a2affc51503cd3b860f78ee0abfb07bc9ac55fb8b5e16c478955f98b62177a76fcf0503de3b7aafbc5af0bbd52662959308885b1b44a4c4427885a109aafacb09086e2c12af9c43508722caaaf8c0392495176e2d785daabdf13ac92a5595833256529c1c6d127054c26369930925b54ece9d9935aabdb048ca3955eb83320aecad6559583365652ae6c6cf2b9a0c32ad8c5270b31247648e95b0abd304942358dd0abcf24944bf889d127e2684301846f0fd957962188c06923b0aec48e55e38da6165a97cd2f90b29578621b843917e145f60d086d5095645f498945ed8bda1912aefc4371511577606d8404abb7194c0928471088957663d387d8abaf4f0424655a78266569aaeac1232ba71194a03524988e612a28e1c55507620e1a8cbc4810d11464e0cf92489faf3ffc1cd91c290533f5c8c9882907460e7c8cb55d1aa3a4caaa15d42b0f11492604284752491573e21c91eaab9b5184317537988724de2ae5d17f0849076e02681daa44f1b0c21b9226a50f180494355c98ac65022ae3c17109654c8623f9320ab671b3cad955c58122023c5ad414b81ca052a9e9c5d50d860674158881728c24f4aae1c199031e2722ae0c1a1095556fe3fe8674a5af1b5496b53c7a78e12a2a56c6cd0c0210a4a5655bd88fa1a22addd5bb055e0ad450755bb8b360aec4f5552b809a54aaadcd17f24492d8e2158b6296c310dc2188b6081a303441ff55b7a2fe3a242004ba18d5e1a9c5d055b586b251aaad9c6c3183518ce0198632ab63258c151892ca71b11dc9c6506fa0de434c124914eab5f461c7e483a122c556b6369830cab5710dc21c896eab5325cc21a89b28b13134c26b8588aa2f545c21b843118d141661ca9058ab4f0f9c23155a58ac62b42ad1d01b049a427aad0c5c10475567e36686cf182d5676125903aaa0f1b3ca83559b97322e4c2348b90ab334ea47f755938a260d2a9eac4c32b253fbe9ea8feeab2f55f440b5595831e29eaac3c5c12b0d052eabc937f0295564e2628588ab2317cc7f5558f832655e49bf8142ab1b15541c5558b8026005405444279656109c58e558986420c6c1ff5587aab210128eac62523a956160db8955218a24caac1c2bb086e11d47295575857655d25f0c65317c1210623a8840aabf120caaf491d85562472ac0c2ab10b155fe35386b519e955f63d78788a9df144ca77557b8a161512abcc193061955de26784d50b1155d607c84390d9e4c623f6c4972656195c3f65573855e166aab8c39926b555bea068780aadb0a4c148810303cd55a6ab4829687c70f8c21048238d9617542b188230c5555ae0bc806caad305e4170556787ae4faaab2c3410839558e0da81b705215466953862e8233063c25387db0fb21c743939519023120b6a068655105a19e23f6c7cd0fd94e669f981232731498e2c19262aac31e143b68258a58f4b1c08b555f87ca51d29f0c81d27c1557635786b507c617a42e6555b86420c7420e5559836e0c842e584dcaaaf093484c468d80be0a5a093c657024e1112319c4ed23d118be319868d0c5d55561f1841ca5a3068436a847325a20ab440b44a38d8e128a96bc1a125ad128e23984a2aaa70e8c7ea5551a7664d72aa7d32b26d74dac9ae545b81ee516a534c653024a19e45348146a71b4e34a0454ed857653b2aa6c107052d552e35386b50c85209641289daa5574aac25455498d9a2cbaaa3c42b1639542608f95089007149c401554582de117a993c125264d540ea818c3f087231f2aa1c4771ca555062428406aa6f066ca9b52d788ea4b5a40ec7fd103954fe36884aaa58b1b4425150c1a58a4302a9ed23f0bbd54ee5d58b90aa7310d421b8bf4aa6f1b44a6f84aaaa6b0c9ca99c5f709f554c606b818aaa5f05547e58fbf07263f0aa96c66f0fd13d467b78f5107363a9aa95c509067d54a6083829480cb007c0325527886a4fb20ecc50903b154968e59005072a46a2a91d021049640a2a82c0d72a0954860c98816aa3f475c7fd83a1233d54763e68782aa3704949cd93ba99c33d947a383571e7505760728114823f338476282491e39046e08f815d023554660b181469f77092c7dd551798fa10ac637551580ba07a2a89caf905462b7298cc199263143068609015049a424aa88d17f052d432685d8f97072a4322a87cb2f08622c6a862c13705c10e4686290c921760e4486a550d80c2079aa7bc05d29ed542e1ce8f8caa13338476e5507861a518431854e98d5e1a9ca7451eb9ec647ac79a550585b208f2a81c435086e3112a80c76d0e5153fe00a801d00d153f602a8053052d53ee366819b086e12aaa7cc24d20f553de14181e8a9eb3b5476783571da153ce1cd83aaa9e30684a7554ef876a01841a751cf802a473a401c6cb1005) (q (ReplayFast.packedGroup 6 0x1cf490694cd0aa213b43a281af074616c4062873b03a6074428085070dde0304522803303721d043fd80fb0ce2503439292af15a903ee2768bcd2612159a062c03303720e8c39e87450e021d840078dbb04ee043c06288cf0ce2503439292af116d03164548087110e19c4a06819d0f02205a024c30505f2328464381af1ade123c12082ef05e237146818e2328ce00cc2a892cb24ca1cf43a2820b241a1d8410180491c5203ec0628ded04d2350c0608dbb04ee073c0e286ef021f21f445b88cf027e0c24338956e818b1544965873d241a080c3a087fb0e861ddc3a287010ec24994104820b09da00cc0f680c481f701247148d6f1a06123c1208e2325961cf42768dc50aa200cc65081af06060c146eb944506e2383418c85af01f503162a882d105a616c413a822d001e002406286f5057e063c043819d14d901266e28e230aa2340ca338d6f091e0904965873d241a080c3a087fb0e861ddc3b08ca124ca082410584ed00660bc40d78c8705f20c14132826f04d6375c6a18ded05a20b4c06081ed04ea08b425e85b50dca012408782bf82da1e243f582bf179a49ec2b342bf8d921b0c15f448f891e35bc2ef82490496090c6a18e29299e37b22efc48f1ade328418294191bda07b413a8ac0891f35bc18183051bae32dc5bd93ab047200cc6a185ab04aa3a14a104371817e0c0c1829445046e098c70680c31a850d961d7836a827b06bc39b4047808e3622025c49d093e0d8cb5d40479a3e00cc66a80471cde0dcc4188cd4808f335424d849f1d02386c0238e51070e1314a24404799aa3a0470d804709ce50a466c40479a3e01d466a8e811c360d9471e8033035a47a40258371008e3a0a025d4291b91011e731803323d21d0c3f787450e2a1cf49068075062a06b4645848f1bce095437780e70bbe5084026804b008e063c09e873302da1dec3ba93df28f24fcc93c8dce86e31d141b28e3d062a356c6f386ef009a58fc1b88db49d03347c1d08e809ab70ff46ad4de7818603046f34e6f99b207bcb1f8e831cc65b4412a94210c4639bab68cdc91a3d398e2d885af1bcf379ca508e62a143403c8509221212d0f7e2d783dead9f04cc06e45938cee1a542c956cd8c221072b65c5a70c955b262f785e509b95b1e18385850d7d5aee287834a826b04d4b5d56bfad7e19da9cdd39b0cf15b1654480e517255b0e33084dd0702118234dc52d0d355b062de85bf28e95afe41c878b061d052e157814aa8c3518431556bd83061082b5dc13300595ae610b8b5aaa530f84a9491e3083e1ab430c817923f613741c28462a6834d0418656b7a6fe0c32b5ac17b08c54c3e09b930e8cc3198433284dc9b4336840e056a398d20874515469b857a1a6a90dc4ef2d451a6e34d816102d21a4490d56b38ac63892b58c50d0c2a1372b57c217273d5a6eb4d96a0ad5b125c2498495092231841a08c54ad571b74b3956a98dbe59cab53c3ef1a255a969738324ad470c9497396a18b5e124c24a83d8ad3f5a54b4ec7bb0e8e1f82b4dc7b30f855a66a209694ad2f1f1c3ce4d9d892e12546ce56958926125406183daad27090499856918b7208b2b20c0992c814a960d892a4ad1f0c1430986bea957065ca55568b882e4afa030c0612d155a3629d853709b95a1eb438255049640b27f0cfd51fc20d647fd568b8a360d3ab44c61908455a1e809824d21215a1626684c50a8d50862789420ad073c5478783571e19170e2e385c30d7d5a0628881e88b7716f42dd86bea5df03a407680a49bf702649774df99bf637e40c5567f8d3218c2b3ec7270f060c229a9c6d303424d4ab3dc60f0c1a1372b3cc30d02ce1e1438e966eacef18042188630aceb184c083942708420a5c160917eace7184432153f5833a4fd40595671a60a48d2b37c19702394b5696a95acacd314e4b34566d8da24fb2b35c383076d59a629f9242accf1b5c34456658d321662b31cf75049a3e22b30cca11b0207bc738565f8c22108ab2ec34b2b26596e28b86be8ebb02643ae56598dbe12cab2bc527159d59560da8214aca70674b0845b3880e16cc200405b80b60d32b28c19d061d1d762b885970eba083aad8c6cb2b6159062ba935b2c82083a40ec81d0ced593e2b79610ac9b1b2499993ccac97155c1c356498d461ab432355b9ab7248caa88c107275248949cf9510ac8f0b3491956458bd63c1ab21c53b0a6e490ab20c7af0ebd58fe0888cd897671b4c5d9830a86e30dc401f94bca9371b44a4d563d86f215bc362856308da194c2c888090efe1ebc223963b82ca0eaab1cc0c30182447ab01c6d10d8e307aae1c52b0b29479e06991e6ab6713ccb01559f8d9a56caaafc1972b850f8e30a83e2aaab1b2cacf55298c2a5552988c57526215436330955ea84f1874a94539f8a3654329c1c497273d152e061854aa45f0c049175371860e4dc2963d3832a7d0ed61da9426a567066c963498fa56610dc218898e8a17142c27b8544ac6f07e4b1ac74f0f0958ce2aa8386ac6300640108068ac5f2cac2188b18ac5b0d049d4562b823a4b54184562980aa57fab13c17908bd57d603d845702711ba602686e8abe746ac0f790f6a34b404c81181ef20ad43c687890b703de4692a59d5f32be94b1636894b3258958960cd92fa8a2b14540f2562388563022b10c2a7178d587e1538bc8a54b154c9528810abcb) (ReplayFast.packedGroup 6 0x424240dc3af289d0f3e1e7821d0799200e9d483e88ff702041d09103040e53323bdc557089e0e322adc3a101024bcc78644df80f20ecc1c444c1889e592a1efc5a70a9102061d1808109820f7c26f903928523aca26fd10707f213dc8a743df87be02041d1855b09be0fe41ad91468ab7138481b83f707d640f481a903306b6003226fc4e107fa0fe41f99153228e00348a044c186da0d541ef80810746130481c9037206a138426f9033001a0fdc81e44df81020e8c1f5903689830db41aa83df07460ff41fc9153229e451c274800d07e64502006c40b09fe0c5431185af09820034004833d0f3a1e643cd87ef0fe21f942ad85d887bf02041cd83a307be0d8426f43df87be0cd426fd02f07f244ba1efd13907f240c219ad483075e0cb4009801528aa0d3a040c39b07be0054040833509be0cb427b9131290644ea26fc36d06c244c219ac081066a0dbc1b08f0e866b0e8c1cd83df002a020419a803101be0cb427c87fb2906137c896909321821dea3fdc031226e21f484a477b8c4617862d79420866b0cd4196882d07d644aca419134866b0cd41f587fa866b0d84895408181020cd2260c5af09fe13a4205862307ba1ed43d986eb101a5252040c8030ef60fac1ef8015006206b412a87e101021cf43a183550fde0cb427b84c1106245242d784392841130618a84ff06b6206c89f4335900613a43bd83eb062a425c84c80c30b5e102c1ee8ecb2112482ca1481b10aa2130427f909c8103200c3bd83eb062a0f7c00a81ad04aa1f8439e87430e7e1ecc3f786eb0bc220c406185af0102206c19a83dc9063481c8a145e189d20c5427f881b0bc244fa40dc4e90b5e3344afb48038ef60fdc1ef8f1d06de53fa3bdc3a31006454c27c877a90070e8c274877b09ee426c8a782550fc213fc3a1873f0fde1bac8a3835b0bc3188c2f044dfa25e0fdc89943df87460f7c262877b07d60fdc2a6839b28923c4c7888f1d1e2a0c6406180c709d216bc19692111dea0db478781b11e32102c27f8e2e87bf0e8c1ef84df28923c5c1f58f1289bf0f7c1d184df0ef7512478b44df81860f7c1cd83f709be0d54a24836d06c23c7478a8f111e323c3c2d7838b09fe102c1d4877b07b9137e1fb83df018e0cb21efc31b07360e8c26584f909ee0cac19383df005a011426f913d22aa206c1c6838b2906451421e83a922664534061835b0816521a26fc31b0656132c1ef802d008a0c9c27b839b0746137c40187e10e7a1e6441883eb2272453c8a3882d07160d6ca314831864e13dc89a91430716520c1d4912b227e0d6c3f9482da272520c89748039006425a26fc31b0656132c1ef802d008a0c9c27b84f901be0e6c1eb8081212a0e341c59483087a0ea4418408181860c6401881ad04aa1f8438980810e790f7e19384f709f2137c261803107360e8c41683df226e44d484a913b10fb44f42d7862304aa50821efc01f017e037c1c6838b087a5b3c1d4810106a220c41ef9145229a4554899835b09fe102ca424831a13a4264849909721420d6c27f840b0ef71dec3da43df84aa1f8439e87430e7e1ecc3f786eb07be450c89f912b0c460d6c27f85e0905b0fac1f3838d2271206e89e94cb22a5200e84d94cb21291fee1b0912e8ef71e6c19b45e1a9261782380d2ff015d19f62ea867c8a630aac21c880284eb0a8cb0541db88e2546a0c3d5cb2465031668b877b1ce637340398d8104ea00cc0ed87450e02021c055873f0dd613b40628ca10306061c0ba817d060a0c1c10f858b0b4e39c428085310c420b149408df88ef737340398d8104ea00cc0ed87450e02021c0558307283a59820edcd811ce603146508183030e05d40be830503b618cc73c81ed2cc237e431f82c484eb39cc68b8275074639aa0edc1db259509d609d8d17018a0c0c17b86871cf239cc274866d0ff601246c0803303b607043a187ef07d657dc72e41db818a0c0c182877a818b03146f1944703b60994131840283b703146f18183030e1aac0ba817d060a1ae40ed825d1035076e3fd83f7009103166c08ca102ea05f40c18187018a09a46fc81ed04ea09bc73c84f10ff6012412081bb0e7a1d846dd80c907e63972062c7fb0092031401f8cca818b39cc6e68d810482345c965873d2406483417782f104421fec0248c8919420c1403992652872082c4168e712cc21404062829904ea09c40ed8e3509f24822416c7fb240e012240dcdf90c8e20623fdce730742345a3bdc255049635549d58de28eef12749af47758d8a49a23a0d281102d106e20394cb080904ce09983e708b9057e10881e6816b106c1a940af815e057c05a47378d961e143c3881f100a599431847338d92049423894728dff0244a05444788ce0de422346f581224e74929444789524e1c22342d7a5b6048c16b46718d8a57222efd2f9259d16d6309864a8a0f10d425544bd899a135411e956c891f1804a06881b2ced0dc629481f885f30aecab942d3823606649c542d181925a4215fc4e7037509deb4391270492416a116c4f309ce458a0e9c03303821bfc04341d1856e30720e7c4cd098a150a0dcc4d30996150a09fd3a9273e509a087c30501fe54c407dc6130525031601981b90e8a1cf490681af299a0b4c06280fb044e09dc0e786ef119e0e8c41686c9116d03ee5228ae107462b540c988170d924cca062c0330372))))) (q (q (q (ReplayFast.packedGroup 6 0x252e9478888926b0e847f448ff880a1a1c20048dd8056006c079488986360c7c79a8f4d07263d9242fc6d52b821f8c3c591e0906b1b4c91a880b0f160f260cc82b72b590f0e1e189670792256c41a843510be22240ca8475094a23744ab82f111fe04943ec8727277d23761e188dd12cd217e1e182f512cd20d641a894b077a0f0c4b3885f12ae23762408e3c90bf0f244a7895b0786259c45c88dd08ce0de49ae954f0f561ea449a87cd0fae217c176888890bf201c345879e906b22e410f83c312ce22e446e885f011e39c423283c912b6067c41a894f0776252c21a84a50fba1c2c24588891bcf021405848359ce211941e189671172237441a89572a9e0bac49a48358786388a1e4ce71078612144b343c39ce20f241e185cf106a222418d832112bf056420243c99c6a256c41a888908ca11a470d43c39ce620d444488b911ba39c424189570ac6257c6f3885f0786253caa883c89bcf38d44ad86c71bce067c741d3a5095139ce71a895b08e639cc4af86c71bce4b8c1e44e818ffa19ea1e4ce3512b611cc36384a3095210d40cf894b0792217a73cc19f278d39ce71a895b1ce6119445c88dd0ae25892739ce3512b6066c71a895b106a22246eb895708d222e446e857125f538d641a8889090e39c26f3c31f064219546f34835906a39cc73c8e350786257a73cc95b032a1b1c23c88b911ba0c7c190894f09521f5c3ec87a90e4e1ff49ae935b12ae4c3c49a934f07365022739c83512b606543638479027619b418d831f0642217c41484a9091a1f6498787271c5224d271ac83512b606543638479027619b445c88dd06360c7418f83210ae24d442b1926710be537c3ec83bd0ffa252ca048935261e12348db8359234d20d641a895f077e253c18d831f0796217c04288291c6a0de423d8956906b22e446e935110be20d41e0894e906b22e446e935110be158c2b886c508f20c6c18f83211756255c98789350ce220dc41a87af100a4c442c883c712960d641ad91a09173085c45c4e7186360c7c4144e6f8d9602442b7852925d539ae07c842b2675398e73189b50da226f2731c6cb0d9a26ba4b1c4d909920c6c190840112c60ffa72ec02b0636006c190840107fe17c40794e518d9614a4a554e3d863e0c84a4b4e3586360c7418f8fdf1fa20f144a583571fd138be37093029c5302149a74e238902259a45cc2191171386e6eb895692c703bc2fc48b992c622e2706c6112ab5258e6f1894f10be4a3c4b1895f12ce1b1418d831f0ac63cec7a993e3072a202438680ae92c7378c18f832112c6255c32e845b08fa0f4a4b1c85f12be378c4a7856f0122258c4ad86db06f24c7c3d8870f016606448b4888892c7067c36880b30e161c343ee8809259e1664232852912c617acac44ded810a47fa6f1c5871bc5379e49a8653261e255a6f1c31d063e029c1db4dd7825e4e8a6eac0a723e1373e3098291257655b26e6c56325f53716a6d90c89b6b42f48b3824f20b5362621c8437172536060ca846b25552b4623b819515a12b5656a8f8f006a42ca56ac03300763f420d8d68703610a7e157829f15a935be15a8ac29ab713cca2f4d55a0da406412590349a871a8c2e64d218c264ff268fc4c51a41345eb118c1696e32dc4151829f170d340e08087b899ab1ad4353864a99a35804ad990bb09c242e2665d0cd0c4a434265ed4e723ad32de35284209917294421b8a549913551cb1742c98c2218741644b7196e20abc5e44c878c260a5a5bdc4490919233e2468449080922a613480f2910f027c04d838a907742b431190b0905b041c1a942a595ee0a9456d47fb89e632f23dcc61108411e7e0ca846b09511c0e05c854322f5156eb649672883314ac36884352ce109de30e954c836309dc85e40818e06156c1aa808107423c341b4911b1152449427f91210362447c205839b223a10641c583a9066e1e843ad83bd07761fea20cc0810742156c1aa8f0d224222a48928369223606c488f840b09fe13348818419087a20b48708b3b040e53343ac879f0f720cf400483da905b0e6c1d08081223a10641c283810ab60d547869121115244941b4911b0746448c05d847b105910661cd83a10102447420c83890e0700541d080810092221c7868ddb0e064a446d7441981020e848818f0d0ab60da488d91210362447c20588a9224a13fc1aa84188e0702041d0855b06aa3c3489088a9224a0da488d81b1223e102c27f83a322460e6c88e845100f60e24881841987520eec1de88cf066d06c61d08081115244942ad8f0d06d2446c27f83152242138444383551baa01246ed83a322460e6c88e844909be440c06a81b100e60fb48938623083204840bc807b24260e2426a83a907de0fa48168409275200c419b883b0f421e743cc90e10eb61c0c3e387f1009a533421d852f0022082436880e1278a021a20cc08107420e6c88e83a32246376c02488870892156c786929108320e341c38015077a018a20cc3a1010201244438f0d1bb60e6c88e83a32246112426f818b01aa470c2ad8369099a13542ab83e92752106494586bf042a02ec2d4821e95830fec81648cf8f421d6ca6688b7840e087a3fdc7fb043d22a604083a10ab60dcc786488781020e8405e83a3224612bc43ec157035120c610a821e905b0f4c1c4858b0892447c270840b0dda1e643f8946b03de) (ReplayFast.packedGroup 6 0x3834446843910d20f1c8b4889911222284455884f09260de4362856f0ca602443f587af263d1d0624287cd0046025caad831d0642107c0bc831f0d5a118c07a80691c1a109423287ad0e8226a444a89a5078e21b49a88769117223a23d6c31d2ab61ad418f8321083e06041db8983131221c41e3886526a21da445c88e08e83063c17f831106360c7c1bc885515aa0f1c04987cf0fa61eb43c5935b0e8210e4155888311bd1d064e18bab1379025e3e6831d0642107c04b83c50796008c3a0806905fe03d4706842508ca063c4388855112b0c74190841f02f20c7caad86ad08c638344d3843912d9215618d831f06f22b5442a4871863a556c35a831f0642107c0c083b71c1a25a421c898490ab0494249831101261f3c3e987ad0f161cc49ad809110aa21dcac08882812f008c3e68741063a556c35a831f0642107c0c083b702f21ab4231806905fe03d4706846506220c6c0c78097136a269c4c2837915aa024c3e787cb0f5a1f5c9ad84a911e61b5445c409781ea0c6c18f8437134225fc1bc8ad5024a124c0c782ff0622024c3e787d30f5a1cc49ad809111da086c4384093824a06cc40384430d2a0324a0b93830f76024c04b80108e832254172c3211c1a1364264831b05ca10dc44e848b05de17e44af42e5863a556c35a831f0642107c0c083b702f21ab42318e0d084a11944da88a5134e26140cd848b11ae0de44e187d70fc61ea43e5878b26b64cac479894511720b943a048959c1a0f144348439111b121c4524869890e22323e6cdad0f9a2664472899d0d86119418d831f0642121c23d8895131a194c09288bf10d20644042939b0b9e189c2ea84052a5e09a448348bf933a0f2c4ca8bab078225e23e6cdad133a119445f8991090e11ec44a898d0f9a04944bc8379175648ec4ca87d307961cbca038868917f008c6d6846506360c841e189090be224c4202889501be2474393878323c222fa484c3c303422674232831b0642241c71a898d1212173c123824d080a205c0ac8789112a1cb4af44dad88ca0c6c1908687091612142408405112a26444c680df032a049495586d50785259e9df937f279924ee987848c926303bc2f8929a92531b2433a4921863a0c7c19091bd081646c2206c1250819239621b89908f9b378c1e083bf11ca21a49a889948f57463c205918a881b0de4180935d0aea02643d593830f9a103422148d78336122c9f789c2910733bc45c485986f248ea034c31d0642556c3528e0d084a24b421c8437124224941e283c722d212144948859110624c43b493511172235a011c31b0642008c12080691c1a36b449d8687080924ee26c84c906360c842fc840480d3008c120802b0036259c034491d863e0c84957814712764c3c4c64147832604940a3406980d2008c94d85cf0d0e2472711c6530d9219e248ec299048211941e18e35121224742438e3d1c4610ac4dc4e3d8856268271ac31f06424c3c24182f69c471194468491d923a22ac4d480e5024a0964a8093be923b5934329889901ca5584a904909931a2674468c6532c9901a6011824108ca13642648dad2536173c34385f900d210ac46893f90906268448489b891a309046d688d11c7a247418e83212066102c817491d863e044c48e48d1848236b494d84d90d0e173c232802b063e0c8411e930f11a2039444c8909115523461208dad25361a1c2e7831b063e388c46882b32a5d388e1e193cd055e55826d6c02b0036259a034c0230482119426c802b063e0c84034823b047a34849878ac1933a2634484c6532c9a0f0a034c023063601a4848910f224e093c5604069804601a444a93f902b2120c4c8898d0336122c4ce89091f5a3de41278f8892130e849ec4069848200ac00d813b01ca03cc81582b3117d008e18d831f1212388c0ac88dd04c6008c89e8fbd072a449a011ce2302b239c446e82690046037c44a806904c60c6c1908dad21223ebc88f80330bc136b618e8e3509de3bd42d785dd249620340018dac80d3063c232831b063e10dc4c8847b090a26344ce86c314d2189ca9740239c46056446e826904c6008c034491d9f5a0e5488940699c1a0c74190842500d22474998908e80d3383418e8321084a0c6c48e910e8047008c18d801b06aa01a41ab92311e1901a61aa831d0046006c0348f0e9ce3006c73882631c4139c61908e3d1ce23a142058eb29d0b0c747424ef586423ace99890969d0b4cc48494e719c7a0c7471ac31f06ae38d48944e3d86360c74190911f0816446a711c9092535245e9e593f29213119426c802b09920c7c19085cf0d0e0fec73885f9122e388c11e930f1212194c71e8299078639ce3648199268538f67068907063a38f42058e731d0a429408990149d0b3834483842f266139ce18d831d22b2044c8284e3d86420c6c71e915d0226415271ec3211c7a4cc48538113202d38f6706842f120d388e71e8e229ce309ac1328e229c7b1364264831b063e0c8413585f91c1a241c71e840b223e3ed41ca91349c7b0c6c18e831f2252446c71ac3951f61388e18d8e23205a044c8874e239c6a0d5c7119331201d388e7118113211d38d618e902f02264442711c3572661386e0bf86be92cf0564079495b8c260a424abc9b908da268249ad1c1126a46441cd8fd4929f4fe42fc494ba456116a49ac393126922264a580bb1111)) (q (ReplayFast.packedGroup 6 0x25ec4a6893708de1b4caf646078ade024437f80b112aa4d8c38244a7911e225c442856f01220de40ce942b24f50f2e36d847d0cba20a422d83f10d110c7615b93f4844f029c2c3965483ab0f14033414981ca046a071c0e3043a089c46d81d510fe214c042831d11ea1b240a482e32bda23620a4c8f5029221fa18ec8db03aa21fc0c982eb05e223644698dc111ae59f2113c1d510fe038c014801908ca11bc23a847911ce23ac47a865d0dc20f2c178868910a603cc46988bf0bd6021446b82cd1ef50756071822711d60754114c4651c5d089e0ea82f508e623d20eac2e911b20bd417788f511a6235c32a88db11ca1e0c3fe928511e24fe411340e381c6075417a887e844f20bc47541d581c60bc446980e511b6234c0c988ef0da6235c18687810ef21e2439680e305d6236409192af044e0b5432781d508ea23aa113c8db11a6064c47786d311ae0c343c4872d01c606dc0da92af0446119446a822711d61b6c0ea86ad2b8e0a5a113c1b7036a09dc47188db032623bc36988d7061a1e1438e84d883ab236c469819311de1b4c46b830d0f121cb4957846501c60c7436d868881c723d4253887f01c60526469814911ce21b417b414991b60494238896681c723d4253887f10720c7447782e311b2238446d8193102e1e1440f86d3036e06d407188d504ee0b0447188f105da22b2071c8db0326205c3c08779268e4fcc32a81230f061ff43c4872d0f0a1dc436988450356089c11480f711ba038c23c81490cf643ac03994cd10861d6430386ef03aa09ea46ec8db0326205c3c4872d11b9238646d8193102e1e2439681b704e2037c46ec479255d20e646d81b7036a0a6415d82a3107223c2253c4a711ae0bbc46948d791ba236a253c8d70f0e20143c187fd11de23d417788d311b60ba446c86d3115a158c33884a708e623c49fc88ea91af236c9bd88ee863b23bc46b88e1063a0bbc43f483992b6235218ec8d711ea173c46d831d11ce20e4474431d91b623bc46b88f50b9e1b4c43688d90caa11e418e483990721e2c99148e191ea173c46d84db036e132c0da88d30bf2238447586df27f221fc47287810f061de43fe88e911ce21b423d88d909664fcc1118171190e2352474c4711c45238647a88d30b9e238443f82e911b2195447287830ffa11cc93e48e5a79a236a470c8db172e23d246ec2ad1159235e46b82f510fe0bac17886870d06236446984b311ba23aa46fc4752679235e46b88eb11b653b42f588f091bb173c46d81b7036a0abc45f92cd0f0a1c743b684d92506238c13b88d491af069c10f48bf81ca17d446948b9832e0452436c13710d922ae2c082148f7b1b3c9fa477d834a4c022c9c7ed0c92184c16144a78baa14a42c94413831e4fcc23b877d27321f7c08984a6875b0cc43d487bd075a1a6420948a5803617ac35696691e0d136621584d89143310c54484711871227628084e703de14d244cc8c90ac6233244ac60f0a3922465c9882f16f9223601f8066911312342d9488388ee20ba43bd5fb1e3a16e47af45098a1204f2438c19503260644505486d836e19a417048698326064442e4865832a11d404293c690ab0664184484f8da65222410c4ef06491fb636e8cf48f9f1b5c97a45ed8dae17b23e6c78d265a20823d6c56325891eae3098294894f1b1c253476fa35a3fc48cc839b1fb91dae17e86cb0ade1fb23a0c0e52bd1136607c92b489931d9411743c385660af42cd4321833e4b7218ed33326450c6e3d7877f06f258ec5de42ff8e0a02b2176c5292ced00ae2ba946c804756fc3ec401b911200ac18d801b0642008c1ff840101be0f0c190802306360bfc2008e0d01de258c17f8e0d063a0c84212802306360ffc17685cf25020c7419082ff083e556c07a85fb1c1a1094264892d0b36251411184d904f1132621b831d06420bfc20f81710046556c35284b301ea3834212802b0636006c4da892505560ffc20085cf01be13244dc85f501e62444176893f044652fc26cc76f0ed64a0a264c02306420c6c17f8e0d07fe100426c84c90cda09bc2fc472f855a20ba17fc0230e5e0bfc4c8874109124fdc4b14741804600ac18d801b06420ffc20083c384de03ca17fc0230e8239743a0802306360c8417f83c307fe10042fa88dc87870f0c218842f12ea270c45283c5078e26f43b488768e83008c3a082ff0912258a3a0c3c30046375c18d832107fe4fe449885cf0bd6268448889b90ca6255cb26472f8856008c190831b07fe173c21b89991cba17ac2f88dd7133a241c4c6846915810c7e1e683d50623027c1db42ff886226d2049c6c927e9008e049802285cb0cc498840978da61662049c31b063a0c8404b809305ca0e6c17f8fd2812f0c74190809712420e547fb840b1fc90bfe2058fce85cb0c6c18e831f06421eaa049c3a10726024a04bc31b063a0c848cd840b2319024e18e831f06423f7c2058fe680d315bca6f4023863a1f34aad86b5063e0c8420f8181076e05e4356846300d20bfc07a8e0d084a008c23283110636025c3a08e6305ca04ec0c7848d0e5e26d44d389850f3e0de43eb8ad50f96024a397c18f02760c7c190846306220c6c21b89a112fe26bc09283790ade2b5404995e70fa60b9c39793bf12211d0604b87cd0e821214aad86a5063a0c8420f86b5063e06041db81790d5a118c03482ff0bf6) (q (ReplayFast.packedGroup 6 0x4f609e81c701c6081c17882ef05c6087c0ea80e303920714104829905960f1c105422781c625744b2893312c2254c2b886cb0a521254247420b836a06dc13b80e3060223b44d5895d12ca22144b0895312b215c4365891d092a180494a897484130a6407181ab0c420f1c3778923108e246c49788811232249c24893130daa11dcaa186550ae210ac3c082271ce60b5ca0685510ac216b430541d581c6081c0e3821f05de0bc40e284cb09a607542a189070dde248c48d892f172e22020eac0e3040e321c10f413d83aa1d640e380e3038a081c0db8021036a134c177821f01763bbcb098a69112e09a4135807323ca082448d894904ee0b041a8813c8413038c534820b036a3bbc1358269038a0824160802109a606d40db80e3038a29a4105820904ee0d4409e897112e6222c2949308827b29a42a880e3039222b409e4209923e2204a4c892683ab1d640e380e3038a06d40ea8eef14d2082c10482f105de0b8c10e829901c60c040db81b5109209dc160884b12a625944b08945123a125407c955f0d864a1a425c0e303320c243c4870d10961e3443c484b8d920c7443388612aea21d2424c91b125e215c364831c8eb3132c2699204827b06dc78c8ed91ee23b047a284ed0b62030418a813c8ddf06dc0da82c112b507560108019043a019a0e3c1b512d6071c0718207043e0f140ea84cb004e135c00c85a7077e0cb41c59613112e0e841cd94db03de46520e3c96b120e069c10e8499036a06dc6b588eb01c6071c10384cb0356006416686130dbe0f1cb1883c12c2629a444b858900e65a3c19684b30c861a041fd83ed0c0e0bdc8f282cf074250e48d287592c721bbc4248563109525ae0da81b71ad609dc475829912d6254c4ac8de3043a257436888db01f24cea6f1c8eb12d606d40db8d6b04ee256442e819f01c6023c4a9829911b603e49b3811c92d723ac4b58de31ad510a6437887510ce10a48be4de3836a06dc13b829912220c243c4870d01c61e344378867136710ac8be496b9ad623ac14c82cd133a03d44b589bc93270ba4079496b836a06dc6b58277043a264c475829912220c243c3880501c6025c28f852b136625ac4b749b391d60a6448883090f121ebc05d89b29baf01b417b49b3836a225cb0983bd01c60e8c1cd882f26b625f24d5d17d135626cc9bd8dad8a521cda6b5c2c311d52dce0718085269923ae07181c516e623dc47582ad123523ae5b980e3038a23ac42b8d6b1b5a22046eb80851f15375e0da8085134936b60718857011e0bd448d8093125d362e47b81b7004206d400c80631de23a647858ecd049609247978eb507fa0e8478f4d6b8b4e33d645b80e291d72dcc07181c5123623dc15681b51582246c10e89270da60c2c3c3880501c615c44754c87836a2b025b9c1b7036a256c4798ad5843a06e4560c0bb1ddd23ce0db81b5003200840318eef0996256c4794a69836a270e76f8ec8937b0664b1549b9ad1652724dac277059508be2dc822e935f32846c581f11ad526a62a089a78c2207324d2cf9d03de3f224d0c17d1c3526760db81b5190d26160ca89849307131c4c14999833a0c324cac6c92ca12166236885893231b24a0440978ae2025a283c19b0a0d10660cd8418931f19748cb40b58a2e02d234dc4390d35263636a9602866b0d8419a40a58036081c07180a49313065495549858d8e4e324c1c4cf2b0d25fe2388a68829706640a5497b886a54da4bcc47325c125d60c7922692db0aac9bc496b885625aa4b4c3bd0659258e9b781b7036a03dc07c88b104ee22f24abc299036e06d415382bd1236256c4b0495587760cb237dc43101f21bea4a7c7890e1a4d324a6c6132c8925164998123110924fe0db81b504ee2214449842b252524de2fa949e926315c4b08492d8496508a492c88508ee2562490c7890611247632786530caa5612489c6c92ca24c8c42649118332066c4ac4907843a132c2698906921312549d74907878e151247ac3bf0782087a113c19326890756010801903a9038e0718217044d23ce26988f18b4e150a477c5290b3123b60db81b504ee23b4160898e91db06dc0da827712b6263a472c5eb0c910f2e80d8245213d089e1e580e3044e23941e948eb8a3e1662473c40f10cd239610c80e291c711ac99e48e185ea26da46ec1232325236e4ac842b12a5236604893f491af43b48c381ef215d235629588d383320adc42748bf833a56b2456d4510a5626ea44fc5f10585226615c8529109d0f2e07182190795225e0da887fa8f63a4a1e5c2170795214e0c08214908b4fe4166460789b6132c4a743cb89ae089c013838b099606d400c83cb05ea0bbc30393f9090e06e44148845065a0dbc1668eee908b22ec42888b5113219ea41cd32108fe1a8c981460790e626044ae88c9137e244c04886c9055a4fd2253c65508da0de45b943cb89ae009c1c584a710e626044ae889f0122067404280b117821c1434786c90f5226fc1d583cb06f2268a253c4d7004e0e2c25383cb0c0e218c43c884d10ba15bc2b18bb88c0f181c44788a7110a205e2b1867b833a593a303c0850322181c2b780910dfe1dd44b24607930e1da44a644a78cf60bac40b84a7010a0644303898712f61ccc4a6481790c621e44358bab109919ee33d886310d6213442e885b08de21a4ae8927a8cf7129c04281910c0e) (ReplayFast.packedGroup 6 0x6c937422f80364aa2113c01b24bd082e00d924283ab006c8fc41ab803647ea016c01b005904f600d84dc81fb11b42b785630d8a194c18d88370ce90256309951080cf32542cd404facc63e62014c5c708960fa2010c067004209cc014826b058500a6010827300ce0b2c010827300ce00a417782c28053019c09e81b7005206d400c804f012a03f4454902081fb188401481b5003203f4454900a81fb00a40da8019125a00cc4548f76812b019c09e8029036a00644549028809f00840338299027a038c0db81ab036a0aa4027908721ca3ea488090df006e4b2c060807301ee1cf41d087130f6643dc0a090fd07d643e487d8319282e1b9407e840b012a1bcc3b9404f8c4204f40db81b5009e03267cd808121c5013e01080f700ce0a6409e80e3035606d406085b1019241e47c3908500e600c427485dd101a1ecc1d083a320fa420c1f5908120fe0c64a0b81f50dca102c3a88095009d032601b892c80430754064813d036a3e9c8428033036e438c03386210042006449691010c7e36bcb0940c9836a06dc033813d03aa082c014801901923e1c7cd82271eee03cc17a81591f4608bc7d4867304962452117c0670042006431f8daf112d089e09e81b5036e3e6c7c381d500ce082c161899d01ea09dc124822681930754033813d04160b0c4ce81b5036e09dc14e82a1058a08bc064944b07ee0b5c0da83a1204503260da81b704ee136c01485eb05ee0b3c43683e905da408480f9025287203242dc84c90ead0bb60db82d784920202117c1b7036a41ec80580c105ae50540da81b720f641e426d8029059e21b4a1c83e90eae41fc3b2822e85af06d4a2583f70c150b1603382a10c7e0fec1fe83a3036a0e8487842a9836e06d4154908704924392154c1b7036a0954a7c42a180ce0b0c4ce81b5036e09dc09e82a1058a0aa4072888505ea512c9fc896508ca244446d8959123a4e9c1268080858b06d40db82c304ee254c14c80290032037c079884505ea236c4ac8965259219cc87d42a180ce0b0c4ce80f5036a06dc13b8299027a066418487850e3a0a8416280df02290b160cc83090f021de415480e511260ba417a944b090624e44cd8465058a262a150c0e3027a019c14c819906121e049268dfb0586267410382a10552039416b93f911ea223a16bc0e500ce0a640cc83090f021de44d9889b05d20bd4a258483127a26dc232899f058b19543268e72855306dc0da952320150a86071813d00ce0a640cc83090f0249346fd87850e3a0b0c4ce80f50052006406f80f3256a136445c93f9085e25f443783bd12dd0a760ea8067027a082c161899d01ea06d40db8277044f2414071813d00ce23ec14c819906121e049268dfb120626f4217842b12020ee4486420b84821bbc10541d583aa04f403382cd1982090413482d683ab019c14c81d512c2089c3c481b5036e24ac13b8997092a038c18082cd05e20bbc17180f9033227044518943024605b40478875043a158c4dd4227a6f60c244dd819d043a21d20eac067027a07541628241041709a413582d7053a0aa20eac067027a06dc01081b5003209dc0ea82a104820bbc134826b00c60b5c154820b044e0e8c042893f11350aa60db81b51f0e3e6c7bb82a91f510b5e0db81b5210a438c8139101055303043f085b128ed082e0718207043e06d42d383bf078a225c105961285430b34033422788522172105c13d0996009c26b81b500320e2c196839b074243ba0eac21d036a06dc13b8067053204f407182cd05e20bbc171822704161b3c18587850f02207c9268dfb07822604176897680cf04f40da806705ae075415090ed1f3a038c103821f036a132c01384d700320e6c1d090e921ce25541c542a185520a844b042d780ce06d456a41d591e6038c42b808f00ce24ac48d82b90f79019e0db81b512b6019c0ea82b712350a7647b82f105de24bc440829d043a158c493429d810a215a0eac067036a06dc4ad813d1f3a075414e88f705de0214440429d827a06d40db895b00ce075405582411b1507560da8f9d21da075442b4067827a132c0da801900ce3e7487683a121ce0cb41b7836d1ddd07560da84cb004e135c00c839b074243a41c5896921cd019e033829d0542217447d82f105de25940da8ac1110a038c10e895d0ae2147c483892529362562033c13d004206d400c80ab03aa0b5c24790850b5a019c1b7860b874241f22d6c1b5027a3b1a247c0ab03aa0b5c09e81b5091e3bbc778875906da0e84771448f83e60b5c09e8021036a0064033837321fe0dbc1d090f285af04f401081b500323e1c0f98e950dce3e920eac0ab027a00840da80191f3a43b40ea806706de071a0eac13d036a43b47ce8eef0eb20db40e3c3a121cd04f60e382e3027a087407181c5038e075416b80e3060206dc0da82f105de24bc4a388a710f2557c4b282770246023c184899b12121e220eac1d505af0adc4ab41d5827a08740e380e3038a0bbc0ea86ef1236220442b89130f121c345b941d5838e04f410e80e305de071418081b7036a075448d888510ba25144b0827710d2023c4a984950df50756071813d043a1b240ea81c910e907560e3813d043a0bbc48987890e1a066436481b7036a075413b82d70412224a16bc6c901c60824433808f1bcd082607c84312631075607186c9038a215c0e4c08f0639)))) (q (q (ReplayFast.packedGroup 6 0x81c10294a306e651ba102c2cf040a370a2dbc3fb19d906ce442824909a235b4442824901be08840d986bb008e236c66c887307da58fc2db8d7f0b72242464f8d770d76011c1f68d7f063212d424e849f29861f9c6b9835500721394192878f0e7622cc6c8490986b6242246dc0df0442236a442c22109a222146a08ced11b7230443948858d76011c1fd88db110a36540ac83ef048235fc6c28cf307f235cc2778035122a244448d8d76922b004c9d048858d76011c1fd822104962454442491b86ae5a946cd49158d76011c1fd83f91c5a0e8474748db9b921aec02383fb0442221446d44d18566247c48e86bb008e248c6ca891b09a20fbc6bf82990d52127435b89150c8e102c3138b1c9247247c48e86bb008e246c1288e47122a0fe44918e2c923f247c12781131b09247e35d8047123e0fec699491f893a127c14c86b7030a247c14a92b70d76011c1fd83f71ab2352c6a3892386ae356a48fc91b2c7e246448f92ed1932246cb1f8919123e4bb414c824f112e361248fcd39049e359248dc29904821aec02381850d6e070c14a891b123a0fb448f824f048633b46ac8d531a7a170411d83f7003e351c48884f30076352c1ab8e1d1175247e48d8d85022634ca48ec91d1b2a094c699491d849e09446b0491b85321adc48c86a90c8e0a6435b818503860a548f949198d760fec02349159cf609446c24913a57207a2488c49d093e143c1a9490d81765382484c40b11765104a0b4907843a01aa482c2b3055e2bba481c03d01e5240617082f691f714442a248f7914e310a47ac4b5292123cea52838e91db336431f8fee91d7087444648e98c7e0f7a473c49d093e5aea470d459093a127c70387e71969236e6e48cf2919711a452748c18c7e330245ecccf1946331c45dc40b0dd922de019942090eb126c24e8873192621d46a948b589e2092cafc48af8b5e16c44578d7e916715446b348b1893a126c6ef8c931c9522bea508d68915b00941f448a98a4e14ac52a48a7885610d461b48a3a98238e244bc1131959224e0e194c5193d223e01b95fc8c0f0664303488b9bc2102c6ee48859a5e092c67e48818bd61a2243cc0f9280116de2db8de490eb39a412a8d7e90e721cc6b08d33049634f2439cdb11bd609246ca46bb893e126c35d838710e521be2d785b11c2252846ed46bb8d761ac4437855890e721cc69483991cad21ce1d183971a1d21be26284cd0936127ca53838910de005400e832d24ba0d5443988750746342c6978d1509d20db466c800d1a3521d643784651a520db46e480df080521ce437846502ee05fc1fe815b10e639dc6af8e671a52390c20581411a5521ce1d19449192121be4378e270746341a437c39d073e34a217fc19705fd21b60f98f5090d737f44d74869ab460954ace4867802a495a431c6c908f202140a5485788e620ba428d39f2751198621594b082031984080841e908f13d431f8cf88cf311cc2368bae804f0084013416d8d9257b2013c851004e22bc17188b305de21ec17888cd116a4c8c3c4872d1099009e01382af108d009e0108cf5004e05b442382f5119a1ef433c44db9f163f341258fac82db008426d884710a221ec0ce83090f121e043bc816d116621b417588c110ae23320b6c72d033a038c047802110f6090418081b7036a0b3c09182f710c622c413b88bd092a05b407a82972ba64a72431c12301c6023c11182d5010a1a2c5e0486184aa40aa42ec6110c8d181e07c8de889b7008412080e309b6132c42888b50c0e17e446582f50d9e21ec04292388c0f009c67a8851116a181c36a8679877e2312303c241116a59443c187fd0c0e17ac4664607916a173c336885d05ee22cc3038655118a11cc33c485d90da0ba446088e910f5216e2b1960a8ddf11c4377484d832211e4714484b87c2107a41cc5710ab5009e07180270b1622da013c0271072211c99e802108ea21ea013c027109520e601380e31072218c437885d092e15d436a917d26264cf43c4878108ca1ebc9ad931106ee0bd443c846910d604bc436845d10b60f84473940c907320e442688e110c20bd44c3486181c61b5491c93130f121ebcab8933c909b0bd44b248399072212e01088c49073211c3dec4732679009e67a87bd004e0084175883910f622ec4598191092e048c04280e3011e0c044b1483980422142013c7bd078a009a26bc3571fc5009e26b80270716213423d884b004220e443d88c1108e215e0428732909b0064265832d1051212e071884d10c621e44358849a6d621623ded3770f79211e01088b49073008446647bd89ae009c17a838b05d221cc4c08941137e25744ca87890efe20e425389a28ee715c4427476580be504a3acc53f0a7204f23abc08513f11d4636285d5056219dc99f937a8e2711cc933468f81621a3c9b087048b2715042c946fb83864a24288963e8de70f849e084812ad51b9e37393fc8ddf0494972951d2a411b9eb2285eb1fd6496a372c19f25bd198620e93a90c2a08ea305c2dd05ed0c6e236856f0635171e362856327750bfe04880f9075a0bfa2d6c47b096605c49e0455b88e63732289c5132cb5006e00d855a89bb006cb6444d980365b0a264c01b0cc1123e00d95288853006cb584135803604d2176c01b25dd04ae00d812a85af006cb2142c5803659ea154c01b2d190a8600d9262853b) (ReplayFast.packedGroup 6 0x33640c286bb0436011a0fdccd9030a0d5c35d804703f6086eb1f86ed0f321e3c67485b683f733643548499093a1adc3218e5b0c4631aa088c18506ae06fc03483230096126424e81fb043633641b58c891af607bc01d93e9186a04443c980bb2542101472d87ef19da0f5c6d288b086d7127c24d8389003a00546d7804a8437127424c81fb10e63fba0fdc18506ae012c05f86a9093a1adc0fd86470c960dcc2f88b8e83f702fc24e81fb04362e02199c1c52c81086e14c86bb105d06fe05f86bb0d52126424e86b7093e2e6c62681bf0be2191c14c882f17f101a60c2835700d107ee02586a90d6e17c4486864280d3061424e849b07260de461781fb18ca127424d849918c202fc5d286bb0d521adc0cd85f10c861fb428f806918c507ee24e849b0932514a0c2c1fb030906fe24c849d093e06fc626400d86b6138c00641fb8096126424f836f2969061670b818500960d54979418986aa0f7a0c2c1850d52126424e86b703123fbc32381fb0d52061435b849d093206247f786430096191c2dc82c125da368ca37806b093e1f9c703849b18622f3c582840b038a38445aa83e90436098626784c70a8907ee14c86bb093a20bc302418983120614716886f009602fc3548499093a1adc24f8261173a31342188c5d0c8e190c3f682c10532147c1b58c5b161e4bb45fe8e071b461b4c0cc830d06761e143ce874f0fde07ec27885dc84c306240c28e2d10de012c05f86a909321adc24d849f06e60da466c86431c0e138c31189b104c231dc2a6837d070e382a130c3150bba2034409873b0f920ccc21d4189830a012c35486b703120dcc321418980960dcc0c441bf893a127c3304189830a38b443780bf093a127c66c84e30c46177440786eb11ea19840c28e2d19b2188c0258499093a062405d8db883131aec04886e4830b06240258499093a385c3588fef06e6127424c8189030a385c3588fef06aa35cc35d804707f6351c01b83ed1c2202fc66c963f096a139c0f7888f037e325439e843104c21ecca0b8dda8d63062435d8047030a0fec6a3863f0d6106160c281891be2126424e87171fde21cc66c963f03e23222439c37300951c5e2f881890d76011c1f68e11009602fc3548499093a1adc24f94bb0b36192c1b58e0708162e9c21a83730b711ac60c48e1719b21ac425a963f017e18844478d72867b22bcaf8404b999e327c05f88730b9e0cf402593311969012e64f84f1017e1aec02383f907d6326466380370b5e030c38b83dd081632eca64804b19b212d4311889326b11c5e05f86bb008e126424d87bb0f661c5c40692292bee04ec336848c867b1aa424c849d0d6e0d547f7833d0c8521ce35d804719ce0fdc65a887506ae21ca43ac205193d211e0928d808df7131c2a1460588562fb22dcc0bf093212745c7842b17250cf624c849f2875081605f93308367188caf8417fa6520864951417797020cc45bf40bf817e327c445817704821aec02380df02b224540bf86fb1aed05fe05f85b902ee090435d804707f221cc0ac8915040a339c65a884709e200ec6a74177817e05fc66380bf0b7221d4442817f02ee081435d804719ce32d412a83f9193105de1028323080a0d5c01d93e90f1e1ecc20581770366090435d804702b2245444b85af07ba002419e84b519b232a430288bc912f0814673488590ea16e405f87990f1e225c442803b09e636a244bc875111702fc1028ce704aa3262442c6bb008e0fe465a4875817e327a439c3550d6233644738cba908f532465d891119b2188c44e46fb99e624446e445b9999e02fe0d982410d76011c2dc80bf1bca35640678159120502fe37d85b902fe081405f8405285233b205fc17f040a06cc12086bb008e127424f8159007a03cc71083f9017e37ac6b48de11bb616bc278803b07ba482c3c9832506aa0d5c3f38ddc8df705fc0d982410d76011c24e849f0df6056401e8e21122a3794445836906991bee2dc8d59040a127c43a8ced08160dac6a545b982fe081406f85b9285210122dcc6a9040a1adc3218177071f0904166420582ee090435d804707da1a1c102838f0b72062437d884719b258fc6bf8d851ae600e427283250f1e1e6445d8d77102a327a37dc1b3071e35a22dcc6bb008e0fdc1aa8177093212742dc88ed0d630d541ae88e08b7336141c7c189071e32d464883a119bd0e3e1c7963f19b207bc35d804707da16e435881891a0e384470b86fb098652a47138e070c6620cc45d46fb8b7206cc0c48ddb0d76011c1c78cd90d6258fc0f784e7096a081401b8687048233e431086bda6ae14d2358c6bb008e0d541fb88e08b730e3c66c83230b720d54a2c835d114516e61c7963f19b213460f78d5a871f23040bb42058d76011c34383fb02ee06cc1208ced108e34f20c4c6bb1b2d061635d804707ee385a0bfc6bb008e0f5c1f683ef10e905de2688e0109a205dc7018d6d04aa350435d804707f237c41d08d0082ef13440d98dd304821aec02381850d6e126c24f85c102ee58fc0e1829504760094343817f098a13e41c78df11c020e4c6fa417f8d521adc6cc417789a2126c24e81b31ba6324c6fb89191a8205fc0c4818502ee37e406182410d76011c35e86b10d52127c1fb8df1007235b444b836b1be6102c1ab93e90f1e48343cc87b311760f746cf84bb09721bec19e8b3b000e)) (q (ReplayFast.packedGroup 6 0xe242668db9803a079a6d8c2b7057a30626d4caf705762caa6d1c9051589367e246844d080936667eb91d891ff0bac8bf88fe9b2f170c2104d95ab5656a26c8d0a91ab6457a6c5c0d70315339e673961a9b0b2a9c65e4d8194860abc5234d7f9e3e0e847964d7b873645c26bbc1931aed06fe1cc81be9aef1b249a0402b8caa00aa6b9cf910736430a315c6c30baa18aa6b6c42f180d35ae2178a9a9ad312341f78d67899217326b2c453091935865bf8d5f971621645c149b3845e26ca6a7c4731a9d35666aa8e9f07263aa26aac3a1072a3d4a014c029080d354e23984751501353e36392e30945008e36380230951352e11093f28eef1ddc1024d4785ae10fa6a0c2db047134f603d83889a731bb40f34d33919e101a697c2db04ba1712695c2ad0572166a694d39f1ddd00ae091802a9a37015444a4d1581f204741d687189a1f1b3c1854d0b994232ac0f68c9a9a0f07b47754ba1ab222e82680c1c303ca1266650849897432e841174cf3a89e33ca346d39f0a1e1a341a84cfda89603b466f4cf584ee4e7c2124cf3a73e4fc41a5485190a209da2bbc5790aed22863648677267e4f32437c8a110de2a3c2358c3c99db59cc1f887b899cf2c2c58284771491337e0bc807d03a9336e2338475149d32ee2398cba979b2bf41538bcc99b349340e2474999b61d22667caf705462b6a4d8c9b115ed331e58f842b165923d624d88f4838b07146fd4cbd964211bc5284cbb88f2294265ac0391ee9255630c895492bf257c2464cada1ce428c0f79162995307c40f9907c934b26947c54ca38606062a64fc5eb2ccd326610d80d50809325626683529923099467c4c87850e0422635c2bd056e29fa632c437295d317615e82b717e9142618a8508986b2bbc8be8b0485372b14577829b15ad2e3636e86430d722e325e7c4f906592ebe582842b16012e9e596917d15f92e3636e86432d562e325d2c40705ce233a5c6c6ad0b712dce09f8fee95c309dc03093a895ab079498e81e2805300a42024a698c2204224e0cc5f26b62db24dfd5e1183126f630d8292928f251c74c4989824626224ddc61b052d26de2ab83b69367156409e49b188562bca1f2c3e50919198e33386630eb126be5b08b6a9213144437689089357005419e49538d9a1b0c63f44ef89de13ccaf790da85c30b843318952934716ec2e184048d4f1ad43538646933f143cb44499d81d600b24cac6ad1329266e1628642932f10bc63449958ab2186a4c5c669218904c6098818b01a60b822bbc57709ba55fa48fc01d123d261e7fd86251ffd2606023835092fb1bb40f149778346056a342c6810d0925d6858908f049a40424b9d60d1d3525c657794f1160924ae857892b209917b630982c10bd925ae36b85b692d30a8c570496594ae2bf459995831659258e24c81e8832b06540c889de92c30a14102495d83520b2c141818a82031d4c08040dd81ba00b24abc95718351dde3bb8619027921ce6aa88732aae434226bc4d71f9e0d6c7ec44d786ba135a4acc2491efd255e2158c0c92ab0d0c28e49538cce04f24a4d3dd1979251e74881131d4525167e58fc3072e3f1a342c6850409250e7e286231f91250682c9062927f3df47c183931efd0d3e289834e8c37186c30b813c927b081c07185850b021374aa549398aae0812499c3f70c9124be95985069257092488c492794be2e645ca953b1719249631b863d0409248e1ad8e9c923f009408446058c0a2fc248ed2bd01cd246e7b7835b1e8d246628e820a922302d41ba490983d204ac0ea818a91eb04240c548ed876e0f4a0f5c49903d504b60d1812d02b5239e0bd818101b9238636b88db84161a2245ec3f1083d22ce6c4859a916304d422f445b8992116a286c63f0a8e0b34165850d2c3122be0d5841e91475a5c21d48978f8e10ea449c4b50475223e2178c6c9117167cabd4885ac6e0c3243ac4c908c121ce6aa825504924532437c47708d22a1a40ac6470c1a08ea409d3b32779203e21a94f08fcf0e0433296b5076d1f2636d847d09651d9605282148e2f0ebc95b46ed80ba01640c546e7849a535235fc38b0712155c22f46bb8c22192a35bced51d9a044c7564047808e1d92358c047271d144e02385128d53011c37345dd808e5b1a087c047021d171602392c08b87011c2e145bb808e16ea2dcc0472cb916de023968e8a9b011ca63410d808e043225ac0470b89127e023937281ab011c06a449d808e4dc224dc047252112660239288887f011c92d4227808e089a1bec047243d0dae023916e867b011c90b421b808e4852102c0470d7d062e023818a83f7064cb5b92ae837f3d3c799839f1d3d061602385c329c504461628646817f011c3b2834e80d300cc0189010809713941924047808e01a41aa81850646127c24e804b0fce38e4a2c80be80d3011c0348d84817f243466c4047809624340234069840a0612023c11100d2102c35d8047017e33b46e483ef1a2902fe0c2811106ae01a420581bf19b202fc0fd8d950c460cf20fdc18502220d5c10241bf99b21aec02383ed2c7e06fc6bf41118222012c40a8cd9030a0d7421f8d77037f061405f81ef0ff5044624f804b06e61264a5a4069830a012c24c849d06ae06fc034811118620dcc24c818506ae127419186a90d6e33640fd94a70436190c2028c6b01be188c6e48d2e8437) (q (ReplayFast.packedGroup 6 0x537488c4983844644624a0c2b3056e0a9c5b748f59a0e3b5244ac5711be1222637693288fdb4ca400f84bc8e2b47d4a8a965e8dcf16cc2d2430787860c1a2d9d22523ea107420f85192a29106e1ab8f2086d7184c0e643178dba16da082c13f03c64e7c0f281052d110c1e4a08b0883af362c11e40e784761d4c68140c9aa7226fa031d5ad061a555463e405180a20c1416182cb0be2014418282cb01761ae4183806b0fda087a028c05119820144166826900a20b3412080bb00d60da416593a904e60dbc1aa8e0710ce243420380c9078a380c2568ca3043e16ac4c18faf040e018c9988dc4819302ec035836900a20b2c9d48e0706de00a41668867004e243465180c90b4216a410295331329032670b821e80c733446d383171e8e3cd4373850103ae1cf2028c0bb00d60da4013890d00a20f149fc821f127a018c2f885eb1c8e0b0c44a84dd0cce0bda031c0bb00d60f1410f86df06de381c4868e4b2ce6190c3068fc51c05014605d806b06d2381c48680510c6e18f42f885e50bde0b0c031803d253e3ec4a7e821f294616841b58d1a80c702ec035836900a217c416193a90bd618f431b85cf0c420dbc1aa8e0710ce243414c841b043e162c1dd85a11c5a391c3278d2f29fa018c054802f01ce16cc17b89351b8a20a449f8d4108ca3c641248283019207bc6638e73136116ce17491151111039e66889351b8a20a449f8d4113e24cc479a83ed2c721d1439f87150dd6039c297808509fe3f3a20dc5f1058617bc0138219127a22547e88e47099216ca028c0bb00d60da41b78e0710ce243420d82c30b264ea410f83d300a2385a20dc2c104d2243405d806b2a960da41b78e0710ce106c10f83bb0b525aac17889a3089a37840d488f5093602a220dc0bb04320f4c0538dd51ef2106a18bcda7211a42cc83e8501062d075e90181d69fa7451c834824921953dde31e85bb1eed3f4610f83d31baa0ec43bd89249cd34ffc7344fc58176381c486803d04da4a84052954b04293f0e5fa852917e53c76a25829686a33c741a84fbb97ee2fc42348bee9e1730c461b8469185d23d62028f0b091a367c47a4fb5a19e41ac124914a9f63018c02a8e07014a009c14e82149f5f084c95089a29f5357149fa4da79b4e42e2373ccd11e6a3d1c39e8761234a07bcaf986e722493e8e05288aa92333fac48c4f9ba0123eec7cb491f923e0e2a09ac1351a793e0e2b189569eff0bc42464f7d8c86170c3ac4f79899a4a2c4554f778cd624927afc27f05b2062a7a3d0f521ba49947cf4da7a35646548868da720ad3cd671181c09e3b49cc2894f1982ae05440c5444d880e113420248f587c223d2788c19b10713c2e2f884069deb1ad44ca4edf89864b0a763c23d2aee17126c5c0d31b151bc68bc86f122bd14762bc851c8b6b1b7c2da4eb3859a0b0c36f8e398c26190a531ca6314d62984b1e8a668c8b1ae4355864492ef04bc4bb4e0d9c1a38e24bbc48312ed250615a8ac4853f0acc14f493f927e25041cd83a120a527c64fa842b13e13a565db842b175122560f088948d7b139c35e4e179946385a6a0cd411d2a0e4c1ca90049d2b35048d4839b1fb13a3e49c83869d0b2b0ca788acc9cf72e4ca788b7c9cef3f6c8bf4e71824a259a651c405080e106c22494a481af035c0698ca3047126de2cd89b7158a14a45ca49b78a5a595a226c44d07d1053e49c838c80a748dc92c93e280a300f4031805100a6381c48192a1004e0b0c6d9861329fa053c2f785e50542346c4db8924829f597c27d954b0c8622541db814f07fe172c1f483812ab139a6a3a82f69ccf55dc2dd49398aaa24e244ec89d09ce4d5a6d1cda3120a0adc5be4d6f87860be46b78afa9cc725ac1614e5d8cfe38824b1c5b712c52fe62158bf89cb7033caee4e578e3a22e2725d54b0dbe192471085b70585391e6d989249bff0954a1b4cff99fe0e846ff4e43a3de3efa71ece3d22c60d5c8b54e3d86b60d748ac4e238076388a706c52d1c1a307271cce0d15f138d634a93449c5f05cc1db4e2dab1a0e2c1c486651249384636f83d292d325a45e641d183a2384457c41d1857a0742714c4cd098a1512713c2b7184132d601a8cb49c4700cc01b8f7c9c431ab435186428df7133c37d4e1b805210fa68dc02700c6346c09e4e179baa0f4a454c8a9155e14b45294e1185762cba62ecc5d2c393836295852715f5261660f898517b5382e939849884131b3c1044e07802e4a32701c407080a11ec1f44e018d9223626fed0cd1bf34cc48cf4d41a32a431c99890c7227609248304879885621e2104c2bb041109d60cc82748b8f11b42e3498389aa260a642c5c91a81254e36589528fcf15fc3f340b58b82321202fc05f016912660e184989bef1b2c9f34df58176585a13ac57104e937ce36592fc9be311d4a4d467d8d8619f218bc317254937ae30e95109bd30af45074de78152062a421c5b1108526ce10e8027136537961388de3a88a10126f0c405080e120c1f44ddf95ea2ad4571954f15e1377609193be9bb7376c5c282b315ed376e15782b715991d9e579833115e10b46a38876705a100ae60d8c190d8600aa6d8c2932ac607526d4cdb11b51374e4c582f6937b26f40da828e874b0e94aec84a8805756546038b4918322f645fe8a7b1836180407c8301005537360728a729b930aec5234dc3870e) (ReplayFast.packedGroup 6 0xbda446cd6b1fe210ac542405580aa2232476c8ed07a914568fa8dd50a2940cea82815a8ddf0f5c3775031915211e46fe502f88de11e460a502d88da29e25d5c361275123b61b088ec95972eac565502b85b20bda408cb4f26b6300a24dc153029a126a032c01700c9076690692031022442c0ec90dca04f0a0416d8204a04b0c0c11b460b85ee0c0c30550239e8e079a305c18b0c160812679c27719e503461ff80d107d13c3679e824b1e192d8e539846f17dd2d862378c78935f26bc5b08b6281a30344203446382f2118a810c69525f529060428a40a03f2aa423c8c7e9e6f3cdc9988ed68c5b1b34316500994aa02144f1499b8dbe266a7f2cb2d15fa53b45994de78dda0a0c6f34fd19a3e26ec1634e4384fe0a0472189a1031512e625c88b69f8f07bc77949f1877227c2757c1ef1d5d35ae21a8d6a8a2b4e7c0f1851500b20eda7d7c87917d91d4e3a6875308013dfe65d8ba6947f11dc51f495392a61b1c3688c829ef351fc27881c1285e22d265eccdb19792ae62b8856f15711e4690987909dd715c45d941ab80fa06aa721c18b05be075a716c1d5052d382e39b937a95af382c0f3427595ae2c1c5778275156d385e7d8821e9bfb4f6c5984d6d9ada56b23bbc6a50eed37a629485949bcb14a491a4da78cf22eea6c8c12f08b9361612f8cc88eef1ab435a877681b30364afa4d7f810a02ba3bac56f0ee935b6983859484771ab435a86b90eed035e06b823a9ad30e541d091ca99bf28e40428aaa98f70aec63d4ba58b360aec5bf4b73856e0af460049b3a4ea3cec1d18e9a88c7132423149ab948e02144ea435186a2007400f8da69333189c314900692e717044ad495590a61eaa4a7c4cd290124466f48fae9197106c793487d8bea12fa3c8c3b303151bc636496be8c2b0ebc414460587423cda2fbc473004517a60c08cde81e303c42f4839f0742460a2f4cfcb073a3f1a299c4771195105e30283e3886a35b2054c3e30152169c10c939f082e140429991eb18b914ce28085a70152086420b939f020a0f8c62e95cf085e302c15b8b1c8a0335fc74c44178dba335493f85b71a010f8e05485a706ea0e4610c939e870b179c2f9813c826b101420b8f78815304d405486dd0b4e33541a2d27f0b6e06ee7fb8648826b02a42d38219037a3bbc2d381350c9208740dd83c515de275c9fc85f10bd629245628863161506ee36e85a70c961844324821d175e26c41ba83bb0bd60cbc66388570d92277c55e8b0f133255f498840a98376169c05483c5103231741a291eb077e0d2a1a2c2190376206409f821d0b4e02a41e286e122d23bbc7d78c5d077e0d2c4b98085085e29320ddc0a90dc245a42d383c504323bbc0de821d026a2c2457789d7156e292404286cf129e2662054c5a7043202a40dd834510323174a5991eb06960ebc49a43459fa22dcc40c41bb8b4e0d5405482190b1633447778d6f1032090409f8c891bfa06ec29985011dd506ee3fb874703763b52054c5a701523bbca598f26826b3c7c1ae8f2a8153169c1aa8219015204fc3c840a98b4e04d427d81350b4e0eec2d4837506aa3bbc05483e307220ffc67f8414815304d405485a7077616a41ba8eef037a54bc67f8c89082a0d14202887d131e122c1c484df13550d162d383bb0b5216841ba8219043a009c1a2895510fa1f541028777082a24444af8451070a379a09ac5a706aa3bbc09a80f11ab642bc1ce90aa87230e446ad8e42826b3bbc1aa858b07f656bc09a8f1e87c7322437840f1a2ca45841d18fbe81d7144c4d940a98b4e0dd41aa83bb1b2202a407583ff0b5233fc20a882881d702a42d383551b223bbc13785f5048210041f082ef201236148b040a98b4e02a427d80a90b4e16841aa8d9112aa0dd41a285a9043a009c2f480eb01e203bc01685f70c2a0f8c1788d69030612d22fbc13d2a5e0e147bf45e99bca54bc1748ba48153169c2d083551b2225542fb85e907f60fb40544d918b4e1e467778c891b2102a62d383551dde02a46c88c890d725af209ace2d1c2e0c943c886eb0a6614047f28f9c81530874013813d0b4e0eec2d4837506aa3bbc6c88c89068a21f405489392a5d02a610c821d004e2444a978043026a062c03c80a890fb087443e501992b60a7a6cbcb0908622c02214c99f027a10a46cb50179e5e095475a4de9856e37a280ad091048e42f2808d10f2146092c8b3441b88363c7a805c98b0919402699886b69a0f4ea46834ff78be20a7a7f8cd6b15110a7e4a0829f281d33fe67f80489e8f007c7a34fe7810a3aa220ac3e1082a3a3a7f2c3a121d92f3631394b892d32f3415b8968830b380cabb81849fc72c2c5d58b02869701841a54fdf8ade156a7eec50f13013b8e0f68ee29faf15bc9c14fd591ea3c9a30dc4f72545145e30d82948697509c1a5944f0a2e0a527e8cf271fa23baa7d8c5871f613f460f88f629f9f3c9c7e2ced503e63d8a7d8c0a704293ebe4f182bb13a93de62028407082a575a5d7cbaf086a10bc58c4f47803a04e43764e6f8c360a42725d56d241d391e76b81ed1dd938b627284eb230d385e01c8eb48a8713d42a14df1a7521c526d3c139008d35060cb8e6e912f1e4c31188969a3732042188c6c9a0f5454211499d81e226724a1c9431f99340e1d08e9893e34adc1ba49bf8b3610dc5664995a31242bc12a824b209a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44744d795170ae2213a48dc21d0dc6565414c8283050a062c6b28f791342444c2b49517109f213c7c1444f843a32241e6d0cd1ec907ae10e81eb12ca322465d90cd23a507ae10e80631ed63d84b048ea5135e545c0e1839b0ac659043308c5e80c74264aca821d156244a4aaa802b00c61e143c48787103e1ebc40281eb0a52407a0f5c21d1f7240941bb8df321a100fe05e80b7007e214409ac21d079a1b8c14c8fef1c36437c6879113091a585c22883b1089e1bb40f5403f87822e6410e8851026a11945e683eb08f6246c01f832d0986131464c9023070e21fcb09839b1dce3b4a01fc013002a2b5c1c4887f007e584a64cc4c5070e3d4248dc21d1fc6246c6ef8c990ac62cccaba8b1e993308745978457aaea2c6a09ac457065a004c00a8c99026a3dacb048ea50506079c0c584cd21ee3d3a09ac21d21c23ee41c584cd03ce04d222bc27309861314265832b19e6035464c900508ae44047b08f6b1d4a430c1cd808120be372c8e44c99843a32647b08f6b2a1e365c2b18dfd1ed1326610e8c9899e709cc679900521ee44047b58f592c123a948118081087a0b42880c21d1f7243868808479226a442c87051358a5a44ce2958c82a00b34e44d14cf3843a33cc87b90051ed640c67528f4f87363d3a802d0311f7340141d183971fd933ce139821d031617a41c3843d19323dac7ac82d101023ee264cd0311d4e0e8c7b7418588f632640c24b99a73e33ca5c7cb931732566c9648b8ea2630f845534d438d4a350a897d40117e13e6e1cf8f9a83d7081414281eaa25b3bd414b512b89ee0cb2894cd5329da2ac2802d1cb07324012889d1d722263fea7f4c3971fd13fce7f9839b2371246e48d8f64a24f2a342188a84a24b184478351238ac63a5268bc21d1a2d2466344929d1231448674b80811e35447e5cc85631729447610e8f651bea433201fc39b007d446e1ae8ed8a2270e6c8df4f33954e58226accd591e65444627690eea21714a4624510384820bda875c3b100f643ac4d05101915229245468529151518be293862e90d321a48ab90db049241da277c4ef24a9051e9bf8146a1fb4f54abd50fb97e645f461f50f9988645f45fb50f780f60e2a846d08d1e5143ae22c838ca1832a248be8a7292c3084c4b04a6594ca43aa787c04928d2326a786d68329ea3c34787824b06ae3d9a5e6c4ad0dc52256860933d148e2ad444a8af88edf24d4a97876f179a3712879c1ed21e53de62288d3c9ad335a41cd919499c7092c7bc4ca7891a034264ac01d1929326e6538ce3125a326a06cc0d907fd41ee2d282151f62564a70dd07b1a1d06160c2840491e718fc70d445780f6115c4794dd7a7fe375a87ac62923a9176627185d8a1df43bc86b84e921b143be27384e309c2436a875ca6b08ea2eea787cf0f1da143a65c3882f176d439659c96411739438e21f8548a187430c80050e1951611e46234f0f9e1e092c7a450df843a343c751907b23ae0e8c8e850c3a3b60e6c8e250c194a22af457b90c3165141ee83d94f11f85343e4b890c116562bdc5948d0f0e6f149c39b50c1ac1e53c45798afb1c1a52b27e1ce0d1f8541ee86e90c120f543762968529187d43469ad8b68a19b42cc5d394f10ac62be2865cb070ac62c2a864ced506b63b42773c1ef07363b9a2ecc6230bb143162b18afc95972b1c5698acb159d3f8e57f8b071fc62922818d031161611e452450c38ae24c22860c52b188141c686a907104924542844c4a108ea42222c6c58d2a5942f60cc8197141542ce5948563165942ae2388477164128fe51f8a388b272b0c99e8acc81d703ac2c982cca143115c1c449a3ac1204d643f83a32c2503ae13482ef00a2169c1ba85a90b4236cc4d184fb078a101420382f1026a4f44467802901d54096b3b8c4c9e673cec799839b1d3504069d48100976b11cc5da48ad915a0e32449d0251125427e2c383d2a13b0534079428193160a0488a509b975a10ac5dd500ba0160bda6d3d1670496443a33cc6791b4d42662488495092e313284bc5d5114106ae0d5965ea12b0bbc16640ad832e02b206ec12b01b941e62368c0e976b119c60a46798cf2119c5da4be18caa2f8281cd07917092d8665d903914ad2a9e5b08aa7155a11b4551484190ca05944204ab1a7722ac423a8c8094cb11cc23c8a64a127067c1d2503988ea2cb26b3d0390b350f9624683e51acd424615b9620a11b3da40f98ed691cf08544738764a11329ec2338a78a10f17a43d54b6188ea2d82697c6a31a5d0bfe21782fea1071b4497843438c320d0a4a9c4a112a51aee36f86ba8143028410a508188ca20a2464c027043a2322484c1b5121133f60c08cfc9a2b10bc68a450d89ea1432395c1910e5526e64dc942c91ff0bc447f492f886a24ba697c6af1a5d252614c8948a0ff0d9c21141ab82f206040d540e9802a4e42016c0ed01d200b283ec5e90525185e26786172ad941ee63e94f1183908ee352823aa0f3067c4f54d299a520dd2831c367076d416615b8b4c937f35bc4df8e849bdb11d46f6505585220a3c829c6a52b8d41468c291790c46460281ec6cb0b2140e615d8a5ca06f0aec5c3403f807e031c7a54b6188f22d821a1c343083940be7ab80c71d4540b6817902d1501395e369830d063a1e140b38e56a06b084414b4ff19baa087a6b5ce931d220954755493b9276) (ReplayFast.packedGroup 6 0x10d4a3e40c7818e134464d8183191a32840e1850d1fee100a64dd41f1a16031c64684d103061aac0ba86b919fd323602483f1287e3234a23821d283e13442a491e50c42326a646c3f30091031ea0f8c8d09a2012427b941f065a0fac1fb8049018e330a67fc0c5096610845d74cb187f20122268c04906da0dbc268943519573d2465544d180920db46d940498092134469a8cb089a3012467f80c51b1e0d742688ca099ff33fc0288c8c99ff33fc69a94351e913fde1828f0f84d20b0a6c7c3a11b1d34d669a941f1fee0c1416182cb04ba18847874ff79a6a1aac35c8cff0c8e3d2269ac305118233fc7fb8f48911334d44444e4b8a22392a863c6d32af100ae10e8549005541861e780eb07a53296652802a9bfb37f45855007806200e474d4ffb832633ba7fac0571b5d06ce2d881b292fb0a0c4be48ef8d9623ba0fdc12303f60e8cac74feda53a3c1a29ac4ff06b614d26d0c4ed1b413e067538d6986de4bca69dcd3b07260e6c7ec8fed1ad213b47fa83f91f013fd67fd8ff507ee401a7fac7e10a960fac7fa500189da43ca7f6cd3b072e0e6c8004d699a760e6c7ca4d3b9fda0e8c8e28d6907f241847f683a3238a35a486384ed1a760fdc8df91cd21e7152c3f050bd8b420f5285cd69d244134ee1f591ba8a971d0c3f7874504aa16bc2a58d3aa143029c8944131860604c2833c6db20cd3b161b48ec482bf01640af4bcd8c322f3265ac3231969028e051966aa0fb066c85e407b80f64282697c6b31a5d02862c080a09fa333e47e84de7860a379a4cac24113291fb63f6920ea0ef558c83e41bf88ca06fa4dcc04713710526159814888d3194c23484408e631f5c92687e306021cc410780f526d941d6160813ea0e7069c836c47b2cb1419e32e95bca0cb05948c94145812204941bc81450e4a1ea43e583ab0d2a201a82ed0c3279d416e60f847714f9339e6d18ce6a09f0d2c9d4501da1e642e27c2d27f19aa15623fad0770fea416c1d08f849d8b0ebca6b47f58fea24347624c37a45a13623fac7f51f0923ae6198563186d1fd680e907711d618cc39e879920ca41743fa83a320e51fd6762836f20ea13fc3fa83eb20da419c1ad840b066e0ea4814c0bb07a123ae762836f01763b1480e907503de015481447f59d8a241c475805720ba0dbc3fa48eba09e41743fa836f209e417447587f4a09f0da448347f5a03a416c486907509ce162c1ac904f0fea56d2827d01d121a41d40f98051209d1fd63fa87952865419619a839b20c945c61218fbca0f70d1cb66428f82f605cc0ad405b8b4a3ec402d907a8207040c147516f8986079a8b5d2a3039e39ba6e4cdc914a9457e36e8646a2af45748b083ed22cd45568aa8b8b05ea29728aac2f105de2a028a9cbb7043a27d25f0cbe11ce5454662c846718bd453e233846d165920563a68814995332a4656509d9d9a356c78f40cd819a427206bc4b501ad264e067826313264eaa8a6ce3315a5452e15b82bd17b94526a518648808b001c0228201040e079a48dc6ad0d4a126448d514788723d8a8a2c3ff220e100a3bbc7770839450e2f48ef50529450605d8efc86c7143c1b185449f7b3ef40409156a27f0b0407d511d86da447289ec50f24092b4632a8ad0a2770d541ea47018e0222fa0c3d427273e061a89cc3af06e944de5bb934b170544d6a7d84372a3124261088908a25341ec6ea511d89ee23ea885c5271c15436669e815aa03315bc80c4b5d8ade15c45ae483b907618a431390d8a20338e416150e1826e262c8f3818a9c8709a40ad40d79c86035a5fdcd4117f529a62db8a68a1bf12cc37083d0a1a3158c6f450cd8ac61652864c379252d430e3ee8167261924762d880c1123942ae07c842f2cdd34560488d14a0bf03e4217811ca04b1b142b193e2a04715bc42d4e0b8576382a80fc19708721b3c15d967927e90eb60489237075a1c1280cc091032e0aecaf59005ac161e2438687af29e602c26f9c6d1260a37ca7fec36d0a893fce7f986d12a913fce59486cb16553f8e1b3949c9f7315c491a809924893e0eab182910b8204f27a4c3051031080e2a882029dcf09c44804e53a03235ba65ace231969386e15993d6922f245c9914ddf812e4c1c9894985930a29f26e5c5f5131d33ce679919c9acb14fc00d4cf399e6554c8d045338a6629445968b1907c242aa299c53308ee11ac58f83e1164d14ce5268a5707c214ca687d1fd015d33ce1cf839d1ff932ee32085a30a91326623f93028b5b11ec1f085ad09661ab4aa24bcd868e108a4d0c42f153d25961ab8f4492370a140f24145832202140a2484f95f2394c594444fa3ea25f40bc965e83d73dc41ad8f48830b432476c4135abbe2a32031c329008500ae177802a807f2ba45878abd2a9e2c82015c25d0596085c428803f077a0f1c01584fb0086085c16582f105c6097414c8375273e04d401080632c12233c2f4912c826b08744b28c89219a32ec49a88cf23a500fe10b82cb04ba2144015821705e2087405b80bd026a0f042038bcd030900ae10b82cb05e20b8c12e82410532087405b80bd007e0f1c1de8bab2b2a42640f58465091a0fac21e884f089e3d944d795171dd615c497d802a889f0a642278465043a246ca8b85630a52255c4178c80923709cc14c8ea3223a020414182d103163de47f9484f9ede565414c821d1236)) (q (ReplayFast.packedGroup 6 0x5ac73284f7047505ae4518e5e82c30cd40b08169a3c61a942d64161a0ce0cd43e38055092e124c0b0816902d612542128c530746158c23d8c4f1cc238ec6c3821d217228842d381510c33228c73e4425892a0efc1e084250c3228c42b18a2c8c3312540428aa10ac62a72212c47f034a51d435184b28557125c249849509220aac6308c4b077e0f046318a290ac6021463382f515310aae19a82ab084a16bcb50841f083a05c4352861909660fe43908d311a9200cc3db8d931a7e53dc69b4721ad421eec3a387e11b0635d44518c9d28523632212c4251c62364c20e8dab0c324a2c662469b8f421e743a3920b2d420e8c65f8e610fc20fe46a842ab884a124c2488c3917a25b3463b84390d3638dc15587a10f3a1d1c90586332d4235f2155c2ab087205840b48d930e424f7a20acc6d1536158c04296a2849736fc70487c70f8601546b883a31c32092c70784491b8e240c39e920d28720b3c45a8dd9288a324c9d483af079e12b420a48b580aa35c43e38dbf1c12092c70783a31c32240c3a187ef089200cc24b8493092224b445a85631b4231d462b84ad22d20f0455280851469368602a85a71c3e188c70a49038fc20fbc6a2424b8746386401984932d4242e46d08d450482092c6ec80cf02b2240c6594dbf87361f1a6c9c497092a54aa696c39b07423822451c49509220d6c45147c78f864bcc66e47c38f861f1c71280351cea01544108ce59d0e0dcc66e47c786de33723e1c35500aa12542488ce506c20db41b78ccd0f8e335c311843b0f861e646ce83a31a591f1e3e3879d19ae125424886231b3a10ecb4d8e308f8f1254248920b0f8e5a8421d86231cc934b61f58e3a99cb33941b983a11965339667283a11c3d33961d0805506aa12542488cb306d238144518e14997f361c1f58d7c92670e8473a400186aa125c24a8d1324365a8400087b5191e1e6c1b483391a11228e31188a31b39208624a84911041225e65f839919a508ee11d91e29067488c6ce482186ba225c410454b89e2152a25ec34b12c90cfe36f885c80ab015474641d5879e1304256834e80ab01546c941d38b4e060a02acce5017633946968055074238aa02acd2d006613b4a14836f1d16074c72c83351c8a075402a8dbe83ab13fc24b849503de01348f48833067d074e1cd8d2c82a34e1499a8116821f0a7c07d8d6e80df02ec03782ef128101be17482ef0786184c10b84bd0346087414c806f1112392c3f6815123da5414414836d04c101be05b82ef05d20f0c309821703460a64087806f229255b2037c1a305d20bbc1e180ab02760a6426781d701f601bc0e981f31d263b6c1d189332119074e76c8ea71ede3c14276807303a501be01080ab027633447a38159008607540378f4903a73b648908ea70486074a7a4c1f31d263b3c1d08eda9e8f0a644d9908c80eb01cc03a91409c4f0c54a6c45c985d2075a25ec29905ea3d1c10e81a31c4e1eac07f81810c26256c10b82ef05d2075c25e917f04c217241de836d1ab20e1c24194749c4f0a647138ef09e8f0a647774e27843a07442b182bd1c4d3cc615b8bf69e33087415b961e9dfb428c1d090ae92cb47ac77e835d12c93bf6798835b1e710d36023834c91af235c4be4ee78b9e5aa2763c2610c1a457a747c0472939399e102865d19552e263628b889b671574a9e4cad8a52234a2a7c54f0aa23bf2654d1831f960e648b949758872449a430c97510c21fd41248fbc90c3092c43047f98ff24834a668ef6934b09f4642497d995a32a480e48d791ae25f44d283a121ae07c484249a59f2a07c47c348d791ae0e844d2497d83da07cc7d283a121fd0126024897c80570124015449b8092126a3bbc0490eed242602489089b63012487040d78092035a6c7c0491ebd113e024844e92c301244b04d8b8092409a69cc0491a7123ce02488f29a8f0124871479180921e42214c04908510d460248350882b012420a4d3580923dda0ebc04903ad342e0248fdc99ff01247a3414f8092053a665c0491b15330e0248f18996301247634939809224e2655c0491d1d32860248e6692c701244b14c9b80923df2646c0491a8d1a160248684930301244c0495d809225721a7c049069d249602489248ddb012437640bf809202fa023c049008d1ac602486b08a27012428946a980921aa24dcc0491371171602485c48b8701242e145bb809216ea2dcc0490b7121ae02492be8a9b01242a644b5809212d206ac04901a910fe024843e844f0124113437d80920df219ec0490679086e024821a840b0124102418b8092062a41dd3c107c2589a35cc0492aee170a359c2510fe91aae0ce856f0122401445f464ba67a345a322d61b161611cc582450d9f86383457744d1857633ba1b1d16907a50c16b039424860718449e04233802e08cc6d8423f993e17ac32e865901a1060e27b836282fb084c9944175832e4b54b3740c79076332c85440c586da142a032c57d213d01262868049191a32aa024c1750a1a031c268804903060c0c35583050d72192c1f583f7084203147f784850176512403284c7047e21ac322850d0d6605f4773486b996205d2322c1750a1a031c024886b07ee1912435c17509a201240c186b907d6121c2108fef018905d664680c70a1a21ac26886ab02ea031425994b2991b143406394348a1b031c6d94135826a) (q (ReplayFast.packedGroup 6 0x8741ac83bb083e28620b0c00b0876021401c83a1068e012c00084950922116c013835914560f541aa834104ce3574720838102c23a1c27a823a88b7002c01c83a10176337221dc169068e00e400580010d3a125c24a849115362a4c44d83a10876273410e83bd15522a241f6939514de14c455585ef2d9a1ee483d83af08c510ee005803909220d1c1d084971526125454d804b015610ec1ea835506823574720816119c910ee005803907420e541a38491092e2a4c1dd841f15110d6624b849115260214511434782d20d1c1ac8483084b00e40058493092230e41ca83a1083f39541d78e4106ae39d21acc04b0072002c24196ad07423574720848b2d5a1244249849518c20d5423280010b9e1a5c3488c7907da4894b66867502c22f449f08c76868f125c249849118aa120c0b442678072002c1ca83a11ca9012e0258168849716b4352824a82d71074829841e82d300e400583a1073e39fa01cc16b000205a427c803906aa002ca2183f704ce335c1ad8cb9066a225a133c00109f20d54a218ccc83130214519416b800205a427c803906aa1254248816b121a0fc489583f7002a00640c485f10c7e18ec31a85e50bd6053c49c93ff09ba0aa41c588fb20f6099c6368c691632158c7784267a7ee0bda0c4c189007105ae0b480010016099c1fb839b02d5099e000826707ee39fa133c3991ca905a60b48e2484971a8c41d416982d238641d1800a82d3389401c8355001605a410e8d2d1966473c12583b12b19092e10e8355239e1dec02b8e050002092c70f835b1c29092e27a85a306fa07562a6854680af0ebc02b81d482d300e40b48cb306aa40a20b4c039001638541cd8e09075e38141ad824b1c3d00e601c8e25001600e41ac8267068e109421d83bb02d2124c2488483091631e42b18c748877109400583590072099c1a38491092e124c62a8e250746120c70c442580160d6401c8267068e125c24983b9078a1224712832b18ae158c62c43479a8a0d1c1dc83c7078a125c249842515222a5471283a30ac6386423e8a96884b000424b8141010a386451286872d66289a1a3c49709220d1c5498085144602ec6594347877600042488347155238941d185631c321a1c556434787760ef400084910282021470c8a370d0e5acc51d426786b2002c24b8493092a12441338c2f1862308c1e08a15010a2a14195c47f025e06940ad42678072002c133832b00160d1c1bfc497092611ec5438c250782021450b434786560d6401c8d450002124c24a8491151230e41f08e151c1e5a543da87c5087603940898d8904d637ba195c493092205a42438483187105a601c8e190656002a01cc3590002125c2498495092213e401c816908ca109422d837f1872309c618896f2d8204bc26c82a102b60d1c717437f88ca512c000836106fd116e01c944b092e124c24a81a502b604bc22d836107724c0ca028c4a88b700042498495185e0fc465b9168884b00e4232944b0002124c24a8335084a06940ad924f025e0ee445e8c2e884b0cd401c84652896124c24a8491084a30e44258c30884b0cd4232944b00020dfe45e800b0d3a1254248909907460eec1de8c691456594c603416980020fdc00084f92892334a01cc00109f2002ca24816906c20db41f88c9719723314b4c803882d3000427c944907ee0cb41f8801902d2325c0a08cd282d300041fb84f9092e124c24a849115062a245428a8702d20d1c19a845a86b300041fd835886cb13d489e4359801600041fe826686570e8c71242679c4a0e8c70c424b921a32ca01ccd9d19ad002e000803919d6002c1fe8d04801700e4675800109260d94684832b1a260d64005826719e233ec692943280170d94684824b06b20cac6898323007233ac00084970926125467894330f1e1e943d9947107b20f6c67d84bb00163a243a9837f27fe489468683af18950d961b287990f1e1e749058d1906ae00e46758001092612541fa8d1307b20f6c25b800306490d9601c8ceb1b2633dc75c8c8e86b334641ae8d2306b2323a195c03919d60fd4000424b807233ac025c3fb000100e61958d0d007234741b28d05073a349a01cc3651a0a00e400083ed1a263464b4a920b0f26012c6918d2709d60c941258c8e80970d74025432b86ca0cac682441586ba1394b52969486cb000427c9449191d0d661b28d0d06570e4c69342ab86b205864198ce880ab1304256820480030584693800100aa0aac68983eb1a3234741cb8d0d066a34244518d232852323a155c161055633ac02a969f19e10aae0b08d27000201541558d130b5e0fe4b508d191a3a1ecc339880d0bb2358c69142ab87e600060b08d0500020584693839d1a3902fe1aa835719ae32e41d7850f1ef202fa000c16100aa34140008ceb007234644108d23121a323a000c16100025a9a125c35706ca3422000c16100aa0f5c00092f3191d05863e383a100aa1f1c6df824b02c20fac0b582ab1cda0cd471d88a31cfa50a466942ab87461f1a0b5c3a31c9d05861258dbf0f8e01540b08e492d421eec3a383a31c9e0fe46a687e11af1058612587c70f86015419a869b055605841e7838302d60e8c1958e3b00aa100c7368d630c310cae24a84910906120420a416b879e1f9cb66816b083e107439081790d5a117c1fc8d571b2a1ddc19588ae82d738c46c98dab036a) (ReplayFast.packedGroup 6 0x13ae2a493fb07a9032e02e85112652085c10c824b03d20a2414681070426032c90c81b522d604f411393fb07a60e041f4895f01e111667c58219215e0e8488e90a2870b144402e81e905120a349949219030205c40da8213070a13d410b821902fe151431d85a320c6243422c83fb2cb20f4a22cc06320ed0e1690c851100ba07a41448861049605e4994828d04260e14078824101d21a1448082f70d4659244c5814f0edd0e160ac80f08497144402e932909ee08647fe422b829a054c0c54183810a0674048868f178105ae115848502d620ac0b892990306034c2fa85eb2c8e4a0416380f082d720ac0b892990456060c242836102d508ae115882b02e24a641e38027090a1b6c2fa88db253a41fca9a422b905605c494c83c7004e12240bb83b901d224541c4822b0be60fd41c2820b08421ad42ac422b905605c494c83c7004e121436d83b911b64a7419384231fc613ea0c1c3c7004e121436d84eb2a8105de23d824a818b169c0bb836d09ee143c0c186df065a00640628e2911f60b149fd83f72cb24c2c0b988308307143c0bb836d09ee0cb400c8017002a004c28f83d5079e0ec40c18e2911f60c44162838d0a8e153c10b863f07ee0fc41be863b0be2478c9ff845904564edc73781088c7f441c1ea89770bb23dfc44a45d98dae263a2a7c4f706da05dc287818311f60cb400c8e29058a00541e783d507620c441c6854728863f522a3d107087a510c8f18baf1de2105c2a7854707ee0fac15b86b70b86176485c8f248a9f0e8c4a345479c8e3ca2287c36d0a910d1e36786c91905074e4ba89a1224d05de1b683df03a6190431c863f068e0db427b832d2886441c28f85a711f603147148545087e193c00b80131a5e143c0bb82e3058249cc8f181090456385c1e8422b817a02dc839818b079e43ac18f41778532005417b82cf13160e3418f95090a8e0f049858a63159611941f5892702ee08ac5df8d77170d08aeae1880910161dfc3c590c71ac105de1618273224221dc11587630eaa40bc0bb854f1d3a400c77d45479fe20f420bbd11f05320f041618a6315c2063c2178177175a2ea48118b9a8a1f45a417483d512ee49ca1a3c36d09ee0cb400c80130df2143c1da942d068e151a37cc36d11d20db427b832d0032005439083df0dae10fc37c898f0cb60e32390c36d076253a485e46f9991a0c7c3e7882b1c5e0f42359c255082a176234fc21913cd1a7662d8dfb16d113968a784e5164d171610282db0b891a6e13194dc8d2f398c166469184a245c2341c75d1691043e11e810e82d70fc40b5463199fe07a2229c44b08a610740238fe28c33023c05992f726b514d631185348bb335a479745c3a09a18c47bd904b0c32176481f83f70b85015e1b480568c3341247bd8619073e40fa318c90d1d6918666b48eb48bb7084cb1445c38fea170c82345d99ef60e8482645c387360e841d19043207e41241f58335208a003482045a38c6a24e40044035806a00ec74945938b26105480b45939d9a5174756458d856a30022a6c2bd05762bf2298d091199d145e91f85da875b03e40cb83ac8a27130c2628d648a1710e439b44eb864e236a169c6cf08720b4a1d8c21d017613ac28583b11ab113ae10e821721f913962398b2089b30ffc2e180d08977184c68044b789fe3d0a24bc5a10409125679d835d1edd124e88d8ece8923248c753447d84ba26d2231c1051ddd116eacf8630887710e42178a2e883f251465483a31e51105612786b2847311e47b0422f833e1b3421b82bd258e4f3c9b2869f02ce058c9e241b7959a08bc17a8ad308e606da117cacd148611d42c941b7959e2acc2b887ac81a709942f582cd082a107c2f585f30b820994a8286870d0619fc0db822f07e20874985806d0472489417a82eb042e08f46b7801f01a60dfc28b81cf1dde322465e9178883f02ec20f442581760dd405e80b7077a011c416818a883f08bc20ac2eb1d1223fa1ecceef21390a7605e80b7199508e613282eb287908be1ec85c104ca0bac11c829d017e0a2c1178e1687b3170413282eb047208f414e80bf09f20094a82868722fe06dc1ec429d89f2170413282eb047a06dc2f5829d0472007c06982cd08290e661cc83a31ea5105635a95ff052908be2e0826505d608f411c917f09f2541434381b7045e02fc00b832d004a06dc1dd83d98d7e3bd21bfc49903cd0d6610380e305390d1e3088226867357942158437181500060008730855700042c642678002503211dc0010e69062600086f882d300043f5416180021fa205fc6830cfe0812025c6ed03d100e65da907912ad002e13e8d00801313d42dd813c8003002c01c89330002058405f800b007200d424b8493092a0d5c02583db07b2002425b8e1d0671012e01c8161017e0d5c0058035092e12543da920b0f361e4c39c83368003058405f800102d20fb402580391aa2397c1558357198a39941b9818882c3058413383af02d2130425685131d8a00e400583a119b902fe000816907da012c0058039006a352471b80bf1c62105471f40bf817e06241b98cb8831305840b484ad001645a41bf40bf8072099c1aa816902c212bc1ae80bf00ae002c1d08e4082c308ec2498491068e0584551849718aa002c1de81888477124c248849702c2109462a416188760d1c01c800b09220e541d0808502c2)))) (q (q (ReplayFast.packedGroup 6 0x115c57c459d8a4e2c8a036c465037e11bc036859d05c21aa43c985fb160e275c04285d918ba1c022fdc1bf00da1194170846f0d5216743c985d905ca0aec21c85fa8f2717640bb8af315f2557c172850d0d9620f41788d6e8d53167435489d515de26ac0bb8af305fe0efc57846a98b3a197436d888105ca0aec35480a308721dba354c87d059916764ee808513ba2c0c2ce83bf16462bd480f870105ca0a641518d2115b116764ee8b03004e2c341e8809105fe02b458b870b0f0e2bd426882e50bd60cfcb55859d191901b6237846500da0f141e38b2315ea0ee44ee8b0d010a1bfa036c65d0db61f240b7906700da05ac37c8dcb07ea0b946b782cd0bf6170c21880e51591082e1359066837f0b8452881bf27120b941058a49138a407c523420b878a0f1c1dc8a53148e271480c8a4a837f0b84528887b037e292445286f8837f0b8452884652cb205c452387cf138a17ac43d835500d61e4c526833f2d521844b2f8299133e0314354820b05ae520c52981bf0e011e4e2f58409193e08fc0628e208bf71b6c0518dcb05990b8623284a108ea336c32e8c9f1916066c1708a532a7e1f8c3c58c9f05ca57ac52342e1993e0b9443d84bf10fa2e842e780bf148617ec15a82e129f51dee5268177149d1dde5938177163d1dbe5828d9702ee2c0a3b1d3232a3a4c6a3aec6c720ca4f223aac6130be20b049fd4753a266312239cc4792702548239ac8190596028a0bec17d1add18164d98ea50c0a3daa398cd0f09491c860d0819f141d1c5e9ee894901451c0e1f58ee88df3121464f467b856e19ea289c6670ab1132e2658512845f14a411743ad885e0eb228ec6cb1bc901260bc804889f732d427d44d389a614721a3c6d3068d02e60d280b88bb317ac2ec46b1878e0ec2349c0d3192108ce012823289a3066426843e5899e0f920dcc1b922d51a4653482048d1f0214420467b8332395a0a2c46f028919463488da68c8f0a64729461b89223a8a2e8c93921d5136e0f58f668927124c76a425391260a2c2e24247848e094c80742458fea3ef4122886087bb136c34883dd1f310be6091958e85cb19444f18afb0c362cac17285d1165e2ccc2b182f90cf6191a328c61b16560f1c17c464787722c4a31fce352c210be617c85d195f60b94597861b1656122452a92db0f121c342e88d7f13c5174630d938916550be65848afb05ca2cbc369861b16562ccc2e88199061e1e1c40285632c2216542b782f916260f044f142e595f60b9452a8219157e08744f1808f0c362cac244931516650b9630d8b2b078a2bec31f8b13043a278c09d90090c362cac3708b0904322afc9a687050f520b949ae8b1d0b5a2c9231fc61b077e2caa30dcafb0c36237c52a462d824a464a315c4732b49186e17a8b330f7a2bea2f0c6c7249117465978b3315f629542dfc1930aff11e42b18e3517710be629380ab0afe383403584891bfa0be42178b1d090e05dc592856308da3daa17cc5bf05de0be22dfc09302ce05d22bfd4b31fe6149c59593ed0fc61e2c0cb927b1c190aae2e786c50a3e15fc155459183863ec22c1c08d27e915fe2fd86428afb48dc2bbc70b0f0e0c222aac21d078a01aa1a7c3af079e3de426084af095a011c1a7454f8ac62e222a3c25304a2406a26bc4d71fc1053e0a788288a6f0abc53f451d898613340f08e6e8a1f2bbc5628b0b212e2c221eec2471f1100be30785370a39001636e8e108007143c017803507fa00bc2a78eab005e143c1d485470a9e3a9c01a80031d46155475085771d3a248c002944107b915de1d78e9f07f23aa41cb8ea48aab0fcc01a43dd8b5e102c1ee454f805e143c01a803307f23b5c1d18eda8a8f031401ac03528fe3b3a017c0bb1c0e00ba2a2c5a71c5100be01785450a1e03cc24d8dae8a8b01442f8890d0c9101a62e18069006e3e2a2a1d54b0afe160c26e450fa3ca32d46b484fb9c463e34018901289d715f42bc857b1b72563218bc577062d0e167f780a286af0e1c64a838885c34a9c316410b88ee042a146c5630d8a175417088230b221a4c14642e18baa1a6434a881d0c550a369358676826704cc4a5424b9dde52ca01dc03b0bc106f61ab8d9b25ce50ca0bfc59524b235fa0bec7ab053d058605d88ca8217058c0858dd08173121c9d840a39e4e02e4a2481bc80bb05042e140558bfa19442e886c302c2534a004c05d2652086488e92190012144402e81e9051a05f49fd8055051209c49948217043203fc08382730b860e140b88179036a0f5429f80a31a420b8435882f7200e04ec6f085ab24c23eb4040911882fb0154004851100ba07a407f81072652086430d86fb1c06486402e83852652086428881e9020e0a2402a800904e2147c03387028013092c02e968100ba05f400440cb8b7e0fb41f4813d0aaa21d2004c4f500ba002431d817e80130a3428881b5001224e42f480a380aa243402140558a2201740f49329042648640da821900aa150c31d85a30bd20104a97405580ba14449948219243207a4144828d00aa1bec3238d4307e64864288805d03d20a34994821900aa1bec9fd84c7036a084c113828901e205641f24055a432092ca97824b2432032c02a83ef01e1015690c805d0a2207a408380b92652085c10c828d04260e140da80f10d0a1c5c275853f00aa019c1e9895f0146267202ac3b900a9) (ReplayFast.packedGroup 6 0x23da303cb8b105e2eea268c08f0125115e453888e85ab2d04a788b54846f2bdc7758abc801f1d846dd85b1001e1cea111c5152a2a1e420bdc42f022d05b6295877282c31234799409d82f64d5204dc5810d4e161426e4095813a2cc404a89e101362ca40cf85e10fc61e2c0b08a5326462be20b0caf9012a278404d8b29033e027459885e10fc61e2c0b082ef159d058604e93cd1661027604d8b2915f21b5404a89e105ea0bac52988dd15d5026e056809b090e12140b0409b812a278404e806b15f2026c529848927f207441a383b911b22c4204dc09500d6278404d808502d63fe41b7823f2a1d058604d8a52813b02544f0809d14a60214752409da7f2074484a8f2881372cc404a8af913c2026c567809d05c62baa04ec08502d9026e04a89e110c62be204acaf9012a294c04d8161078e0b940e88b0709a2115c9c4817716622c8c377922481372ca435480ad2525025605682f5012a544c04d848716521aa4427409b815a0bd404a951315ba068c1748aeb05de4ec456782c3046e088c88b409596621b240cc82e915d62324361830f0f021de43c2871d0caa068c1778acf042e026c04a80df12ee2c8c32680ad2c99025656782af15d602740c5812105aa0884378860716360254b2346f182c22144a87409d81ea041c95a81612a1d026e0d1817b01360274016815a8d8711942438b2925261aa621b82e502c31aa41e381608d531bc4594416195f2058456786a90dbe1b0a354c161159e2be41578b07165210d435480a28d874fe43e790732616294c5988b2308ca39c20b0caf90be22c1c3788b290dbe1b0c3aa833f0c920f04b249513018a16e40b046f1815a4cf2268c2cb05ca2c1c2a4843909a11b0e3548299078e2ca4056882e8d530a6436183c116221aa43e986df27f24bd48398a531662216459146c3960e2ca421a829929e22ca2354c1990f160c3496686c916521f3c5984601988653b45fb45fb8ade1b449da449b807a36bc24d89148baf3ffc1d091a28ba718a48b3459da5e6436c2ce80512311167614c837323be1c5c324854f83e60b922a6c64905c9143e276960489a31cd40dd80a28997087453e80e5170d0d0e115891485ff0874a8142fb9d2607cc75342e18caa39ca15cc4790ead091e3089564848b21841228251048d0a360c880850a9d06fe15c852911320c3434c9460815b01b417a80ac81df407c57b40ad837e03bc239806d015a0a3457b86c913be59443c4870d04321e3455e428d95ee1b244ef819d118e230c8598b2905de2b34b2896110f0e1a542b5856d100a1d4437885950ba6175c89d9396837f03bc23680ad00da4fe40df828d05c22bd40bb82ef05ca2bcc21882f9859a028a170c28d27f20b9436182ef05f2066417080df05f627744e981770baa209217dc1990ac64fe4172901f0d56582c34a87510a1e0ee456342e1a7f20be4172832b13ba407c35582e085f30b944f08b23159e05dc58d950f27a50b8658183b916190a369fc822985de35ba0dfc22900d903be056806d13ca03bc9fc82e515fa15340df9377166106fe9fc82e5203e1aac585819587722c52077c06d09ca119405689e5165a2bf40ca8b3105c203bc0df8b2d198e10d421b939516160b9416189a881df2cb4077828d198e10dc1f082e50be2100a170c2e115f90a3614682e185320aec2d382af229a0b92146c9e5037f067ca75419593ca3f945d38afd165a331c21a83e1272a184458589692aca1aac58a40ad80da02b42728195119a2cb40df8afd174e53b466382e507c2522c1a186a3099613220dfcb2d161610d45d34195815a01b4239821d165242cc1778ddb15ee3bac3c940ad843a01b41e393f905ca02b45988afd161637f40ca40ad80da4fe417283c7043a11b4056850d037e05dc146820916010a362938209163506fe2ce8b02815b4fe417283c7043a02b45818b2315ea065621c8e0a815b4fe417283c7043a05dc0ca86c309a20aec05687850f0e2c0458d881f100a10e42b193e4832b087457c82ef05ca35bc1468ac2815b10c430081990576541a036c06d16c202b410e83c7032a11b423c8a4f0ef6294c5238a4920e610bc4548e0b05c906560368b61015a0f1c10e8a5715fa11bc0c78b270eee41cc1728601086215346fe9506815b01b40ca8a5708da02b4527419580da11e42378b27015b01b45b080ad148e06540df82af0546290c3aa8a44837f27140ce843d0ef606fc529937b0d561e14525871d077242ac52441bf887a1dec4e283c5077e292468a8a4a832b10f43bd89c505ca05d452983c52aea29220bac2bb203e1aac52483b9149502b60368b6108f2279404280ad15a62bf421e877713ca0abc0ba8b1505fe1bfc58583c5166102b6036847913ca02145b08afd13ca10f43bb8195015a048c1718aec832b2bf44f28091162a0654104875505c906564b4817581f22bf44f283b9077e2c2c598842f02e902b607c82fb0322062438280ac80db119417081bf00da32f457b85fb13be02140ca82f91652502c96d81650f121cb40a180e505e22b3217ccaf70cba176443e82e51b520bac56686cf15d2039417c45fb831e17641728da90bf60ef4587821d16522bdc369830d0f0a1e243df87af0d52525c1bb935b0f27085c55e46a987ae0f849f58b188bf70b9410e8b2915ee2c14a59910a80db4e240364457843a)) (q (ReplayFast.packedGroup 6 0xb7e10e83c705be152416f8275042e069c1e383c10176087462e80a3081a118c415845317ea311461586ff1891114e2188c2316a62fb461985751959103662e81a709420874172809515de2bfc55b85e30d96066404c9023052620ac6fe4351a1aa3e5c1cf90ba85bf0b7c13a83c725620d362da861301964fea16fc2750176140416ec6df04ea031415fc6d90c9109d610b81a7078e0f043428275057e1ac421f82dd058637ac9d48b9905be3a3a16ec1a70d0a596410e83c7057e098413a861107821ac421f84531c5220ac171866a857f1a140d3965904ea5aa41f69225113d09d61e086850dbe069cb2c827507d60d3213ac1a70d0a596423286df0c42085c1e383c1017608743e793f920e61dbc26f82dd06a20fdc75986431c72090448d82bf0ec209d486585631bea2fdc0cc840d151d09d610b83c701760874b098274881b23ac2b18c2d16b2103461e42bf89b6186c3488f571eca585c88985af057e35ca348c185116e16bc7ae8d3b07360d6c8d742dd8d0a41cc9fc87cf0dbe069c1e383c105b90d461e081a70d0a1b7cb2c834da0e6137c3a842dd8b720d3416e835089bf13047bc83892386137c0c5801d004a1a423b9cd3b2a491dbe3429073078e0f0405d821d1c5203141c38d588ec330a45458c3b16ae2124623475181763562342c2cd04d209ac34246ff8332408a36cc3f726151a161e380bb00560b3231dc5630c7d0d96b5d8365067d187e04a856319c1178e57f83790edd175e59684351615173613482cc8993132445842bf89c650c415f45a3a67a10ac785459991821abc2cf85cd06b2087a2c6c04104d203341fe8f071c42240229ec1990c7d14de10e80948a2f16bc28b44f780e64e4ca6642918dfe0a4227ac1230d5110065c2915312622ce21e5c58d17490df6051951f0e2e18942eb434f88f211bc63d42fba20a3eac1d09108838f3e740e390ec801303c4a978545242605542d380cb2c92088c0048887042e062c44482fb056a14f217dc4ad07820cfc2db891e801303c411185452a5e05541e88791001203fc6ad82b59a063bc2111c0bd095e0f520aace9906aa03c41118154849f0f2c8574243849e090c81d429585f63a620dccd67056a14da07fcefd1f15032e06584f50d2606e448680fe846733e468f834e8373169c06588c109ea06e440c4157803a00546d740cb8b4e032a071c1131ec1032e071821f019617c414f80bb01ff23040de40cb918218ec31a80e302ae14e4ab695630b821d642f8893909ea087c1de80cb19621fb407f8294819755b42e0950501a6558c10f813f0466144c17480cb261e057c05e8d3882bf0f1cab190870652123441441578c6a230427a88fb052a03fc4ad863b111617c42e240e38c6a230427a837d02ae038c47d88530529055e1ac821312e503ee053906281c70df429c84011182085c31a863b121a0db4071829120ee03ec0af8213008605c483183fb0bc5038e31d84f50c6a081c071853909ee100446085c104ca1d641ac85c52a0a144c00b80252b6e0bdc8a181571211100610380e30c6a18ec46084f50b4624e41098f8286fb081c07188c10b321004331837c88032434200437d81360df2200c4f50c6a081c07185990a7213dc31d861f04265a0438a837d0b76007c26483e9080119fe76a8f651e023a8a200d6810a7254540af85f106860bdc66184008c3f166446084f50c6a081c071853909ee085c31d85f109ba026ca1e8fb1115605cc30f867f05da0bda33fc06311cd187e1f685e389660f4a2ccc4f511f6085c7d883d08a7b02b4b0d453bad0a196c1be44f78bc60d6411344598eae2482200c36d08010d3e7379280851715bc14542938ade491c98f428b8d961662111c34f119506f60628500830f340c796405980b2061c17882cd0a7614fc10f83b100b20bc4166818726520bd448a801f09ee483c1758deb11e5061e1788059098e13140da81870eb20b320c3c0590432061c1098d470cba01642a482850d0a13dc28888290dae520c68384d8830f0bc41618059844600241788187037a4ca402c8342837b0bac26382f1030e52dc33f8355044619b40de84f708b24cc48879167121a338a0dec28b030e131c17582f1296e088c33f83ef07ba13dc808845901460d9c1d0916d22ee06f488c428b89ee088c0784187844613dc28881870a7a07a4109829305160912149c1870426144429e81e9044619fc17884f705260a2e145861e852706d426384c50eb20d541499233253a028c24280668a7b061c11184f7042614f430fc68501e114f60c381b5098e131433f875903be00741118511253a187c27b84c50b66532ca974187844619fc29e81b5098e13143ac82f105d64ca49078187003e08f4122821f078e019c051467f8b4e0bc42a4867f042e1b6239cd1f529de16da36cc3d50a9212143a8422385e2131428885a70db20f7c33f821704261ce43a886d70d0212bc2db822307a11d4694e93fa8e730bc42d386d907be19fc10b83d48db3131c26281b50db10a4e26384c5036a0a4c0048da30db31d646b7467f898e1b5c994920f1b9e007c175823c85af35bc1c241d58db213d416b867f03a90b5e10e802705ae0df237fc00905251bc618d880927c51bbe1eb92e48a0f067c28390c3125d1b0eab394748d53021439c464d8d161a542cc40bf84d602fc17b445788ae) (q (ReplayFast.packedGroup 6 0xd2c0634039818a02ec7b181ad0026006c06280bb06c200847b291110c4208747a08f6709fe1894051838f012a0b2c1668ea304e632942ae94d104be1cf40079120804302ec7b280c5003600e4710954b0042028c03080bb043a01b4b0b809500ea42cca7890c480eb0bc434b406d842e00e405e80b70026006c06283bd0042028c05d8049031601b412e940304d213348f290f71ae6366449680811f6d01b600d80c50026085c051891b1e0e02f402483bd00c202ec161827d00da1634805887305be3d82036c0b7017a062c661924f0456021a01cc01b018a008405180bb0695008605d82991f8a153200dc01b05ea0ff406282f10d0e0184aca8217017617ac1668d6f0146170c0108463137e0394645402180c202ec10e8c892a2e0ce44d78295211a0e8c498401b80720ff405d821700c2006caca80bd016e004c1b083bd018a0ca41fb83f10be25b3417b93ff154e3a947b0806d053218dc31e82c31b1e32ac03a80212c1217a40e1860b0ad20ef4030821d0156038c4ab8d170ac6156c838840081c74cf418487890f021e1c3d7924d100a1a74af1839b0ac6270203ac0612b2a087404a8cc713620c4431f406d818a018405d821d211a0254663863b136100e610b801b0b9e031403080bb07e233041fb806d00724894231881916c23ca2036cf611f9e01b201cc0612b2a02ec10e95170672322436981bf1562423200dc4f900260ef4030821d00361b8c10b82ef194217e200dc13b017a0ff40098361077a02ec1fb83f112ee17942f8815b276204b4a2590d92066048410b801b021e107a00dd6cd0b9e018405d82990c6e0b0c14b81c3010e006c03a82df00721a2c1858781249a1a540308039043a0664071960b0d3a2f8c2158c7081c70e8c1cb8fb312b23e3a043c06101763d8416f8fb507463fa203ac0610176006c27282df0072018410e819906121e043c1924d0ffa01d434e842b25a231c203ac6d300ea021c2b18676810f45445b6844716cd01d64988dfb0ac6454200dd1e501563a9403a80870dfa1ecc7a18f171b363d62009c0c500c20f3c04f80e3066204a431b83f707e213e41fe85f10bd618f41968013002e00642a180bd01ae006c0ad812d289625dc2e8821705862b5c896401b80c20f3c2a1863d013e02f406b89250bd618dc0b0810920f6006c33380be82130a6403080bb02120a0c15f96171d0a2d847e9416180c20f3c04f80bd01ae1ee443585d1076e169414b82c28253068c0dd833101c602ec0b082c30c260314710954b0d2e0a640308129057e4ea408392252bae44c4b579608857f018415f8456825302f40d181bb01c603141988e212a9602ec0b0869705860a6403083cf013e087419e841708ae215c094828304fe584c43f83a30ac658245db83f92a1104a603083cf013e038c0b082c3018a0cc4aa580bd067a068c010886b093e04a40a68cc3080504a6097812907d245fc26a84c713765abc04e433d820e0d920d1c1bb01c605841618061079e027c5d78107067a068c1b2c49f042e37aa19ec3c10377038c06283311c42552c0b086970532018410e81bb1d0a02b418890cf23b2474c12a83f920d506ee07180c5066202ec0b082c30c420a6403083cf013e585c141827d017a21ac00196af037639ec4398041029a0cf20ddc0bb09b63b544968f1482c3038c05d8331018a0b040b083650376585a1b2c0e3017608740b082f100c20a641e6416185e2038c14c806102c2115c17782bf80c2105c3648857043a5654446830d06ca11e43c2863f0e3a30fc82f8c6882c30f1c19880e3058202ec06280610c220bbc0b0965f0f72575c8fa91312c11058617783c70662038c16080c51c4202ec03083cf02f205841f59131057d0586b6685b3075e4b640b043c785de0f06071829900c202ec19880c5175e44943088409043a025471083c708a610741f583c088a705e41e783af25b2175c2468aa70ac63daa1e3c61108121ee4aeb83c18a660c447b5436580c208742b18883132e30fa198c0e3018a02ec198834b859a173465243319982038a188c0950ac642cc4178afc85bf29944bb8678857f58240ddc21715a9038e05d80c500c2038c0dd94b31fde09d610b84628377038c05d80c500c20f3c3248cd524fe0fdc1f884f90be217ac1968013002a06ec77782172d5e079c18884cd1cd20e320ddcbaf015a489414f8f2881c702ec06280a31f9e06ec32480ad07ee0ff40719068837702ec0628fcf0146087404a80c5017631740f68f62834f11ec26f406180c206ec14f821d078e069c05d83c104ea1524062836505be0bc44b48ce10c3e158c78c41bb843a0f1c0d38275069a15220d3c06105be09d410b83c7078202ec10e81a703760afc7e78735027e0744172834b03da46cc15d87668377018416f8275078e0f0405d81bb097a20620f6c5270a560b920ddc2df04ea0f1c1e080bb0dbe1aec4b2927f0b71069e03082df04ea0f1c1e080bb034e25941a581bb1031069e03082df04ea085c0d383c7078202ec10e82bf10320d2c9d482dd03a206145b981f310da07b44158f6f1e8a0ddc2b183312c822d9216ec43905c90afe13a86df057d01862298061017609d42804061843a018404a80bb04ea0b7c2068f2b0a4e0b741724061817609d416f840d078e0f04795835b1e420184777445384ea028a206c0c502a9) (ReplayFast.packedGroup 6 0x68c754416d817605b42b18f2c83470e54149416d80c22ff45a480990d8a0b045e38563245d01d610b806100ea2cb403383c90f121ebc1779595056e004c05d8b6d02da310c1de89c102c30ddc6ac407580ce018410e807502c2085c859823682c3018414c82ef00ea29440368067043a4c8c3c3880521661654055c51f1c6501d603382ef00c2565403a82b700c2582c6b6856f0ae214ac10b8b5b077a2d5203ac56300cd01b603382ef00da1b14030807515ee29ec60c852901560ef45fe856f0ac611e481e88010ffa50240adc2e317b102ae0308af7183214a405d821d0a92021e2b18f6e80eb0bbc033806d00c236a4aca885b00c256546d495ad0ade15c403a821716d501d63c3880500da01846d48075010e2c14a598736810f1e1c40290d080eb01841de90d1161d01b60308da92b2a2cb45568c1b1902431c44c8dad0ade10e462f83bd1885019e030821d182e0bbcaca821d05de01845548c7f012a0adca9087810ef21e243bf87850e3a004c03a8c3f00ce417c634806d17a60b8c16092331a962f9203ac061043a0bbc5548c7f077a01d41718be480eb11e4a9087830ffa1e243968dc113220e6c10b80aa80db063c07b811501be17c420283d707c2576c63a406780c2087404a8c3f056e0bbc554818f017631f417f854921ba5734169802b9e56173c06f802a80735654860880910161f7c3c5953f25b62fc2010d0d51f260e8485b401b817a02dc10e829d1b1e32c2009c06d00ce00e4010801b00260d841de80c500c2087403a93a92a2e01ec19c80e30532215c04340e380c21c5c10b8b5d0332582c2ad8da880eb02ec16588191e5901b6033803900260d841de80c500c202ec0368bab2cbe05c403a815b042e113cb098afd15ee2ae4071415b818a004c00d803900da2eac1b0965f02e201d41de8649053202ec10b844f2c262ae45d940758176087404a9613042e113a036c0c50026006c010803900ce192414c83bd017601d40369612825b2fe45fe40e38336156a036c1c3017a02dc324829900c2085c024891b0316190c36080e31a2e255c036859710121f7c094819b0bc104a63418bfc80db345c2b78bf900d9038e0718061021e2ecc2b7857116bd043e10e8c71085631fa071c12100c2087442b808718d22da434e8c5b01f21d7c0cc8db6810f01840368bb280eb0ef4030821d012a26c466380ad105e1bfc58740678036031403386492a96388403a406780ce0b94043806705ca00e40108013077a018410e951705ea565419c82b72c16085c5ae40678072008400d801306c20314030821d0c424f744a482cb27523224a8b85290d96165419c82cd05e6202caca8e12807300840098361077a018410e803900ce038c5d582e5012a0ca419380ad0212043c4628b0f15b6123c3018b210ed60bac574410f886e0b92084c21d086e42ca071c067007200840308c8880cf00e4010801b018a018410e86492a96388404a80670ac601d466340678026006c0628649053200e41b08061043a10245d5965f224a5b340bc817105860c442328e430a6500e60098361018a02ec01c80672d9a038c43f83a307d65822071c01306c200e403396cd077a06d46f884cd06520f841c381aa80cf021c01cc0610042087401c95170ac601ec19c82f52b2a0adc9bd87890fbe019c21b842b24ce11d454f406780c2008410e80392a2e0ce415b937b0f0e201400983bd00ce10c4294828b1899019e0308021043a545c2b1807b06721b4c17a8aab05e2019c17580e503f62f9a03dcc731a3500e600d80c50c923884aa58075018a004c00d8649053200841de80610072158c4ab81992b5a1e243c087df0f5e493403d842b24ce314c1cb935b042e2d9203dc56300260ef406280610176317c10b8b6d138237ec1cd81c310fd00e60308021018a004c00d80390c92345c0cc821d00f610ac63f86c905320c343c08779249a1e243d7872d0f0a1dc44d683bd18b603e48888e2106c2038c08482c105de0b8c5e98aa917ca182413d8279038a11e41709347269e072c421410980c2087400983bd18b6008400d80bb1d2a085c6b58b6907364d6a071c7890efe1e143b6821d18fe0a6406f826907e60fe474a8e6904b631d4337867306f21104869800d217d01ee00d80c50c920a64030821d18e231a4239882f181100e610b80c50026006c0718649017a02dc01c802106c20ef405d81ef021201ec7b68ef31d5601241cd818b1ef23d5203dc07b031601247768ee5001a1c0a03dc07b021e0e6c094800d1e963de47ac41299e863de479f410f9d3a0034750407b80f60fac8184109872e0e8c755947b1d3e3a7400680491d4201ec0c540e3807207bc0f9802100260ef4030821d010e545c19c8529033256b43c08217249a26bc6fd8c50810f004c06280bb17560b2c13a40398042006c00983bd018a018410e80390c92552c7108299010e3e041d1839b042e01d40558d1716962ffc5d58333179102ae030821d105e2da462d8c7f0332565c9ad4087818a004c00d8e212a9619241de80610ac63e041d1839b010e02ac368821700ea2d3c7dc8c02815701d460d408785320ef4030882f11a601b62b785712d7100e6010801b018a02ec1a58061017608747778217020a26bca8b88350671008600d80c501760084310803906963f3a01cc0bb018a006c01086210072))))) (q (q (q (ReplayFast.packedGroup 6 0x43c4bb8de11926185a087c013080e00fc03088cf021d046e0098407016e02f408c80d5007e018410e8261076211346f089b9119e0c7a08cc01308090266b62809f1b4620ba01fc001007e0464166403f800204646b780990d0e00fa08cc5eb007f000401f8d6f023200fc14c8d20823300fc000829e807f0bd4175803e813f37345be403f82c2053c1de803f043a049c04f8a7317aa2fcc6e684750231027e0938161007e02ec08d816d013e06ac7b9411b807e0004310843305f1027e093816100c256540a7803f000205b421a811b094a132c07287db0fae1e8c3e58169013e14ac52341ab80c2565421a84a50fae1de408d80e5049a29fc53891750347176453c411b80c2565421a84a50fb61c7408d416da11211d42ec8a7e82d329fc53885d9269629e204fc3bd013e0ddc1c98d3b06be0ec49ba412782c20184aca814f077a00fc3368001002608745be88fd11f229745bb8b87086a11d417e86d124ce1f6c3eb87df0f461f2c0b6859b0bb22e0c89b81270cae0dec27781a30a2e14842b6816912f60e4c282835e834700fc0b08001029e297423a80612b2a08745c392670fae1f2c33683bd16fa23f447c816d0b36176489b80130176068c1c98f3c834700fc0b08001029e0ef45be843523b105b63ed881f086a18bc2938c651bee17f42ff84e91b65058601f8001002620bc23283ff05d645fc10b80f105860b34428823e829f043c000814f0dae05841618613131e32aa0b0c6d70bb2026405e84de829f00041668147802602ec28041198da2262201fc03f021f02ec0098d58807f0004009803f0bb2120416680f0807f043c06f82f50002004c8e1803f0d2e1a04203403f82320bac00980f108ca018405d82171b8600fc094c2b51e3d0466000801300c202ec1de81552d89043e03082f52b2a000400980bb043a043c2e180e9014654bc078846509020e241de83af083630fc5f88a891872051cad6410f85ea000400980bb05860b3430986d70bb2043c2db91c31ab1043e2ec86d70d02101c074814e8217174487b40e1855e4b5a055c061043a2bdc59680ad0a7a0252000c2f10001026600980f080cf004c49a403b80264202000c0990076019c00082ef15fa4874523409981321ef401d409980020bbc52b88df0075019e29b8001842e000202acd53095210b43ee856f100a4334601402b8ac63082000c03b05de00ac000805500ce20bca7680611561019e36880612b2a354c25487db0fba207c402806700c2026441c8b4c813310dc294845b0d3223ba033cc210a3a2d3a02ac2ef007600ac00082b700c2565463582bd1842019c171914a8003015415b805505de0184aca802b007602ac2b882e30ab615c414c80612b2a1b444b48a8117be184c20c81231e620ef46018d530132000425440ab80aa0bbc0309595005600ec52c8b4f00ce0b8c59f4067a77a1f643fe872708ee2b4432a8413255a49f42b0927680ab00ec0158067105e01541de82ef00c256540558b4f1fbe2d0a055c03b0056019c41786d105de0184aca84a90fae1ea402a83bd002602ec03bc5710ab60584408406785de0184aca802b0076004c2328d530be24b34a78840707fe1e243c391310fbe201403380970a3e09a4719406788561c4c5b2405585de0184aca803b00561b4402a806709521f6c3ee871d100a20bc055807717ed02ae36880612b2a12a43ee88050fb61c74417807710722d0203bd08328b62cf2033c47308ea019a02ac2ef00c200ac01d805508e601b45fb886f29e24e5422b406d883210d49a98b4e80cf296c20c8a8e80ab00ec01586d105de0184aca84a90fc61e2cad687dd100a0b0402a8b41015648d202ac435014500ae01d82ef00c208740159595131a01b402a807709521f6c38e8067105e417ca2d8c0920ea2f22033c03b043a00ac4c682ef00c25654036805500ee12a43ec872705323c6499e8c1f14fa10d4085892f01be17c413882210462019a03bc21d20b60adc407406d80760bbc009807700da11946a982b701e101b603b806d077a0bbc030802b2b2a00ec10e80e11e32256ca1382210462192c03340e180260874417807506ee54ba03bc06d077a00ec10e802b131a0bbc030959500260a64160807701960384254882f0fae2f245a58cd917fd03862328269080d01de05d821d2c2621fc1cd8075074620ba03acc1f169629f44098bfe80db00ac00980bb2d5e0dd417780612b2a00ec10e8539241e37c4a0186132ada0b8c1108067021e1ef468b4067931a12ac8be87d7183e29f45ed877927e5015610e8c4715162fcc15b88828057087402a83bd0a92018417f803b12a60bbc05d81d100ce01b460e850d226a00ac9b240558076087417781d100ce01b460e843701460bbc01d821d03a201b460e94fb0fae49345ff895300c256545a5857514fa11dc04c948d060210dc02a8813002602ec5a580990aea29f4106820f0aa601dc171826b02322614af7900701c21422036c88329da2aba033cc1f29da320a01dc2ef00c202ec033806d00ea2bdc53d8c1b02520ef45f8856308f214ac01d8531183629ec23c8f6b091a4e5420b8f648077188417782410026018405d8f6b1e763dbc796848d11d232ec31c83b11ee6081476d803b08963d72094c06100ea019c60d86c515ee01b400980bb042e05b42b18bfd1692026409481f11e76) (ReplayFast.packedGroup 6 0x5abc02386470b821722023c0bb00260024065803b06ea5abc0148ac1003500ee01480190012032c05e80b70002004c03080bb00762594b5782e905ae17940eb864701463bbc5d7403b8052006400485cf007e00040308da30146105c22b82e90b4630e42368be0807318dc31e91c3127234d2014c001059a002431b863d003200fc014803b238624e41748d3480530a6400d80090b9e0004030821d005220bc01c804721d2234463a40478ac64dec0cc87832c161ff434a89288073085c01f8061043a31e463f8b6d0ae24dec46a878918861ebc1de935d18bd00a614c801b042e00fc0098061017608740148c1b183e2d3c4c6819b00da12a45fb87d7077a1ea403b40298012173c10b803f00c208740148c11182e194c4c6819b1d0500a62b186c5006a2d240148c0e806b066c01140298ca615c4936867480474084011401b842e00fc030821d012a139418880ab105e2ad47888afc803300240658217017a02dc01f80010026018405d801b003200a41de837500be00d42468039059a18f465588288073004c0308001007e00d42468039053e03c201cc035017601840098001007e02dc05e82170012032c00d801900520ef41ba805f2d5e05e4083842506ae057c76f40358176004c00480cb00c2000401f80b7017a085c00d801900520dd4b5782f7043a19a44c581312b4209fc694809507b2376c6c088df243a2bf2014c2f719ce00a4334898b1b6204c4ad0827f1ddd00a6673886f091a423402496088033006c0bc803f00020bdc05d80130012032c05e806106aa259424996af008e0ed40148ee1059a0b0c31e8281003100a600980bb0012032c4b28355003600fc00082f7017a02dc03080290cd2262c09895a1020e2ebc40d8066805300fc00980610031006e009803f00020bdc00480cb017a02dc03080bb03160b6409b8029003600d4673801912c900d601f800105ee04dc16c801300c20ef469e900b105100a601f800105ee02f405b818b026e048403080090196085c00980bb2d5e0dd44b2886f1b46224404c8035005204141648422806b002405d8ebd07f63d82014c41708ae259c446401b9dde0b341618637052d00661e7848d0c290026000801b058600a405d82cd0c26015401a81070072002471c86c10032037c10b8061043a584c04a823710f2066c579893115750156000801b0586002405d82cd1c721b0400c802901be085c05e80b7007e004c03096af1b0a01241ba89652752062c090822b19ce0bdc4c5886f171e01545f88c4312ce2a2202ac72f1f5d00e601c80010012006401f8061043a02b41884035817a02dc01f8001006900e6000801b059a0b0c3098029017a02dc01f80350002006c1618009017621fc014803f00c209fc04e83a32c1100d60c5822b20560a5a00dc0010012006410b80610176028c324801b020a092c05d80090002006410b8f2d0c92028c0098d29007e018408482e48037002432480010032028c01f8061043a0b5c19c807b2a2e0ef42b180e280330a643248d6e8013085c000821d0032152400d800905320a7c32386131c95002600d8001042e00d442882c30012004c05d8154801302ec0008217003600d442882c3043a00642a483b10026147c0308009172a2e4c5be8ddf166d00260049010806b006c10e80190a92188405d8013000200a401a851f01be085c05b803f00c2015405182c30c721a3403a82d521f243ec3629235101600e43c5822b26f603d48974075ad063d9c49694f480ab015400c803f00c2115c00d821d0a92000410b80130176103416186390d1a3c348918ce080ab018400c8417007e115c364821d0a3e085c0cc830d0f0e201442b8c3f012e2d5200dc21d003209840008029042e02f405b801300c202eca6e81d705b2062c444810704fe006c0518129175d006e05e80010052087400c8261016e075c16c94dd0316041c68582171112004c03080bb1b4653d400d88f51ece09440db401b9b4610d46ed401980320ef410b800100aa051c16682c30c82006a02ac001077a00a428f801300c202ec6ed8605007e08744c6821700020184232815907de4cf4aca893b00aa0ddc03a401980260004014803f00c20064161829f01e202760ac900a80330d9c9d48019042e185c01480bd007e00040098061013a05340ac88890c8e03c200cc001005202f405b821b007e0b34320861301aa081406b80f30032198c17b40d780020b34320861301aa081429c853f077a1f54009802902b220a206ac53906ce4ea41de80010052085c05b803f0026018410e8589247a55dc04e815919fa08aa04ecdd3194d00a610b80bd016e00fc0008013043a046406a810f059a0b0c04e864101ae0ef41b386b9024e4ea46f08029089a240206bc001021e0b3404e86410586085c05e80b70762046c06b8850813b049c10b8001021e0b0c428813f01760b34aa586130532004c2038465016e02f408c80d500c20f3c0a78de1099e13540b08179013a5abc14b416193022594a848890829f000408782cd1c42004c203803f00c2367c480413f8176000408782cd1c420b0c3098013016e02f408c80d5042e00fc1ba96af024e214414b8179084a133c6f08900824f000408782c30026101c08c80bd016e00fc030917f04fe0ba46cf818a821f0004087829f028d043e05b80bd0232035410b8013027e)) (q (ReplayFast.packedGroup 6 0x8c6013848e844f009c176412b804e04aa10fc0270589087601382a8842f0004add420f8002562a106c0270541082e00094e48413009c11341fb8002087a0d4c0010351075e00089e883ab00044fd41cd800227aa0e5c00113d9071e00089f4838b00044ed41bf800227420ddc001138906e600089d4836f00044ff413d804e04f20dac00113b106ae0008a22833700045024193800228e20b6c001140505a60008a1e82c300044eb415f800228620aac001145d053e0008a0c829b00044f74149800227da0a3c00113bd051600089c6827f00044f24137800227f209ac001139104c600089ce8253000451e41278002281a08ec0011415046e0008a0e823300041e9410f80022842086c00113e504260008a08804f00040134107974a0abc1e54105a14609548b340e38682478a06bc8fb00b3032c02c40d585760b9205dc0bb067d02f64a283a31af501ae4958243049d011e12e89a4801709744d2800a807f1b740e6927f043212ea01dc2ad05620b92014c001005200ec1df8beb140602440cb80b30e0a00fc38387270f961ea437085a1008e2fdc10c8b4126ba2fbc1408bd5109a32645394047891229cc023809f0d2e051432e8bee807f00040148a0300760efc5f58091032e2bbc0598705249a01ac2d38eef038600fa023c6e11b960b9c5f78b6326562f5201dc1090052011c0008a03032e2fc417a8bf70d8e39ac5f6803b01661c2c3ee84a9272a3eea01dc0010076280a02ed05d29f5011e000802914e6280c6bf802914e62fc457787090e0e1c2c38e87270fba4ef4a7d8bf717ea184c2d385ed16fa05243a084170de62fba014c001020a00a414c805d2abe011c50c857701a9011e02383bf00020174aaf8029053202f418487890e1a35fa05ec0012abe15f45414047877e000402e955f00520a644e58a13008e02f41668a1d19de1e243d7820b142e4d7434f40bd8532184c16089ed06121e2439685a10d2e043432e8a01142e11bc6ee404793961b841398a1f264611e43c480bd0e5a285c0238613058227b46ee8a010b424452023ca171396287c99187850f7e0b3450e82410b5a11ec50a93eb07ae0b449ff804680bb04149bb8001143200a414c82f51886035c0494029820a0174367802926ee00045828a19063a035e04780e281ab35fc544402980ba188462e81050002557c67787890e1a00a450c878d01c500a61df805d0c423174000955f19de1e2438680a3209e08640e9810f010a00a202ec05d0002035406b8a1c81ab017408280d501ae310206ac0d5077e12249fc8c5d020d03560ce81050232317462083bf0aee035208cc05d01af1b74b65405d8c26317430e86a500020e141df805d020e028c8b4955f19de1e24386810f0862035a087c4311429041e0008a1d18923804615405d8c263174309861d070a122403586b50d5a1a9405181d31b2e121443e929d03aa034c10c9055211a0dfc14a891500b90416082810f020e0bd408c410f820a043c2d3894c821f04140878119821253c441784a108ea04d2087c2f30599042614c8c5d020f169c1b5410580021b54058810518ba215a082c6dd0c26041414c8da30b4e506a082c0010daa215c058c0b1143d038e10c8b5481af308c02a8a8481ab2a3402a8c2a816302c4585819d1e620c7418688d902ce1e143c48c2d0e3a1c341df811d1afe035422b8a8f187a18441f091e309060ebc6c840d5a822310a058c0d516160efc18e8091185900a601480b081ab180462440bb81961aea04bc097016f00041ea4097812e2fcc05d8c3b016e2a2c2378c4518ba3fec3c4872d024a0004a038a1a816f02dc04b8c4517e6066462e8cef0f121dfc3c2871d0912311c24380bb1876082461991690d4a024c0b28167022a037ca25846d0dde108204bc0bb18764fe4545809708ca12146238bf3017b064c399876307361bda04bd3f917e602f404b8c46817b1b7c9858a1b17e64fe454580bb187611bc04280bd053227e43c48854817b17ac47293fd10ba031430680d0817702ec23d80bd188e197464f8bf3017605dc6198209188902f605d8177186603549fc80bc81ab025c5f940bd988a08245f940bb97e630fc05d8c4705ea237c54540bb8f7a30fa05bc0011435025e54581990d920c3c3c480010572286a03bc00107a101a603482ef120e0dcc055836f012e0bd42aa821d10ce086403b952f07120e2c332948a80d30bbc483837301560dbc1aa8621043207343078b3b093601a4ad788d701fe22740e340ab8b4216a404ccd6f053e49fc2db40978776241a03bc0a30ae60ce403d84d1135d01d62ba87cc80df147c14c8629039a0b92036c4f90d25019e4ea933d13bd01866358dc880bf10e4a194055810a4df2023ca1f1402245c4e5403b811e00ea01fcdfb007708645a04035810a06e2014c08f01222d4200dc4e70e91006635985c2802713c42874009a84e097413b4001817a02dc00c801b025e062c0008217009200240658013017600a4b09887f07420e8c24190f08053087404a8001053200242e7803f00c202b418880ab105e00d2000c0090b9e00fc0008061043a00a404a81471bb602b499e8035815a2bf42b180348053006400980bb00de140200dc217000200a401d8105284e0a7c00d8029042e00ec00480cb0176118a01dc0190012032c05e80b70002004c05d803b06ea) (q (ReplayFast.packedGroup 6 0x459c2058687007a439c2ed80110f76366c1ed910f087a099412984ad0919004606183190aa201cc01981ad0eb61d1c00890032596011416782410492133c11e910e807b0c6437488ba801b0e5c0c380f1001a0fbc8ae400da2ca028c01e91631fea456400683fb22cd005e1cb8fbf072e061c07880170146428c01991632a5e015c71e915909fe0c7c08286bc863f0fec18f41059d7225f200bd16322ca04143fb87bb0f42028c2e190a3002e0d541b4915909fe0cdc1d4833b2a5e0fb48ae80c308160f6c21e815707110cee05185c3214608b48b191670c9237fc31182ef0a5e04c43558a7e866f458c27f80a30b860cdc1cd84090816456c8ae844907da324c8b3864904e237fa082c5c321461d6c3a392cb04820414124910f220a50e4167822584ea528a00bc5c3214645941169163035a44142a8952f00ae005c8ac87a10f360c5427f875b0e8e1f94a1c92cb044a0b3c1208105221e51bca51401786760ea4051916300ae38f48ac84ff002d0cee1d88076802f028c19d833721ce102420594bd22ba005400b83ed19450ec62aa83ce800f001c3f94399a15a42c4852800d214d0e5e6b48186837b09542e141879e5a3b340de8e99030e3c7c1d183f71e5106f677b8397037a3b8479783990b861f8439e87b30b263a640c38f1f24ca0e8c1038f29273e0fac7908f25289a028a1ccc1871e3e0fe479483a31d310e5e74c81bd1e56061c78f83a31e520fdc1cb839b1e450e5e0c38f1f066a3c84319873f0dd613b4797853501450e167a68ea307363d921bec37d1d4a3a7c1cb8ea886fb0e647a78f6a85632c2c524876915dd07360488fd6813f07341588a5d0322008c1d4809f170e0f04042837d076a0ef45c5437d85620ec452e42b180460ea404f82b127f20462158c0230752027c2cd83c106fa0ac4011809f170e07348b486a3264251d41bb83c70f824a5a1bec0230752027c24183c08563073404f8b8700462e14a7d87db0f7e10dc2fd837707520f0409783c708b901fe1218c9e80472dfc1be838507720ec48aa82b1170a11cc04f8b870ac6008c2e781cd0bbe138c28f87130fba1c2c3ed87bf0e3a156c2b6856b0d321b441c288f911fa48049c2807f0106059c04683c917021924b1682c2879310ac08b948f08210ec604f8b8707622e121d6c475069702141a59192870b2df404f8b87070a14ac561438596fa027c5c3829317160e1440290cc870b07345be809f170e0a4c5c586c50fba549c5c2809f170e07341498b8b0ac605fc9fc8a5c86fb35bc2cd809f170e07341be8b85045e2b0a1becb7f0772166c04f8b87039a2df429386cb08720df440588272cfe56c21bec70f0e464e140b3966e813f0eb404f8b7f07760df204fc1cd032e0eb45c2809f171617843ee870b246d027e1d683a9079e0e142a0809f0bd6397424584be870b0eb45c2859b29f61f7438581cd032e48da04fc3ad170a0e142cd86cd013d0f1e1eb83e127d62e021c2c385075a2e145c586c7013d0df61be8b7c875b07340cb83c516fa0efc2d085a716fe0eb491b8b810e0a1c1c3e58727078e0a4cb5480bb171624949bb8a5d010a357c23c934f0cd22dda1e3c1cd078a2df40cb83bf16fe48dc38287cb0e121c741d68b810b421b842cd896d16de187410293770c9e29741e3817717050f1e2379326878307345c38b8316fe43243d487ff078240945c543c1839a2e0c5c38b7f21921ea43eb8e4d170a1ec4387848900aa29721dec0910ee90df65c2837d039a549c3ee870b270a073404782191669027e0e68a5d10ca027c34743b58cba0ed437c859a876b07340bb8b81170e3944561437d8d9a1b1c2cd82931715027e1da81cd14ba0bb40488b7f0776027c21a847506f90ed652e8b8707630ec436894fb277a1e7c2cd8b8b0bb22e0a1d8c7dd0e1635fc0e6429385e20a4c1aa8385016d0a4e14985eb0dae419c41594e9090a05c494e86890c86196c02cc2c300b2031426c42938bd619242d383550bd61b5cb248689090a02da02cc2eb0dae0a4c02c9674870b0bc42d385eb0dae4404324437f855e20ba1bec0850e6106fe52081be80ab064402a410b9272042a07dc58701f501260b8804886f716747b94379abaa04720a8c19702a10afe26382be849b033c40a418f849a24720aec18f02b90dae7638d1086cb16a424b43638426094a16ec2dd1b2d07860f081fa86430c84b36435f928626644c34357a0a243d48ee862723a10d2e0b28e78826739dc099433f9ea20dbc3b9433d8b7a199c09e4331896e3da218fc37d0c46174a18bc5630b8e49ac6f44311842607ea058c16114922b140c882e305e22b9457784f51615000600080b080cf00040334027804e132206ec02701b908ce0138232861700042cc409b804e026a180c0010e410bfe0138316800b00040024111804e044217cc00108750bce013891885db0004aaf406580020192173c00106c50b86000906085bf009c61b42d98002437a16bc0271c590b5601388da85a7009c47042c9800241f2162c001147d0afe01383e4805b009c01642b1800240e2154c00111d90a860138fd0853f000466f429d804e266a14bc0011bcd0a4e0138428851700044d542818002244213cc027193509d60008e0684bf00042b94251804e198a127c00112b9092e01387588487009c452423f800221c211bc02709b9) (ReplayFast.packedGroup 6 0x541dd80aa8007000400a83bb25e60efc001800b030e003c77783af0046269c5d74023884e0b949d484330549003e10c801507764bcc000800301520e4401f83bf2b322b52005c001002a0eec97980a9002a00041dd83bf001602b4b0d802918ba38cc14d400b802a0eec00092f31dde08640148ad48007000400a83bb25e602a4001800b00020fdc05186490451002e000801507760efc97980031f9e028c61a83af07ee186c32480d50515000e00a800107764bcc7e780ad1ec1000600a83bb25e6169c0318621075e002c12080030002259430d81850be2136c12e892d116e16bc78983eb001e3d941d18f60801f169c00a83bb25e6018c1d7800112ca002c00185f1030a090412e862109b60efc0078611125a186c45b85af1e260fac10c82c115aa268c5d74001802a169c1df83bb053200044b8821925e6585c48d800e8003018c10c800b002a0efc14c83bb05e20004322800f0c22105c42b86c902be07245aa400f80c6169c00586dd04d6190a005c5a700c61b7403482c300160fdc71c400b80c61b742d380150af60b0c30985d10b6e193c1dd802904e601a410c83b3075e0efc97983a9005e0124005818b004a06a417a800f004654242e788bd0c36078c1d183e31142115a011c015077e0eec9798679224210f422a82d11d420e8c7ae400f853200d401186071d7e3b5c7b591210662157c2b28e730fc206b4007873c806b41bc01a8fd2805f00542bd80630dba16dc2d383af005e019a034c2c3002a169c1d783bb25e6063a033c557046e3882031c01507660ebc2d383bf07764bcc16582cd0052566403182e52c2e0a142d485d105de093a031c3bf05320eec9798f630a5a02b403182c900ba0412031c0ef028d009611581a8802b169c031801500d2014410c802505e20bbc1bb85a9078a06a403389a30092050448d810b03ce0a5a031c5a7002a009417882ef06ee060c2608465002a009417782ed00d20144134826b04ba0864178829904820ddc1e28365091a246ca9a80eb00c621fcb0989c32c2e0cd488880810aa201cc118812d00f226bc93282010c420c1476e412d85da04b44178a9308b206aa03cc29926b60ccc3d887a90f161f5c184895706724d241608bc6802b01a41e786e1002a0b2c03c81a7895e069a03cc069004a169c00a821902820ddc14c82ef00a2268c0568ea5037e0a2c42a87890f5e4d6c0f28a4a802b169c034802505de08641e786e100a2097416080291732259400a827700f2268c0e24015923624e41c58015003a45bc19641c5815a0b94752828b203e55d40e2407980d2014401285a7043209745cc83cf005225942608f79095e0d94143807903161314107832c83cb02b43ab81b480d301a40f285a7040608741b78eee843b169c0f28203078a086401282f105de01a41bb81c302820dbc5d582951f9e00fc4d7825f067201ecb2080850f7a2a4a101c02505e20bbc0f2837703070f14033c0ad00ce08745288af703062c3a034c0a902ae0e2c26680690aaa169c012837705e208641648b3b11ae02b4033821d161e186455e41e5a5e602a497985a7004a0cd4101862103ca00a4177818705020184042861a83cb08b40f2420383ca4bcc2d38025007e0b9410c82ef052a3f3c2318ad503a600a404282f883cb4bcc2d38eef015a0c8c1e7802505de07941fb864905ca0d7c14582bb0019079616c816f03ca19241ab82e483cb2f3c1f880150d7d02ae97980c50151009601280ab03ca0e5a055c0ab004a4bcc05440ab8156086410182ff004a0794006836f0b4e0d5407f88d71ab50bfe28c8b3a83cb169c0f2421da67a291c3ae8afc8157169c01280ab043908b610c8140843b00940c34203840616a41b28cab0216130422a8dd68407169c01280ab00d2061a0f2c0250155063e4b28028804b079414c8051059a0b0c36e8613195624e41c58015004a063c07993f9272a120ca8685d9079e087417f864f1c72173c1fe89a319e626c466380ad1ce5063e16686dd0586184c49c838b004a32ac0f2818f0b6e399c88a85c509823c7417b418f859a1b741618613127215e411b859f031d01e61c590f7003a009403c8c870315079e03c818a83cb086448d81e512721b7416641e584320e2c00e81e709fa4ca4024814104fa01e487b818b1b86262c21e891b09d6070c14c837700a20b3431086dd1cce126417b84c108aa06940a98cf5079e0d540f290e5013e20bca7881ff88e6426a0f2c58b03ca3a9483790710102138429787f10f6651c47ac41e583ca0e8c01ecec3007a3b6a0f2d1211d26092474841e39f6a0e8c75e8f9104923eda0c7c2cd05861b7471c414183ca253c0f14105837220bc0a340db811a02ca000cbf718861b5400040c38dba0b0468040578d423a4a022c1410ce6063a01ec249224100d61ad8f42802f00d410b40078aa207fc1019641000d00360068011921a061a006c397030e4594851822d22c606b400b8fbf001a170c0a091050aa2004401e910f04924b2c39e952f22c2015c8ac831509fe1cec2d89156807b0e5c0c390a322ca005c7df800d0b8644142a88141002200f480182cf22ba458406d94450b96011402b8449100501161cb952e807b483439e87e122ad00461cb8187002e00342e180c32146459409d8fbf220a01cc0a09161006606b4979827501460d541b4900122b2)))) (q (q (ReplayFast.packedGroup 6 0x8342f584892502005c18381eb246626f42d2853b09ad01ce03580590be617ac2fa84850912510c0398307072d01ce062832300ae01cc1d7837c80e7186c00b800c80d724dc02cc4850db61a2432d82f11fd64a744c784b302e201ac9fd8059001d01ae24286db096605cc0b8806b07721a2432c865b05e20bac7f5929d131e122410e82cd00e602f421183492b7207a205ec5a5076e0e3445680e9080501ce2618bcd0a36451445683b680d7121436d86890cb2196c178898f00ae0e1c0b5824301a203141b0832705e60b5416681e1250202f438b89950b3501961cc90ae805b00b4610811b012601ac53f806526a22d32032c02d1842046c0498023183201ac53f93bd0fb21e9c23b810b00560a3404283a717ba0ddc33482e31316009403295a704a63ec2035c093004600b46108c1906021c4c3ec87fd08e60ba43388bdc805b008c60c82f514fe0bac04986d1023623745ee40238236024c0358bdd004629fc1468c2105e2008c53f806b013e2f7408d8085032201cc17e8177181603e407281430e521c9438e8189012230041dc817b17e9008e097877d00d6024c244802b05de05dc60580f9025e11fc916811b032e06940398bdd05fa03b4a5b811326061a94351802308c20ddc0168383039a3002089c09f17964a04163898280e701ac5ee812314fe04840b18165023605dc605807318020ee45fa842f0efa037c0a84073812601ac5ee812314fe122461086c5005611fc090811b075215bc0e986a308c20ddc9b4929680d70bac049802b1842046c1748a7f057206440428809077a16540e783b9180100be1b7802f21de0d5403584fb2026406c7ba83250f1e4034906822880d700bc003806b02263e42035c36f005e001c08990cf074242d2017c007005e0d541b7841500d6189c3149331235501ae20a806b03e618943fd91a280d710546fc402f800e10543248355005e0dbc2a78df8805f0dbc0358007082a19241aa854f005d01ae0898007800e0d5410c82231f96170c00694330f2e1d1c3c7920d0fc24cc4884837b048201ac0398225059e082c0fe4007801a001c1b983a11f91001e0d6800d04320d54a1982230b861e3c3cc920d06460c4c1d0839306d202540f78fc109fe4cc417d8241049249040038fad0b5608b20d6c36906aa003410c94330f1e0c4c27981ad0aba088c6ad85230e7616ac2e19331049209040f7839307421e6490683231f823eb417d8007045b0b3c13a823c8453082ca6642238432088c1aa93310019088e120849a8433003419180fe83d7256c82a848504650116274804483a305a40e8852d03d5082e103803482d3082c0b4809717ee22fc3c4870d0f0a1d3c0cb8b0b246e30b410c8c4906e2070c10ecfb1006908665fb820f18861b7c0b480970e0202148b48a8e841f1284019420b9e622c2a101c6950736165a100c0950ade1b140dc8a4701220644042926883f707b404a400180020c420f0c00103c1035e00080d6812f000404b41f18002088a04ac001012907ae000875283cf000486541e580020d1a0f1c001223d074e00082e683a300046fe41cf800214320e4c00121d1071600090b2837f000415441ab800240da0c7c001136d061600082608307000474a415f800207420a7c0010df505260008b70828300040e7412d80022632094c0012a2d0466000820a8217000437141058002299a077c00116f103ae0008be881ab00045a540c380022e7a05bc00117fd02c6000814e815700040a440a9800229f204cc0011751024e0008c1c810300045db407b8002305a03cc00117b501de0008c1080eb0004094406f80022efa034c00118dd019e0008c0880c700045574057800201da024c001183d00fe0008bb0806b00040fd4033800202da017d33120ad00a60008bbb0ac62eda012c0010231008e00e86ed05ad006e528882f148d005620a854721b5003e2f58fec80173b747e38f708003002c0118241053200541e2802900020bbc05840018052008c0058025002a0f142d383bf00a21884120800f0002162c2f88b8d03d606147a88491006612e400d40298046002c01285a700a217c4710802f0432030a00ac023004a17c400a80250b4e008c10c800b00a23884061802e802b009400a83bb001e169c01182f10432002c14c80ad020a00a4b558cc713621b2442b8fa8805300942f88022802b002c0128051001e169c00080150002008c005802505820f3c28a8051005d00565d780152d550096011800b04320b2c012825d10a1009600780250dc245a400582cb00a208642d38035273e0f140e9802905f202142484035804a002c028800f005e0f1416e402f801e169c0008d591346584c43f83eb07f20fdc1cd8f551da63d2c8008eba804b002c011800f004a097c10c89af011e0ce414c82f1012601ea012c00b0596008c9d483910011008e00582cd0dba169c1618e3900a2000400ac01507ee0df200ac0011ab1003e000800f25e60e12007c001126a0dbc1c2400b8016061c000800b1ab2031400a886d001e1ad43528f51070a18a41a282e4801f00040058d59018a003c436801580ae3b6a007c001001635640628f5100de0e12005c2190b4216a42aa92f307760da41b9836f000254bc19f8935013238cc3148281103236a417293a90cc241640f880750671000e7d08fa707263e7a000c0030002) (q (ReplayFast.packedGroup 6 0x4fec006800329ee02ec01a821112c2062c10d80e904a204e2050c4af0dbe1f4405080350006084c48986310a7e144c128821f0409000e0018dc503de3564486833e81431f447bc8389070e012c050803481871b7c00b85cf07f617c4061800d095e02ee26f80e5127d007605d86df00aa59641dc8173006a0074414963319560e2410a84d90c6a055c4f8401d806a59640b983b927f21b7c02a836f06da0c9c49e80ef0712592c10a801d12c503be01a8017205a03b42e785f107fa030c00680e51d7d03b649e829d1c421562061c0a9150229d407e8a788177015430886df077232ac05d80c32d5203b49d4889e81db0d8406ac3691ab1030e05d803506ce230429c853f0c221b7c9d4965f2d9a37c416181811156092caac955d04f101560bb8054815714fc12583590ab10206024810f1a82300a02ac08105da02ac06180a9002e012405886df08f641b41dc8173016e024402a87050e0e1ea4393884d00f23f6c9ff837707ce18641d5898b01aa15a417182530429030e04082ed002e030c0878a81181a03e46bf87050e161ea423d80ed0772300a076c10f01224a5c1bb8fdb17be0bf4091823a8187020417680c301da0ee40cd40ed826a11e42b186c50ade165c40488010e5a1ebc3fe9409036e0b8c4c5800d277e059423d93370265030e2b186c500de014c1dc8a7480df158c362847900dd02ae040801708f600b4055815f015201240338479086201ac0288f608157004405580110ac614a4061812702fe29da061c5631ca210c409a847923a5020623f93f705de0202055c10f1ca23032040c01107860b340354011812a02ac0408af7002e2bf405680110ac60bbc31082cd1ade121c8c14011815a020457b801715fa025405581b9148e0a3457182e300220032040c0950156020417482e305d6291c0068afd0baa25e2040cae3012a06e40cf80c305ea020457e40c395c6025406181b8815706e40cb809501de2bdc0768afd0156020457140ef812a03b457e81b901562b8c1468a4727f20b92076c0ab15c606e404a801715ee0bd4061c6d111ba291a055c2e5018602ac2ec8afc815706e40cb80950d8a02ac57b80ad24ce156c2b187d90d2a3a02055c2e501da030c36f8c99015503b604a86c501860b9457780ed15ee4fe452380ef085e05dc57940ef812a1b140768af705ca1b7c0dc80c30cd20b8c4c5800d01ca03bc0a893c301ea03e414c817d15e61ce408040ef8372065c0b381170e3e1c2c6bf40ed83722bbc28382e3001a039407740c381862bd201fc03f2049030e0618af701da03be1748a4681db06e46f68094818706e404a819705ca005c9fc8afd148e0a2c362856303b502ae1dc820115e101663108058814740443289014813f12547b24015802a42bc0de918881333e1411b408b84e20914006406f8572202441b9316807f0c6c4044029859218aa008c7570ac620dc33e400d813e003403786d32ca20042006c7890e1a004401f8029001a005c0458a6b00aa0262045c029001a1e1c402806f007e028c812808a814701bc3b4801081330ee45d1408b87722982037c03f0022003400b806f020a4c8c15c8788807f00a400683b9001a005c01f808b174500fe055803f0186158c051403f8022205c3648011033a0034055859b03560c343c4877f0f0a1efc17480ef094e00fc23f800d22d205dc35186c3013102ae364800d00224fdc23280ab012203b418e809481db00440ce863a815700440ce863b0185028e00880c3033a166c0838d6d0a522b1a045c00d002e01bc00890190d56166c14c82a3069a2dd2014c0ed011600a400880a30ed2290a051c0ab0146166a076c029001a005c56940ab8022407c0148ac481170254014c011033a003400b802900de025c364808b056e0c740b286a927f20412045c011203e166a014c011001a005c0ce80290b36063c6958d6d203e078a014c011001a005c01488bf0f0e201438080850146022c53540a3a7f20032045c0110ed2158cae18a5e80530a64006834d128100460068011013e0664055801703aa4fe42bf81448023085c04f859b01564dec28581cb001a066400b81d501560ee4811814c801b00a400680110289003604f800d011600a40068b9703aa1764471810c802300a417481d70052003404f81a105ea075400880818caa18aa014c08108ca00340518029027611ac53285d9052601fc5c840298146020423280ed052600a2076c0810cf20204532809f01460044040800d033e1b4407688bf29e21e1438e93f502ce1194006811501be512c18181fe81db027c15b80ac8147027c006808ba9da166a040c00d25a6027a018d27f01965922014c2f500fe297a008c09f001a00440c1885f01290046014859b001a00442ec939500de052442b4011801a00fc2338010805353b4006401183920adc04a400d9bb6071c0408acd013e22fc3c4870d0f1a2ce40ce86d300220034485890f058619ec18e870111b2036c018808b173a35fc38880c1224209f47d8401180a200360c3800d000e22cc051400d8146061c003800d17260d7400888e50052461a068c187000e4bca05ec6b52ad1016629681fa802f01642fa85eb1ade005a039c0210746542a00bc0590bd617d4166801700d7001c0c34017890a01ac03980f100b217d4242807305d656dc36d84b302e201ac2f385f300ae) (ReplayFast.packedGroup 6 0x2a4092846b25d100de14986d1006e18b453940378da201fc1218465259e1f5c8fb87790f5243243168a7114b229d49d6858712d629b2015c0030056008c17a9595003a00dc05881352a7e0bc43ec800d0e4e17643a08108806f000c01582f52b2a00f400e803708ce00fa01ec037087a00ac00182f52b2a19b400e801102ca059c844803c806f000c015802305ea565400e803700a60c8403b40538bd61974b338465007f4b742524037804600ac00182f52b2a0074008816702ca17ac33680370cba599c232803d894a1f6c3ec871d0e4e501c70d9154806f01dc36882f126760acc006402da7de1f5c3e58653072a0e842348bbd0bee01c432f402b803a000c008802b006e067c01a802d007a014c02484a30fb61f7438e870b0166059c01f4053803a00dcb3687db0e3a0c840b38011000600ac01a802d007a00fe1778e1b001900f61aa812d265e067c0548a75150259b419080a70fba02346a98805007e158c8ff8525010601741bb83af074a51948da40378056043c09a801d05d206dc32a80b10ac6353a015c02b021e02c490e801c8057007409683ac803b008c0018011023a01ec015801d17e214ac149803718350076001802b023a008c00e8bfd012200f460d807f05d611945ec8123010a1caa01ec00300f61b14015801d023a2ff411f803c803b00ac001807b023a00740378c1a803b014c0018ddb00d60b0c015800d00460bac5ec962d00fe301c1bc80f90039014e001802b05e2306c03d811d051a056a015c00314f60bbc015403d8ac6014a015c003005a04746ed806b058600ac53d82f51836065c1748bd9007a017c5fe403d800600b46ed806b058601440068a7b05ea306c03d803d0069017e03d86c5023a15bc91b86f50e0a0cbc13393a9081e301a01ec0a71f620a0c13e822b0ac600f2016c003006500ae0018033000629ec177800d1bb601ac02882c3005600d40538fb1050609f41158ebd1daa092478a402b823a065c03d8bfd246e1bd4384832f0e3a4ea49928c0680470044001802b005a008c02f82c9086e08bc6f9819a80bf04746a08bfc804700b401580230006004402f811d1b5239440358c072c5a0b2a02fc02d00060b240158023002214a415e822f238e52b409b962d024d00b600182c90056008c0168c131832046c72684670fae47dc37287cb169a02240b28091180201741bb8bbd269630841758bdc80bb161c6ea81bf01a900fe2ca8563021e37b4540402b8006024c03d80110162067c15e805c8047000c97980c9039e0f7c7b14003804600fc0018017002200ac28f852b02da05a40cb86c50ac6014c5f593f914e602146bf935108f21c1c3868b410f4e1ff440483a70b2e0ddc34a90a11dce19d2015c003007e008c00b802b02da05a401b93f914e500ae001803f0046020400b802b00be00dc0bf8d7f073a0e4c382870d25e61f2c404864d100e305423d8177016e3d8202fc02b00460204001803f0646005c087856300be4bcc04f405f802e043c23c803f0ac6000c00880232b8620243bf8081064624347b58ce100ae11ec01a81091f62576c1eb86e68057008c01593f9026900ae0118081000600fc008802b121a4fe419180171502158cae18ce11012015c38683af1aaa02ba015c00325e6008c01f801727f2021c5404023807e000c00b83df039e00ac61080230236304c01b846d14fe121c9798f688057000c979802a806f158c0bf402b8056004415e85cd030d00ae00181cf07be004476082bd030e0b347b78ed9048213b401b81c10e8a1e547b1805f000600fc03c808107be073c0508f63002e3dbc21c802a8143005c0438168810302840088003007e01e405d8080818700d400081e112c20cf405f40bb834a05c436f8017095e031467680bb02d229cc2b184791ed502ee2958f631ede158c05bc42f1819020605080810dbe01e401f8003002e0044b2c80c507ee0fac8b480b70a563d8c7608f6f1ee23b648008f5a816f05b40b48a730ac63f9a050c079014102060408079018a028636f803f002e45a479d8563021e2a040428e9a810302040d2816f031a01e401f8003002212bc05080b707fa19241348eb2816f01e401f800300223ce429592b11e1e061a050c0df0dbe005c71c85b50b9e0ff41368f391e7614ac1fa858f02d229cc4bf8dd717dd020636f965901020fec71c40818006004401f80792cb20fe479c852b02da065c00b8169195e037c36f8bc3256203dc0c3811505861c6479d826d05563cf203cc00325e5015601a820724ca443201fc03f00aa01dc0bb806708f6000c04b801700924fe497980a9085e08e202ac0b1032e00fc9fc80a9024a005c024847125d202c201fc00325e6025c04983df039e451a00ec71b02b9000e1dc800300aa005c00e80b1016e01dc0cb815f00d60b3402480b1246e1c143e582e3094e01e200ec00300aa005c008801d0102005c02a8003003a00442b18de9101200fc0cd831b021100fe00b8055000600740088bfb002e0154001801d062e004200ecc210056304c60086c50de1000e36f8055003a000c19383f7006a0ee4257836d09be03b2001c3b927f2015400b800301420214058810f033600fc08440a181522a0453a803f14f1000e00b93f9000604d40548a8114ea0bb41de40038dbe01549fc801d01861f4400884af0142184c3aa8e3909be))) (q (ReplayFast.packedGroup 6 0xb402d8031029e00eca5b950505d60054108821300d20d8a00ac02f00360ad400a405b805a00d40088263030a0f7ca5b9505069a026c1748955042206a424e402d806a0044131802f019e019c06983f5244a016c02a81df06c607844f8802d0215016e008826300ce0fd491285c12a0a3a2416d83fb08be00bc17480d30b9e00346688035040e000ca3f80df0442016c4b2809702d21b4c0358211042612740c6830f0f0a1db4482825880d700bc77791e91ab62924581873d03b21d8a034c49d0962042a033c02f0022098c006800300c7192401d818680ab00bc029ceef003500b6324809907ea489456f4011802200b413282cd005a004401788c100aa0dd4928821d006a1704132863d0c6e014c05a8c8501ce007c2ee835280a70044016802f118201541ba9251043a00d431e88c101a6099449e8d8b00a50156016801104ca0b34016801104ca0b0c016801104fa087431b863d006a23040698265127a362c2e282f701720f3a016c01104ca0034001802d0035012e89c8024805b00bc00ec2ad030d00560178ee31e3d0046008801504ba0034017801d074235aa00ac01104ba00340178eb704aa3cf2008c04b00220d549988415002a170c12a802c8097012c2778f350e7a483402a404b882a06f46da402d87423f32008c02f006a061c01696490c921a9c3028d590a8a00cc0f884ad0022484c41f834d0095017e017805d9d363ceca668ef880ab00bc74d8f3b04523be2029c2f7023256da017c02f003501260119330807f07e401ed63510a900be979836f007a4bcc0178eb91b7a014413180d100b2040c40c402f807a4bcc1aa969300a203440f9803d048200bc06591a900aa3f62017d2f3121a00ba01ec00d00a203441568002805b008c62e401b807e00b49fc803d0006066400d809524f61e24029804914ad014e0018199012a02b431d4049815a1d5a01ec01b007a06ec04a80030b7e04fa01ec02d27f200fa016c03d005a00f400d813f00060b9415d803f0332025481183b9036900f604a803f00060b94024803d00360ee4174805320322c52029c003012a57ac3c187fd015a40642b1899115cd00f617280950006407c00d8b0b0332079c01e4049812a0b94001901f00360ac400d8003007e0b9404a804920320652024c003007e0b940248769012901260ba8094807f012401f800d00060664029829905760b940198059806238ca029c095015a499c3f1878b2b5a000a024c0030332006c04a81c5007a2cb201fc0030332006c04a80ad007e071431f8b2c807f0dfc001401b802e0bc400682f500060abc04a86d3015a006c0a580e1010a051a01ec0ad0c7d00de15b81868063032c29c86a706ce00d4018965f1be2214a018c03506ce0dcc06280370c0a032c35380310a7e00140888559034e009201bc03d018a0dcc06585390a7e0d546ea80a71f620ee401b824105e20bbc01f8613227e05e402482bf091a2dec3f3824a80930b7c5538f36807f0bbc17180cb0a720314b4095150352062c67f845101b100de0628037019614e400683dd0146012400186130522376c1cf933c807b031406586a7006200dc067803d04c600fc0538fb107720d8c36b8053051208ac17b823504960e046534053806e098c29c8049ad0254541a1403f804a00141a6824c807b03ec0558005096900de01b82e305de00d406280cb006e022c1788367007a0d346f1403d804a34cc6ea4037801a0dcc0658592805b008c0b04021804201cc7cd90ba805740d41154023805a0b94015835525e6008c00b800303ca066415b8187061a1e24396803703da074403a909505c6018c42680ea806f0d54979802d05ca000c01182b7030e0b2c139802b0332005c0f28035040e09041ef88851ede3b640e1847d056e066418687850e3a417c0aa806903320adc44288d30b061c0428192cb0e960772016c02b04820d5497983df00b23dbc76c8035040e5852015c35525e635bc1668186805301d40988193058a499a011c355006500761bd8ec304aa3b6a00cc415003100462668585093220fa001c037000600ac008895707c6105c01e801d0052067c0968bb5004a17843ee870b01b610ac90080b3180a019c4a88083005a0224047856321262d141bb805c802300f40018025003a00a40cf8037176a04b425487dd100a1c2c3eb87cb0fb61dc40158011086a4804059816502ce023c01183d7007e30545f78077168e58b42ad8bc50d320a9c2c8827a8047008c0018247006500fe97284450886080c024403d803a00a40cf80370056008c001803d007e01244ab861123c60cbc10786f50682300a01fc19f0bc21f743858435085635fc91b82ef14ea29cc53b861101c500f600e8029033e00fc2f087dd0e161f643fe87db0e3a11cc0088023006e00f4241800d005610ac15980b302ce22e406f82e928960c0c033867117ad00fe006803700560074001801112ae0acc9ca82c300d6083a01ec12d1aa60d2c0cf8d5301522a042b1855b0d2a4ce2014c02b003a00a421581268053008c00e802b0052042421a816d006e043c00186110162478c1a082c91fbe066a014c037021e00740018653005202c201bc01d00460bd401b813505e200342ec810901621b440728846806f008c17a801d006e00f42ec8076807b37b40d1403780460bd400e80032b2a0bc4175800d006e) (q (ReplayFast.packedGroup 6 0x400f80048003001c1b98009000e031400081590021000600380030012005c06f88c1053221543c2876d001e088400686390a7214fc00a86af00020c2ca2b83ef017a0b4c88140158a7e14e431c8209087e0944881400d8b9a002600388c1018a003429f853900120054021945704fa101472d801d2ab100361c780098006002400388c1018a006c32086390532147c42a87850e9e004c0e1821d05c2101c23d8cab0031002600388c10596006c062814f0282000c14c851f10aa1e143a78013038608740048025080a101c23d88ad00310026004800c800b001407f401d9f4600d200bc2690019004e00281f6801f001412b4007801e002c00f8006801f003c00582f505e2005c33688e5000a56540058003006a35bc00d8309040e42b4857908b1f161e2427085510ff21f7c2b385290746499c14f400f801e002c001801d00350046002807306a1003e006800b00b20034007826f000a002c35b400f800a000c0f282ef006a002c06382e51f9e3bbc14a82ed061e1e243ef800f01be098c008923309a6077c00980290cf604a2009c005018e0b94777923313e201047e780032a6a0fcc1fc908d004e0d84032834f00c1004600290ef040e20648fa90ad215e422c858908f214a16c4713400f800a1ada005c00f0066004c9fc800b001e00ca005c0130016090400b82f70dbe00d41618eb3127a16dc6c585ef0075003e028800f0022009489c8019800a3712008c01100160904422400f801e0ff4010400f802200841fb828f2896003c193800b04820bd4150801900690086010800f8022002c1208035059a0b0c108861304fa0a0c0158cc3001e18f40294015800a013c0d883a110d1004600280150022006cb09887f07423b3c1fb8021806a3ec400582411d66009200cc93d0429005600889a3003500460058011002a0014001800101be090414c88550f0a1db412d82570b9e08841668e2105863acc4b5900a802b0004008800b0482004c66480150c6e24941fb80bf06ea199c28d8236802b54240054011800a002c1208299000621543c2876d002601fc00a80df04ae096c11085cf1c422404066804100210056005824100260b0c13e8613001e18f42f780c280270e3c0054011800a173c010400f90d200148f28edd1d5a3a4c76580451dad002e00d8051001a00d4103826b04d20974005800509263b7433f8ed91d963ab40d98ece801700d40028299000621543c2874f040e09a412e800b00ae3ec40e181f480170a641b0800523ca3a4c0fa8edb1d963ab47648ed1035e0134060831509ed001600d8005005e00dc0014005800a0034134802f23ca09ac00580c509de070439e920d006a081c0078fb100be4cc41aa8056801f002c0078005001a0b0413480c5002a00d2007c005001a09a400580c504d600bc8f284ef03821cf49068035040e008c998805c801700d41038005001a09a401791e504d6006c00981c10e7a4834016800b00be003c16091f512ca4cc2007c00d04d209ac01791e50026070439e920d006a081c024805e801700d4103800500360034134802f23ca09ac00981c10e7a48343a187ef05320064005800f002219fc1f592650061006601681c3007e000a007c02f00160044a6683a31e0500161208005006a006400785cd058618e4320803902b200ac981828300a900e600780190036173431c82410586147c01a80030532001401c801705ee011c0e1803e808f3ec4ab4825100ad00e6320863904820b0c01a81a900aa4864108800112c2182c12180d6801f0064007803907f6018a01cc00f0482006400285cd1d663884aa58697013a018a007c241003200d4002804107fa173416183f9019a3884aa58613001e2404113802b0506085200cc0391182006201cc02f0032016c660804705d2356401c804b006500e62f5832b0071011e00c8cc10c6e18f42f58241058617bc0234063805e181202dc241003213e41618cc10bd618f431b804700b60fdc9fb405b8482006427c82c3198217ac31e8637008e00d4002803300a601567d8802480a70fc427c8211000207840ef82830b7604f41948939025601f406e4047806a001417b80c32ad200ee938833c805b00bc4e19613299a21fa00cc005005e047a008c005005e0dec7b78ec31e3636947b2400b800a00bc7558e911d2e369475140058016170400284f9006a0d64001802d07fa003403683f70022006c15683968023034c492804705b6085414782f6801700640168005018a00d4161827d0016010406787652a960b32005c019005a0b0c13e8005018a00bc008800b0035004600c802d058609f40068005018a0954008801a803300b40068005018a0064020803500aa084c06780a5132603cc0668153093900c60178f091d62152c77f402d800a09741cb801f80060adc00d401584261444b408715003e23ca008c02f1d5e3b02002c01104c60054161801504fe00d4008802d002a00442e68005002a0044131803504fa3ec40678d2f0c8216dc2c08031049608d417b8017004900c600a803504fa3ec402b4005802a00442e6801104c6005414c800d01be088400188550f0a1db412c85cf006a09f47d880051c7100b6113822a802b00441318003002a1d3434d84cf098e00b401d803111e100ee017891300a500b6006802f06d6018a00ac03500060044131800d019e) (ReplayFast.packedGroup 1 0xc00d8001056e0342000c00b0006147c14c803d0036000400981c3043a015a000c007018a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36826 : (runProg 6 (evenMask 217) (s36826,get4 s36826 0) p36826).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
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
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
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
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [30] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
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
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h4 h12 h38 h76 h84 h86 h88 h94 h96 h102 h104 h106 h108
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u82 := (R u94 (R u88 (R u86 Z1113 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36826 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3827,(R Z7031 u70 70),(R u1 Z3 1)⟩,⟨(R Z1046 u22 22),Z4839,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R u106 Z2184 106) u108 108),(R Z5730 u96 96),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u63 Z3024 63),(R Z6488 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u38 Z256 38),Z4138,(R (R Z7183 u82 82) u108 108),(R u38 Z256 38)⟩,⟨Z1371,(R Z5147 u96 96),Z1371,Z1371⟩,⟨(R u106 Z2380 106),Z5871,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u94 Z3213 94),(R Z6696 u118 118),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u79 Z551 79),Z4382,(R Z7397 u118 118),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5271 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2598 49),(R Z6056 u70 70),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3378,(R (R (R Z6788 u4 4) u85 85) u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z751 79),Z4638,Z7682,(R u79 Z751 79)⟩,⟨Z1911,(R Z5536 u96 96),Z1911,Z1911⟩,⟨(R u127 Z2847 127),(R (R Z6214 u82 82) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3614,(R Z6898 u70 70),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3861,Z7055,(R u65 Z26 65)⟩,⟨Z1235,Z4877,Z1235,Z1235⟩,⟨(R Z2238 u108 108),(R Z5752 u96 96),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3071,Z6560,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z340 79),Z4180,(R Z7226 u82 82),(R u79 Z340 79)⟩,⟨Z1399,Z5182,Z1399,Z1399⟩,⟨Z2454,(R Z5966 u4 4),Z2454,Z2454⟩,⟨(R u63 Z3247 63),(R (R Z6725 u4 4) u70 70),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z618,Z4432,(R Z7592 u108 108),Z618⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5303 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2653,(R Z6090 u70 70),Z2653,Z2653⟩,⟨Z3437,(R Z6820 u4 4),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z768 15),Z4696,(R (R Z7761 u108 108) u118 118),(R u15 Z768 15)⟩,⟨(R u38 Z1943 38),Z5564,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6254,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3651,(R Z6924 u70 70),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3884,Z7109,(R u65 Z70 65)⟩,⟨Z1288,(R Z5058 u84 84),Z1288,Z1288⟩,⟨Z2316,Z5784,Z2316,Z2316⟩,⟨Z3115,(R Z6595 u118 118),Z3115,Z3115⟩⟩,⟨⟨(R u1 Z414 1),(R Z4234 u84 84),(R Z7264 u82 82),(R u1 Z414 1)⟩,⟨Z1424,(R Z5222 u84 84),Z1424,Z1424⟩,⟨(R u49 Z2524 49),(R Z6000 u4 4),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3264,(R Z6745 u4 4),Z3264,Z3264⟩⟩,⟨⟨Z689,Z4502,Z7619,Z689⟩,⟨Z1796,(R Z5454 u96 96),Z1796,Z1796⟩,⟨Z2690,Z6124,Z2690,Z2690⟩,⟨Z3491,(R (R Z6851 u4 4) u108 108),Z3491,Z3491⟩⟩,⟨⟨(R Z889 u22 22),Z4730,(R (R Z7810 u108 108) u118 118),(R Z889 u22 22)⟩,⟨(R u104 Z2065 104),Z5586,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u113 Z2947 113),Z6292,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3721,(R Z6973 u70 70),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4010,Z7149,(R u65 Z130 65)⟩,⟨Z1318,Z5107,Z1318,Z1318⟩,⟨Z2345,Z5853,Z2345,Z2345⟩,⟨(R u127 Z3162 127),Z6659,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u12 Z460 12),Z4340,Z7322,(R u12 Z460 12)⟩,⟨(R Z1499 u85 85),(R Z5246 u84 84),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u49 Z2542 49),(R Z6025 u4 4),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3298 127),(R Z6767 u4 4),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4546 u96 96),Z7648,(R u15 Z730 15)⟩,⟨(R u104 Z1845 104),Z5495,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2764,Z6168,Z2764,Z2764⟩,⟨Z3553,(R (R Z6874 u4 4) u108 108),Z3553,Z3553⟩⟩,⟨⟨Z961,(R Z4781 u84 84),Z961,Z961⟩,⟨(R u106 Z2110 106),Z5698,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z2991 u42 42),Z6428,(R Z2991 u42 42),(R Z2991 u42 42)⟩,⟨Z3763,(R (R Z7004 u70 70) u108 108),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3831,(R (R Z7036 u70 70) u118 118),(R u1 Z9 1)⟩,⟨Z1141,(R Z4854 u96 96),Z1141,Z1141⟩,⟨Z2189,(R Z5740 u96 96),Z2189,Z2189⟩,⟨(R u63 Z3037 63),Z6539,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z300,(R Z4148 u96 96),(R (R Z7189 u82 82) u85 85),Z300⟩,⟨Z1381,Z5153,Z1381,Z1381⟩,⟨Z2390,(R Z5935 u108 108),Z2390,Z2390⟩,⟨(R Z3224 u118 118),(R Z6704 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R Z562 u76 76),Z4404,(R (R Z7432 u85 85) u118 118),(R Z562 u76 76)⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5275 u84 84),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u49 Z2610 49),(R Z6067 u70 70),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3394,(R (R Z6792 u4 4) u85 85),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z755 79),Z4648,(R Z7687 u118 118),(R u79 Z755 79)⟩,⟨(R Z1919 u102 102),(R Z5540 u96 96),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2855,(R Z6220 u82 82),Z2855,Z2855⟩,⟨Z3618,(R (R Z6904 u70 70) u82 82),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3866,Z7067,(R u65 Z31 65)⟩,⟨Z1248,Z4889,Z1248,Z1248⟩,⟨Z2248,Z5765,Z2248,Z2248⟩,⟨Z3091,Z6566,Z3091,Z3091⟩⟩,⟨⟨Z349,Z4187,(R (R Z7233 u82 82) u108 108),Z349⟩,⟨Z1403,Z5187,Z1403,Z1403⟩,⟨(R Z2478 u40 40),(R Z5980 u4 4),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3251 127),(R (R (R Z6729 u4 4) u70 70) u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4460,Z7597,(R u79 Z645 79)⟩,⟨(R u106 Z1753 106),(R Z5307 u84 84),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2665,(R (R Z6096 u70 70) u118 118),Z2665,Z2665⟩,⟨Z3454,(R Z6825 u4 4),Z3454,Z3454⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z4708,(R Z7766 u118 118),(R (R Z810 u76 76) u96 96)⟩,⟨Z1977,Z5574,Z1977,Z1977⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6270,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3680,(R Z6931 u70 70),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3963,Z7114,(R u1 Z102 1)⟩,⟨Z1296,(R Z5063 u84 84),Z1296,Z1296⟩,⟨Z2326,Z5788,Z2326,Z2326⟩,⟨(R Z3121 u108 108),Z6607,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4242 u84 84),(R (R Z7270 u82 82) u118 118),(R u1 Z426 1)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5229 u84 84),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u113 Z2528 113),(R (R Z6009 u4 4) u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3268 63),(R (R (R Z6749 u4 4) u82 82) u85 85),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z695 u30 30),(R Z4514 u96 96),(R Z7624 u108 108),(R Z695 u30 30)⟩,⟨Z1809,(R Z5460 u96 96),Z1809,Z1809⟩,⟨(R Z2698 u84 84),Z6135,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3498,(R Z6855 u4 4),Z3498,Z3498⟩⟩,⟨⟨Z924,(R Z4757 u96 96),Z7814,Z924⟩,⟨(R u104 Z2075 104),(R Z5605 u96 96),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u113 Z2956 113),(R Z6312 u85 85),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3730,(R Z6979 u70 70),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4028,(R Z7163 u108 108),(R (R Z191 u76 76) u84 84)⟩,⟨(R u94 Z1326 94),Z5113,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2351,Z5857,Z2351,Z2351⟩,⟨(R u127 Z3166 127),Z6672,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u106 Z492 106),Z4352,Z7335,(R u106 Z492 106)⟩,⟨(R u94 (R u86 Z1534 86) 94),(R Z5254 u84 84),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u49 Z2546 49),(R Z6030 u70 70),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3319,(R Z6773 u4 4),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z737 15),Z4560,(R Z7655 u108 108),(R u15 Z737 15)⟩,⟨(R u104 Z1851 104),Z5503,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2806,(R Z6184 u82 82),Z2806,Z2806⟩,⟨Z3561,(R Z6878 u4 4),Z3561,Z3561⟩⟩,⟨⟨(R Z967 u84 84),Z4814,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2135,Z5705,Z2135,Z2135⟩,⟨(R u106 Z3001 106),(R Z6444 u118 118),(R u106 Z3001 106),(R u106 Z3001 106)⟩,⟨Z3769,(R (R Z7011 u70 70) u108 108),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3847,(R Z7041 u82 82),(R u1 Z18 1)⟩,⟨(R u88 Z1161 88),(R Z4858 u96 96),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2212,(R Z5744 u96 96),Z2212,Z2212⟩,⟨(R u127 Z3050 127),Z6548,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4160,(R Z7217 u82 82),(R u15 Z309 15)⟩,⟨Z1389,Z5167,Z1389,Z1389⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5956 u4 4) u70 70),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3235 63),(R (R Z6713 u4 4) u70 70),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u12 Z578 12),Z4408,Z7569,(R u12 Z578 12)⟩,⟨Z1659,(R Z5289 u84 84),Z1659,Z1659⟩,⟨(R u113 Z2624 113),(R Z6078 u70 70),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3412,(R Z6810 u4 4),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z760 15),Z4680,(R Z7743 u108 108),(R u15 Z760 15)⟩,⟨(R u38 Z1929 38),Z5546,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R Z2880 u40 40),(R (R Z6228 u82 82) u118 118),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3633,(R (R (R Z6912 u70 70) u82 82) u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3875,Z7099,(R u1 Z40 1)⟩,⟨Z1262,Z4893,Z1262,Z1262⟩,⟨(R u12 Z2252 12),Z5775,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3096,Z6579,Z3096,Z3096⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4202 u84 84),(R Z7237 u82 82),(R (R Z377 u24 24) u40 40)⟩,⟨Z1407,Z5192,Z1407,Z1407⟩,⟨(R u104 Z2500 104),(R Z5990 u4 4),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨(R u127 Z3255 127),(R (R Z6733 u4 4) u85 85),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4468,Z7602,(R u79 Z656 79)⟩,⟨Z1770,(R Z5311 u84 84),Z1770,Z1770⟩,⟨Z2669,(R Z6103 u82 82),Z2669,Z2669⟩,⟨Z3460,(R Z6839 u4 4),Z3460,Z3460⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4713,(R Z7774 u118 118),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z2006 104),Z5578,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u49 Z2921 49),(R Z6276 u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3688,(R Z6962 u70 70),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3982 u84 84),Z7128,(R u65 Z115 65)⟩,⟨Z1303,(R Z5069 u84 84),Z1303,Z1303⟩,⟨Z2330,Z5826,Z2330,Z2330⟩,⟨(R u63 Z3125 63),Z6616,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4252 u84 84),(R (R Z7286 u82 82) u108 108),(R u65 Z441 65)⟩,⟨Z1464,(R Z5233 u84 84),Z1464,Z1464⟩,⟨(R u113 Z2532 113),(R Z6014 u4 4),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3272 63),(R (R Z6755 u4 4) u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u94 Z707 94),(R Z4529 u96 96),(R Z7628 u118 118),(R u94 Z707 94)⟩,⟨Z1815,Z5465,Z1815,Z1815⟩,⟨(R u49 Z2707 49),Z6147,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3514,(R Z6860 u4 4),Z3514,Z3514⟩⟩,⟨⟨Z935,(R Z4769 u84 84),(R Z7843 u108 108),Z935⟩,⟨(R u104 (R Z2079 u102 102) 104),Z5643,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨Z2966,(R (R Z6344 u85 85) u118 118),Z2966,Z2966⟩,⟨Z3739,(R Z6993 u70 70),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4036,(R Z7168 u118 118),(R u1 Z199 1)⟩,⟨(R Z1338 u82 82),(R Z5127 u96 96),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2358,Z5861,Z2358,Z2358⟩,⟨Z3188,(R Z6678 u108 108),Z3188,Z3188⟩⟩,⟨⟨(R u106 Z505 106),Z4362,Z7358,(R u106 Z505 106)⟩,⟨(R u94 (R u86 Z1544 86) 94),(R (R Z5260 u84 84) u96 96),(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨(R u49 Z2550 49),(R (R Z6035 u70 70) u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3326,(R (R Z6777 u4 4) u118 118),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z743 79),Z4578,Z7663,(R u79 Z743 79)⟩,⟨Z1860,Z5518,Z1860,Z1860⟩,⟨(R u63 Z2815 63),(R Z6195 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3575,(R Z6882 u4 4),Z3575,Z3575⟩⟩,⟨⟨Z979,Z4820,Z979,Z979⟩,⟨(R u106 Z2170 106),(R Z5713 u96 96),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u106 Z3007 106),Z6456,(R u106 Z3007 106),(R u106 Z3007 106)⟩,⟨Z3793,(R Z7015 u70 70),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3855,(R (R Z7048 u82 82) u108 108),(R u65 Z22 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z4864,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2231,(R Z5748 u96 96),Z2231,Z2231⟩,⟨(R u127 Z3061 127),Z6555,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4172,(R (R Z7222 u82 82) u108 108),(R u15 Z320 15)⟩,⟨Z1394,Z5178,Z1394,Z1394⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5960 u4 4),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3241 63),(R (R Z6719 u4 4) u70 70),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u12 Z588 12),Z4422,(R Z7576 u118 118),(R u12 Z588 12)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5299 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2635 113),(R (R Z6083 u70 70) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3432,(R Z6815 u4 4),Z3432,Z3432⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),Z4688,Z7747,(R u15 (R u12 Z764 12) 15)⟩,⟨(R u38 Z1933 38),Z5550,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6242,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3642,(R (R Z6916 u70 70) u82 82),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,Z7104,(R u1 Z44 1)⟩,⟨Z1283,Z4899,Z1283,Z1283⟩,⟨(R u12 Z2262 12),Z5779,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3106,(R Z6584 u108 108),Z3106,Z3106⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4212 u84 84) u96 96),(R Z7254 u82 82),(R u88 Z396 88)⟩,⟨Z1412,(R Z5214 u84 84),Z1412,Z1412⟩,⟨(R u49 Z2515 49),(R Z5995 u4 4),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3259 127),(R Z6739 u4 4),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z669,Z4490,Z7608,Z669⟩,⟨Z1787,Z5427,Z1787,Z1787⟩,⟨Z2681,Z6108,Z2681,Z2681⟩,⟨Z3465,(R Z6845 u4 4),Z3465,Z3465⟩⟩,⟨⟨(R Z885 u22 22),Z4720,(R Z7803 u108 108),(R Z885 u22 22)⟩,⟨(R u104 Z2061 104),Z5582,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u49 Z2932 49),(R Z6286 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3704,(R Z6967 u70 70),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4000,(R Z7135 u118 118),(R u65 Z126 65)⟩,⟨(R Z1311 u30 30),(R Z5091 u96 96),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2341,Z5831,Z2341,Z2341⟩,⟨(R u127 Z3151 127),Z6627,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4322,(R Z7291 u82 82),(R u65 Z450 65)⟩,⟨(R u94 Z1479 94),(R Z5242 u84 84),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2537 113),(R Z6020 u4 4),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3292 127),(R (R Z6761 u4 4) u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u94 Z716 94),(R Z4538 u96 96),Z7643,(R u94 Z716 94)⟩,⟨Z1821,Z5472,Z1821,Z1821⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z6152 u108 108),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3524,(R Z6870 u4 4),Z3524,Z3524⟩⟩,⟨⟨Z940,(R Z4776 u84 84),(R (R Z7848 u108 108) u118 118),Z940⟩,⟨(R Z2104 u42 42),(R Z5659 u96 96),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z2986 u42 42),Z6411,(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3759,(R Z6998 u70 70),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4046,(R (R Z7173 u82 82) u85 85),(R u65 Z233 65)⟩,⟨Z1364,(R Z5143 u96 96),Z1364,Z1364⟩,⟨(R u38 Z2368 38),Z5865,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R Z3200 u30 30),(R Z6686 u108 108),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R Z4377 u96 96),Z7387,(R u15 (R u12 Z519 12) 15)⟩,⟨Z1553,(R (R Z5265 u84 84) u96 96),Z1553,Z1553⟩,⟨(R u113 Z2575 113),(R Z6040 u70 70),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3345,(R (R Z6783 u4 4) u85 85),Z3345,Z3345⟩⟩,⟨⟨(R u79 Z747 79),Z4628,(R Z7678 u108 108),(R u79 Z747 79)⟩,⟨(R u38 Z1873 38),Z5529,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u127 Z2837 127),(R Z6203 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3589,(R Z6888 u70 70),Z3589,Z3589⟩⟩,⟨⟨(R (R Z995 u4 4) u24 24),Z4824,(R (R Z995 u4 4) u24 24),(R (R Z995 u4 4) u24 24)⟩,⟨(R u106 Z2180 106),(R Z5726 u96 96),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3013,(R Z6474 u108 108),Z3013,Z3013⟩,⟨Z3810,(R (R Z7027 u70 70) u108 108),Z3810,Z3810⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3828,(R (R Z7032 u70 70) u118 118),(R u1 Z5 1)⟩,⟨(R Z1048 u22 22),(R Z4849 u96 96),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z5731 u96 96),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u63 Z3025 63),Z6492,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u38 Z260 38),Z4140,(R Z7184 u82 82),(R u38 Z260 38)⟩,⟨Z1375,Z5149,Z1375,Z1375⟩,⟨(R u106 Z2381 106),Z5872,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u94 Z3216 94),Z6700,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u79 Z555 79),Z4390,(R Z7413 u85 85),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5272 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2607 49),(R Z6062 u70 70),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3380,(R (R Z6789 u4 4) u85 85),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z752 79),Z4640,(R Z7683 u118 118),(R u79 Z752 79)⟩,⟨Z1912,(R Z5537 u96 96),Z1912,Z1912⟩,⟨(R u127 Z2849 127),(R (R Z6215 u82 82) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3615,(R (R Z6899 u70 70) u118 118),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3862,Z7058,(R u65 Z27 65)⟩,⟨Z1236,Z4879,Z1236,Z1236⟩,⟨(R Z2240 u108 108),Z5762,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3085,(R Z6562 u118 118),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z341 79),Z4182,(R Z7228 u82 82),(R u79 Z341 79)⟩,⟨(R u12 Z1400 12),Z5183,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R Z2475 u40 40),(R Z5968 u4 4),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3248 127),(R (R (R Z6726 u4 4) u70 70) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4454,Z7593,(R u15 Z621 15)⟩,⟨Z1712,(R Z5304 u84 84),Z1712,Z1712⟩,⟨Z2654,(R Z6091 u70 70),Z2654,Z2654⟩,⟨Z3439,(R Z6821 u4 4),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z786 79),Z4698,(R Z7762 u108 108),(R u79 Z786 79)⟩,⟨(R u38 Z1944 38),Z5565,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u104 Z2902 104),Z6256,(R u104 Z2902 104),(R u104 Z2902 104)⟩,⟨Z3654,(R Z6928 u70 70),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3885,Z7110,(R (R Z87 u70 70) u82 82)⟩,⟨Z1290,(R Z5059 u84 84),Z1290,Z1290⟩,⟨Z2317,Z5785,Z2317,Z2317⟩,⟨(R Z3118 u108 108),(R Z6596 u118 118),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4237 u84 84),(R (R Z7267 u82 82) u108 108),(R u1 Z415 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R Z5224 u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2525 113),(R Z6006 u4 4),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3265 63),(R (R Z6746 u4 4) u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z692 u30 30),Z4506,Z7620,(R Z692 u30 30)⟩,⟨Z1799,(R Z5456 u96 96),Z1799,Z1799⟩,⟨(R Z2695 u84 84),Z6130,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3493,(R Z6852 u4 4),Z3493,Z3493⟩⟩,⟨⟨Z917,Z4732,(R Z7811 u108 108),Z917⟩,⟨(R u104 Z2066 104),(R Z5598 u96 96),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u113 Z2952 113),(R Z6304 u85 85),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3725,(R Z6974 u70 70),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4018,(R Z7150 u118 118),(R (R Z188 u76 76) u84 84)⟩,⟨(R u94 Z1320 94),Z5110,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2347,Z5854,Z2347,Z2347⟩,⟨(R u127 Z3163 127),Z6660,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u12 Z470 12),Z4346,(R Z7330 u118 118),(R u12 Z470 12)⟩,⟨(R u94 (R u86 Z1531 86) 94),(R (R Z5247 u84 84) u96 96),(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨(R u49 Z2543 49),(R Z6026 u4 4),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R Z3316 u96 96),(R Z6769 u4 4),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4548 u96 96),Z7649,(R u15 Z731 15)⟩,⟨Z1847,Z5497,Z1847,Z1847⟩,⟨(R u38 Z2767 38),(R Z6170 u82 82),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3557,(R (R Z6875 u4 4) u108 108),Z3557,Z3557⟩⟩,⟨⟨(R Z964 u84 84),(R Z4782 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u106 Z2112 106),Z5699,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z2992,(R Z6430 u108 108),Z2992,Z2992⟩,⟨Z3764,(R Z7006 u70 70),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3832,(R Z7037 u82 82),(R u1 Z12 1)⟩,⟨Z1142,(R Z4855 u96 96),Z1142,Z1142⟩,⟨Z2191,(R Z5741 u96 96),Z2191,Z2191⟩,⟨Z3042,Z6540,Z3042,Z3042⟩⟩,⟨⟨(R u15 Z302 15),Z4150,(R (R Z7190 u82 82) u85 85),(R u15 Z302 15)⟩,⟨Z1382,Z5154,Z1382,Z1382⟩,⟨(R u106 Z2393 106),Z5938,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3232 63),Z6707,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u12 Z568 12),Z4405,(R Z7444 u85 85),(R u12 Z568 12)⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z5276 u84 84),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u113 Z2621 113),(R Z6068 u70 70),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3395,(R Z6806 u4 4),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z757 79),Z4674,Z7733,(R u79 Z757 79)⟩,⟨(R Z1920 u102 102),(R Z5541 u96 96),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2859,(R Z6222 u82 82),Z2859,Z2859⟩,⟨Z3619,(R (R Z6905 u70 70) u82 82),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,Z7095,(R u65 Z32 65)⟩,⟨Z1257,Z4890,Z1257,Z1257⟩,⟨(R u12 Z2249 12),Z5766,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3093,Z6567,Z3093,Z3093⟩⟩,⟨⟨Z353,Z4188,(R Z7234 u82 82),Z353⟩,⟨(R u12 Z1404 12),Z5188,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R Z2479 u40 40),(R Z5982 u4 4),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3252 127),(R (R Z6730 u4 4) u70 70),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4462,Z7599,(R u79 Z646 79)⟩,⟨(R u106 Z1758 106),(R Z5308 u84 84),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2666,(R Z6098 u70 70),Z2666,Z2666⟩,⟨Z3455,(R Z6826 u4 4),Z3455,Z3455⟩⟩,⟨⟨Z811,Z4710,Z7767,Z811⟩,⟨(R Z2001 u40 40),Z5575,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2912,Z6271,Z2912,Z2912⟩,⟨Z3682,(R (R Z6934 u70 70) u85 85),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3971,Z7115,(R u1 Z103 1)⟩,⟨Z1297,(R Z5065 u84 84),Z1297,Z1297⟩,⟨Z2327,Z5823,Z2327,Z2327⟩,⟨(R Z3122 u108 108),Z6608,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4246 u84 84),(R (R Z7283 u82 82) u108 108),(R u65 Z434 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5230 u84 84),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2529 113),(R (R Z6010 u4 4) u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3269 63),(R (R Z6751 u4 4) u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z697 u30 30),(R Z4516 u96 96),(R (R Z7625 u108 108) u118 118),(R Z697 u30 30)⟩,⟨Z1812,(R Z5461 u96 96),Z1812,Z1812⟩,⟨(R Z2699 u84 84),Z6136,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3500,(R Z6857 u4 4),Z3500,Z3500⟩⟩,⟨⟨Z926,Z4758,(R Z7815 u118 118),Z926⟩,⟨(R u104 Z2076 104),(R Z5606 u96 96),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u113 Z2958 113),(R Z6316 u85 85),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3733,(R (R Z6980 u70 70) u118 118),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4030,(R (R Z7165 u108 108) u118 118),(R (R Z192 u76 76) u84 84)⟩,⟨(R u94 Z1327 94),Z5114,(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2352,Z5858,Z2352,Z2352⟩,⟨Z3175,(R Z6674 u108 108),Z3175,Z3175⟩⟩,⟨⟨(R u106 Z495 106),Z4354,(R Z7338 u108 108),(R u106 Z495 106)⟩,⟨(R u94 (R u86 Z1535 86) 94),(R Z5255 u84 84),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u49 Z2547 49),(R Z6031 u70 70),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3320,(R (R Z6774 u4 4) u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z739 15),Z4566,Z7657,(R u15 Z739 15)⟩,⟨Z1854,Z5504,Z1854,Z1854⟩,⟨(R u63 Z2808 63),(R Z6186 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3564,(R (R Z6879 u4 4) u118 118),Z3564,Z3564⟩⟩,⟨⟨Z969,(R Z4815 u96 96),Z969,Z969⟩,⟨(R u106 Z2167 106),(R Z5709 u96 96),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u106 Z3003 106),Z6448,(R u106 Z3003 106),(R u106 Z3003 106)⟩,⟨Z3771,(R Z7012 u70 70),Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3848,(R Z7043 u82 82),(R u65 Z19 65)⟩,⟨(R u88 Z1162 88),Z4860,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2214,(R Z5745 u96 96),Z2214,Z2214⟩,⟨(R u127 Z3051 127),(R Z6550 u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z315 15),Z4166,(R Z7218 u82 82),(R u15 Z315 15)⟩,⟨Z1390,Z5168,Z1390,Z1390⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5957 u4 4),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3237 63),(R (R (R Z6714 u4 4) u70 70) u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u12 Z581 12),Z4410,Z7570,(R u12 Z581 12)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5290 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2632 113),(R Z6079 u70 70),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3417,(R Z6812 u4 4),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z761 15),Z4682,Z7744,(R u15 Z761 15)⟩,⟨(R u38 Z1930 38),Z5547,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R Z2881 u24 24),(R Z6231 u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3637,(R (R Z6913 u70 70) u82 82),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3876,Z7101,(R u1 Z41 1)⟩,⟨Z1273,Z4894,Z1273,Z1273⟩,⟨Z2259,Z5776,Z2259,Z2259⟩,⟨Z3097,Z6580,Z3097,Z3097⟩⟩,⟨⟨(R (R (R Z378 u4 4) u24 24) u40 40),(R Z4206 u84 84),(R Z7249 u82 82),(R (R (R Z378 u4 4) u24 24) u40 40)⟩,⟨(R u12 Z1408 12),(R Z5208 u84 84),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨(R Z2503 u108 108),(R Z5991 u4 4),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3256 127),(R Z6735 u4 4),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4470 u96 96),Z7604,(R u79 Z657 79)⟩,⟨Z1782,(R Z5312 u84 84),Z1782,Z1782⟩,⟨Z2670,(R Z6104 u82 82),Z2670,Z2670⟩,⟨Z3462,(R Z6840 u4 4),Z3462,Z3462⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4714,(R Z7788 u108 108),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2007 104),Z5579,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u49 Z2926 49),Z6278,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3697,(R Z6963 u70 70),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3990,Z7129,(R u65 Z116 65)⟩,⟨Z1304,(R Z5070 u84 84),Z1304,Z1304⟩,⟨Z2331,Z5827,Z2331,Z2331⟩,⟨(R u63 Z3127 63),Z6620,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4314,(R Z7287 u82 82),(R u65 Z446 65)⟩,⟨Z1465,(R Z5234 u84 84),Z1465,Z1465⟩,⟨(R u113 Z2533 113),(R Z6015 u4 4),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3273 63),(R (R Z6756 u4 4) u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u94 Z709 94),(R Z4530 u96 96),Z7629,(R u94 Z709 94)⟩,⟨Z1817,Z5467,Z1817,Z1817⟩,⟨(R u49 Z2719 49),Z6148,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3517,(R (R Z6861 u4 4) u118 118),Z3517,Z3517⟩⟩,⟨⟨Z936,(R Z4770 u84 84),(R (R Z7844 u108 108) u118 118),Z936⟩,⟨(R u104 (R Z2080 u102 102) 104),Z5647,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨Z2972,Z6404,Z2972,Z2972⟩,⟨Z3741,(R Z6995 u70 70),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4038,Z7169,(R u1 Z200 1)⟩,⟨Z1341,(R Z5138 u96 96),Z1341,Z1341⟩,⟨(R u38 Z2362 38),Z5862,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3194,(R (R Z6682 u108 108) u118 118),Z3194,Z3194⟩⟩,⟨⟨(R Z506 u76 76),Z4364,Z7359,(R Z506 u76 76)⟩,⟨(R u94 Z1545 94),(R (R Z5262 u84 84) u96 96),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u49 Z2551 49),(R (R Z6036 u70 70) u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3327,(R Z6778 u4 4),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z744 79),Z4582,(R Z7665 u118 118),(R u79 Z744 79)⟩,⟨(R u104 Z1863 104),Z5519,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u63 Z2824 63),(R Z6196 u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3577,(R (R Z6883 u4 4) u118 118),Z3577,Z3577⟩⟩,⟨⟨Z985,Z4821,Z985,Z985⟩,⟨(R u106 Z2171 106),(R Z5714 u96 96),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u106 Z3008 106),Z6460,(R u106 Z3008 106),(R u106 Z3008 106)⟩,⟨Z3794,(R (R Z7022 u70 70) u108 108),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3858,(R (R Z7051 u82 82) u118 118),(R u65 Z23 65)⟩,⟨(R u88 Z1218 88),Z4865,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2235,(R Z5749 u96 96),Z2235,Z2235⟩,⟨(R u127 Z3062 127),Z6556,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4174,(R Z7223 u82 82),(R u79 Z328 79)⟩,⟨Z1395,Z5179,Z1395,Z1395⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5962 u4 4) u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3242 63),(R (R Z6721 u4 4) u70 70),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u12 (R Z589 u4 4) 12),(R Z4426 u96 96),Z7588,(R u12 (R Z589 u4 4) 12)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5300 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2636 113),(R (R Z6084 u70 70) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3433,(R (R Z6816 u4 4) u118 118),Z3433,Z3433⟩⟩,⟨⟨(R u15 (R u12 Z765 12) 15),Z4690,(R Z7757 u118 118),(R u15 (R u12 Z765 12) 15)⟩,⟨(R u38 Z1934 38),Z5560,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6244,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3644,(R Z6919 u70 70),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3880,(R Z7105 u118 118),(R u1 Z45 1)⟩,⟨Z1285,Z4900,Z1285,Z1285⟩,⟨(R Z2263 u42 42),Z5780,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3108,Z6587,Z3108,Z3108⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4222 u84 84),(R (R Z7255 u82 82) u118 118),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u12 Z1413 12),(R Z5216 u84 84),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u49 Z2518 49),(R Z5996 u4 4),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3260 127),(R Z6740 u4 4),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z671,Z4492,Z7609,Z671⟩,⟨Z1788,Z5429,Z1788,Z1788⟩,⟨Z2684,(R Z6112 u85 85),Z2684,Z2684⟩,⟨Z3467,(R (R Z6846 u4 4) u118 118),Z3467,Z3467⟩⟩,⟨⟨(R Z886 u22 22),Z4722,Z7805,(R Z886 u22 22)⟩,⟨(R u104 Z2062 104),Z5583,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u113 Z2940 113),(R Z6288 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3706,(R (R Z6969 u70 70) u118 118),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4002,Z7136,(R u65 Z127 65)⟩,⟨(R Z1314 u30 30),Z5101,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2342,Z5832,Z2342,Z2342⟩,⟨(R u127 Z3152 127),Z6628,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4326 u96 96),(R (R Z7292 u82 82) u118 118),(R u65 Z452 65)⟩,⟨(R u94 Z1480 94),(R Z5243 u84 84),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2538 113),(R (R Z6022 u4 4) u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3293 127),(R (R (R Z6762 u4 4) u82 82) u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z719 u70 70),(R Z4540 u96 96),Z7644,(R Z719 u70 70)⟩,⟨Z1826,Z5484,Z1826,Z1826⟩,⟨Z2755,Z6156,Z2755,Z2755⟩,⟨Z3525,(R Z6871 u4 4),Z3525,Z3525⟩⟩,⟨⟨Z941,(R Z4778 u84 84),(R Z7849 u118 118),Z941⟩,⟨(R Z2105 u42 42),(R Z5660 u96 96),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2987,Z6412,Z2987,Z2987⟩,⟨Z3760,(R (R Z6999 u70 70) u118 118),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4122 u84 84),(R Z7175 u82 82),(R u65 Z238 65)⟩,⟨Z1366,(R Z5144 u96 96),Z1366,Z1366⟩,⟨(R u106 Z2375 106),Z5868,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R Z3201 u30 30),(R Z6688 u108 108),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4378 u96 96),(R Z7391 u108 108),(R u15 Z530 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5266 u84 84) u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6051 u70 70),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3347,(R (R Z6784 u4 4) u85 85),Z3347,Z3347⟩⟩,⟨⟨(R u79 Z748 79),Z4630,(R Z7679 u108 108),(R u79 Z748 79)⟩,⟨(R u38 Z1879 38),Z5530,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u127 Z2840 127),(R Z6204 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3591,(R Z6889 u70 70),Z3591,Z3591⟩⟩,⟨⟨(R (R Z996 u4 4) u24 24),Z4825,(R (R Z996 u4 4) u24 24),(R (R Z996 u4 4) u24 24)⟩,⟨(R u106 Z2181 106),(R Z5727 u96 96),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3018,(R Z6476 u108 108),Z3018,Z3018⟩,⟨Z3813,(R (R Z7028 u70 70) u108 108),Z3813,Z3813⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3829,(R (R Z7034 u70 70) u118 118),(R u1 Z7 1)⟩,⟨Z1049,(R Z4851 u96 96),Z1049,Z1049⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z5738 u96 96),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u63 Z3035 63),Z6535,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4146 u96 96),(R (R Z7186 u82 82) u118 118),(R u38 Z262 38)⟩,⟨Z1376,Z5151,Z1376,Z1376⟩,⟨(R u106 Z2386 106),(R Z5874 u4 4),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u94 Z3219 94),(R Z6702 u118 118),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u79 Z556 79),Z4398,(R Z7424 u85 85),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5273 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2608 49),(R Z6063 u70 70),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3392,(R (R Z6790 u4 4) u85 85),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z753 79),Z4644,Z7684,(R u79 Z753 79)⟩,⟨Z1917,(R Z5538 u96 96),Z1917,Z1917⟩,⟨(R u127 Z2850 127),(R (R Z6216 u82 82) u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3616,(R Z6900 u70 70),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3863,Z7062,(R u65 Z28 65)⟩,⟨Z1242,Z4880,Z1242,Z1242⟩,⟨Z2241,Z5763,Z2241,Z2241⟩,⟨Z3086,(R Z6563 u118 118),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z343 79),Z4184,(R Z7229 u82 82),(R u79 Z343 79)⟩,⟨Z1401,Z5184,Z1401,Z1401⟩,⟨(R Z2476 u40 40),(R (R Z5970 u4 4) u85 85),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3249 127),(R (R Z6727 u4 4) u70 70),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4456,Z7594,(R u15 Z622 15)⟩,⟨(R Z1736 u42 42),(R Z5305 u84 84),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2660,(R Z6092 u70 70),Z2660,Z2660⟩,⟨Z3451,(R Z6823 u4 4),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z788 79),Z4700,Z7763,(R u79 Z788 79)⟩,⟨(R (R u38 Z1945 38) u40 40),Z5572,(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨(R u88 Z2903 88),Z6258,(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3661,(R Z6929 u70 70),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z88,Z3915,Z7112,Z88⟩,⟨Z1291,(R Z5060 u84 84),Z1291,Z1291⟩,⟨Z2318,Z5786,Z2318,Z2318⟩,⟨Z3119,Z6599,Z3119,Z3119⟩⟩,⟨⟨(R u1 Z420 1),(R Z4238 u84 84),(R Z7268 u82 82),(R u1 Z420 1)⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5225 u84 84),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u113 Z2526 113),(R Z6007 u4 4),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3266 63),(R Z6747 u4 4),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z693,Z4508,Z7622,Z693⟩,⟨Z1800,(R Z5458 u96 96),Z1800,Z1800⟩,⟨(R Z2696 u84 84),Z6131,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3495,(R Z6853 u4 4),Z3495,Z3495⟩⟩,⟨⟨Z922,(R Z4751 u84 84),Z7812,Z922⟩,⟨(R u104 Z2073 104),(R Z5603 u96 96),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u113 Z2953 113),(R Z6310 u85 85),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3726,(R (R Z6977 u70 70) u108 108),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4020,Z7151,(R Z189 u76 76)⟩,⟨(R u94 Z1321 94),Z5111,(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2348,Z5855,Z2348,Z2348⟩,⟨(R u127 Z3164 127),Z6663,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u12 Z471 12),Z4348,Z7331,(R u12 Z471 12)⟩,⟨(R u94 Z1532 94),(R Z5248 u84 84),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u49 Z2544 49),(R Z6027 u4 4),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3317,(R Z6770 u4 4),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z732 15),(R Z4550 u96 96),(R Z7650 u118 118),(R u15 Z732 15)⟩,⟨Z1848,Z5498,Z1848,Z1848⟩,⟨(R u38 Z2770 38),(R Z6172 u82 82),(R u38 Z2770 38),(R u38 Z2770 38)⟩,⟨Z3559,(R (R (R Z6876 u4 4) u108 108) u118 118),Z3559,Z3559⟩⟩,⟨⟨(R Z965 u84 84),(R Z4783 u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u106 Z2115 106),Z5702,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u106 Z2994 106),(R Z6432 u108 108),(R u106 Z2994 106),(R u106 Z2994 106)⟩,⟨Z3765,(R (R Z7007 u70 70) u118 118),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3842,(R (R Z7038 u82 82) u85 85),(R u1 Z15 1)⟩,⟨(R Z1153 u24 24),(R Z4856 u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2193,(R Z5742 u96 96),Z2193,Z2193⟩,⟨(R u127 Z3045 127),Z6546,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4152,(R (R Z7192 u82 82) u85 85),(R u15 Z305 15)⟩,⟨Z1387,Z5155,Z1387,Z1387⟩,⟨(R Z2398 u102 102),(R (R Z5954 u4 4) u70 70),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3233 63),(R Z6711 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u12 Z569 12),Z4406,(R Z7450 u85 85),(R u12 Z569 12)⟩,⟨(R Z1629 u30 30),(R Z5287 u84 84),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2622 113),(R Z6071 u70 70),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3397,(R Z6808 u4 4),Z3397,Z3397⟩⟩,⟨⟨Z758,Z4676,(R Z7739 u118 118),Z758⟩,⟨(R Z1922 u102 102),Z5543,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2860,(R Z6223 u82 82),Z2860,Z2860⟩,⟨Z3620,(R (R Z6907 u70 70) u82 82),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3873,Z7097,(R u65 Z34 65)⟩,⟨Z1259,Z4891,Z1259,Z1259⟩,⟨Z2250,Z5767,Z2250,Z2250⟩,⟨Z3094,Z6568,Z3094,Z3094⟩⟩,⟨⟨(R (R Z375 u4 4) u40 40),(R Z4194 u84 84),(R Z7235 u82 82),(R (R Z375 u4 4) u40 40)⟩,⟨Z1405,Z5189,Z1405,Z1405⟩,⟨(R u104 Z2494 104),(R Z5984 u4 4),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 Z3253 127),(R (R Z6731 u4 4) u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4464,(R Z7600 u108 108),(R u79 Z647 79)⟩,⟨(R Z1761 u102 102),(R Z5309 u84 84),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2667,(R Z6099 u70 70),Z2667,Z2667⟩,⟨Z3456,(R (R Z6827 u4 4) u118 118),Z3456,Z3456⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4711,(R Z7768 u118 118),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2002 u40 40),Z5576,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2914 49),Z6272,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3684,(R Z6959 u70 70),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3978,(R Z7116 u118 118),(R u1 Z104 1)⟩,⟨Z1298,(R Z5067 u84 84),Z1298,Z1298⟩,⟨Z2328,Z5824,Z2328,Z2328⟩,⟨(R Z3123 u108 108),(R Z6612 u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4250 u84 84),(R (R Z7284 u82 82) u108 108),(R u65 Z437 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R Z5231 u84 84),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2530 113),(R (R Z6011 u4 4) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3270 63),(R (R Z6752 u4 4) u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u94 Z703 94),(R Z4522 u96 96),(R Z7626 u108 108),(R u94 Z703 94)⟩,⟨Z1813,(R Z5462 u96 96),Z1813,Z1813⟩,⟨Z2700,Z6139,Z2700,Z2700⟩,⟨Z3506,(R (R Z6858 u4 4) u108 108),Z3506,Z3506⟩⟩,⟨⟨Z927,Z4764,Z7816,Z927⟩,⟨(R u104 (R Z2077 u102 102) 104),(R Z5607 u96 96),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨Z2961,(R (R Z6330 u85 85) u108 108),Z2961,Z2961⟩,⟨Z3735,(R Z6981 u70 70),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4032,(R Z7166 u108 108),(R (R Z193 u76 76) u84 84)⟩,⟨Z1330,(R Z5116 u96 96),Z1330,Z1330⟩,⟨(R u38 Z2356 38),Z5859,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3177,(R Z6675 u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u106 Z503 106),Z4356,(R Z7341 u118 118),(R u106 Z503 106)⟩,⟨(R u94 Z1536 94),(R Z5257 u84 84),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2548 49),(R Z6032 u70 70),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3324,(R Z6775 u4 4),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z741 15),Z4572,(R Z7658 u118 118),(R u15 Z741 15)⟩,⟨(R u104 Z1856 104),Z5505,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u63 Z2811 63),(R Z6188 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3566,(R Z6880 u4 4),Z3566,Z3566⟩⟩,⟨⟨Z972,Z4816,Z972,Z972⟩,⟨(R u106 Z2168 106),(R Z5711 u96 96),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3004,Z6454,Z3004,Z3004⟩,⟨Z3773,(R Z7013 u70 70),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3849,(R Z7044 u82 82),(R u65 Z20 65)⟩,⟨(R Z1181 u85 85),Z4862,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2229,(R Z5746 u96 96),Z2229,Z2229⟩,⟨(R u127 Z3056 127),(R Z6551 u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z317 15),Z4168,(R Z7219 u82 82),(R u15 Z317 15)⟩,⟨Z1392,Z5169,Z1392,Z1392⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5958 u4 4),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3238 63),(R (R Z6715 u4 4) u70 70),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u12 (R Z586 u4 4) 12),Z4418,(R Z7573 u108 108),(R u12 (R Z586 u4 4) 12)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5291 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2633 113),(R Z6080 u70 70),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3418,(R (R Z6813 u4 4) u108 108),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z762 15),Z4684,Z7745,(R u15 Z762 15)⟩,⟨(R u38 Z1931 38),Z5548,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6232 u82 82),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3639,(R (R Z6914 u70 70) u82 82),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3877,(R Z7102 u108 108),(R u1 Z42 1)⟩,⟨Z1274,Z4895,Z1274,Z1274⟩,⟨(R u12 Z2260 12),Z5777,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3099,(R Z6582 u108 108),Z3099,Z3099⟩⟩,⟨⟨(R (R (R Z379 u4 4) u24 24) u40 40),(R (R Z4210 u84 84) u96 96),(R (R Z7252 u82 82) u108 108),(R (R (R Z379 u4 4) u24 24) u40 40)⟩,⟨(R u12 Z1410 12),(R (R Z5211 u84 84) u96 96),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u49 Z2509 49),(R Z5992 u4 4),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3257 127),(R Z6736 u4 4),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4472 u96 96),Z7606,(R u79 Z659 79)⟩,⟨Z1785,(R Z5420 u96 96),Z1785,Z1785⟩,⟨Z2671,Z6106,Z2671,Z2671⟩,⟨Z3463,(R (R Z6843 u4 4) u108 108),Z3463,Z3463⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4716,(R (R Z7789 u108 108) u118 118),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2009 104),Z5580,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u49 Z2927 49),Z6280,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3699,(R Z6965 u70 70),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3992,Z7131,(R u65 Z117 65)⟩,⟨Z1308,(R Z5071 u84 84),Z1308,Z1308⟩,⟨Z2338,Z5828,Z2338,Z2338⟩,⟨(R u63 Z3128 63),(R Z6623 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4318,(R (R Z7288 u82 82) u118 118),(R u65 Z447 65)⟩,⟨(R Z1470 u30 30),(R (R Z5236 u84 84) u96 96),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2534 113),(R Z6016 u4 4),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3274 63),(R (R (R Z6759 u4 4) u82 82) u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z710,(R Z4534 u96 96),Z7631,Z710⟩,⟨Z1818,Z5469,Z1818,Z1818⟩,⟨(R u113 Z2738 113),(R Z6150 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3521,(R Z6862 u4 4),Z3521,Z3521⟩⟩,⟨⟨Z937,(R (R Z4773 u84 84) u96 96),(R Z7845 u108 108),Z937⟩,⟨(R u104 (R Z2082 u102 102) 104),(R Z5653 u96 96),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨Z2978,Z6409,Z2978,Z2978⟩,⟨Z3756,(R (R Z6996 u70 70) u108 108),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4042,Z7171,(R u1 Z201 1)⟩,⟨Z1343,(R Z5140 u96 96),Z1343,Z1343⟩,⟨(R u38 Z2363 38),Z5863,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3198,(R (R Z6683 u108 108) u118 118),Z3198,Z3198⟩⟩,⟨⟨Z512,Z4366,(R Z7360 u118 118),Z512⟩,⟨(R u94 (R u86 Z1546 86) 94),(R (R Z5263 u84 84) u96 96),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u113 Z2569 113),(R Z6038 u70 70),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3328,(R (R Z6780 u4 4) u85 85),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z745 79),Z4584,(R Z7673 u108 108),(R u79 Z745 79)⟩,⟨(R Z1868 u108 108),Z5520,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u63 Z2826 63),(R Z6199 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3578,(R (R Z6884 u70 70) u82 82),Z3578,Z3578⟩⟩,⟨⟨(R (R Z991 u4 4) u24 24),Z4822,(R (R Z991 u4 4) u24 24),(R (R Z991 u4 4) u24 24)⟩,⟨(R u106 Z2172 106),(R Z5715 u96 96),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u106 Z3010 106),Z6464,(R u106 Z3010 106),(R u106 Z3010 106)⟩,⟨Z3799,(R Z7024 u70 70),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3859,(R Z7052 u82 82),(R u65 Z24 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z4866,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R Z2236 u108 108),(R Z5750 u96 96),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3063 127),Z6558,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4176,(R Z7224 u82 82),(R u79 Z331 79)⟩,⟨Z1396,Z5180,Z1396,Z1396⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5963 u4 4) u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3244 63),(R (R Z6722 u4 4) u70 70),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u12 (R Z590 u4 4) 12),(R Z4428 u96 96),Z7589,(R u12 (R Z590 u4 4) 12)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5301 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2645,(R Z6087 u70 70),Z2645,Z2645⟩,⟨Z3434,(R Z6817 u4 4),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z766 15),Z4692,(R Z7759 u108 108),(R u15 Z766 15)⟩,⟨(R u38 Z1941 38),Z5562,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u104 Z2891 104),Z6246,(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3647,(R Z6920 u70 70),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3881,Z7106,(R u65 Z63 65)⟩,⟨Z1286,Z4901,Z1286,Z1286⟩,⟨Z2295,Z5782,Z2295,Z2295⟩,⟨Z3110,Z6588,Z3110,Z3110⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4230 u84 84),(R Z7256 u82 82),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u12 Z1414 12),(R Z5218 u84 84),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R u49 Z2521 49),(R Z5998 u4 4),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3262 127),(R (R Z6743 u4 4) u108 108),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z676,Z4498,Z7611,Z676⟩,⟨Z1789,(R Z5432 u96 96),Z1789,Z1789⟩,⟨Z2685,Z6120,Z2685,Z2685⟩,⟨Z3488,(R Z6847 u4 4),Z3488,Z3488⟩⟩,⟨⟨(R Z887 u22 22),Z4724,(R Z7806 u118 118),(R Z887 u22 22)⟩,⟨(R u104 Z2063 104),Z5584,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u113 Z2943 113),Z6290,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3716,(R Z6970 u70 70),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4006 u96 96),Z7144,(R u65 Z128 65)⟩,⟨(R u94 Z1315 94),(R Z5104 u96 96),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2343,Z5833,Z2343,Z2343⟩,⟨(R u127 Z3153 127),(R Z6654 u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z455,(R Z4328 u96 96),(R Z7297 u85 85),Z455⟩,⟨(R u94 Z1483 94),(R Z5244 u84 84),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2540 113),(R (R Z6023 u4 4) u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3295 127),(R (R Z6763 u4 4) u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4542 u96 96),Z7646,(R u15 Z727 15)⟩,⟨Z1832,Z5486,Z1832,Z1832⟩,⟨(R u38 Z2756 38),(R Z6163 u118 118),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3536,(R (R Z6872 u4 4) u118 118),Z3536,Z3536⟩⟩,⟨⟨Z943,(R Z4779 u84 84),Z7850,Z943⟩,⟨(R Z2107 u42 42),(R Z5661 u96 96),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z2989 u42 42),Z6416,(R Z2989 u42 42),(R Z2989 u42 42)⟩,⟨Z3761,(R Z7000 u70 70),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),(R Z4123 u84 84),(R Z7178 u82 82),(R (R Z244 u70 70) u85 85)⟩,⟨Z1369,(R Z5145 u96 96),Z1369,Z1369⟩,⟨Z2377,Z5869,Z2377,Z2377⟩,⟨(R Z3203 u30 30),Z6691,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4379 u96 96),Z7394,(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5267 u84 84) u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2594,(R Z6052 u70 70),Z2594,Z2594⟩,⟨Z3372,(R (R Z6785 u4 4) u85 85),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z749 79),Z4634,(R (R Z7680 u108 108) u118 118),(R u79 Z749 79)⟩,⟨Z1885,(R Z5532 u96 96),Z1885,Z1885⟩,⟨(R u127 Z2841 127),(R Z6211 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3595,(R Z6891 u70 70),Z3595,Z3595⟩⟩,⟨⟨(R Z1044 u22 22),(R Z4827 u96 96),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u106 Z2182 106),(R Z5728 u96 96),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3019 63),Z6482,(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z3823,(R (R (R Z7029 u70 70) u108 108) u118 118),Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3830,(R Z7035 u70 70),(R u1 Z8 1)⟩,⟨Z1129,(R Z4853 u96 96),Z1129,Z1129⟩,⟨(R (R u106 Z2188 106) u108 108),(R Z5739 u96 96),(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u63 Z3036 63),Z6536,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4147 u96 96),(R Z7187 u82 82),(R Z268 u22 22)⟩,⟨Z1377,Z5152,Z1377,Z1377⟩,⟨(R u106 Z2387 106),Z5915,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u94 Z3222 94),(R Z6703 u118 118),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u79 Z557 79),Z4400,(R (R Z7429 u85 85) u108 108),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5274 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2609 49),(R Z6064 u70 70),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3393,(R (R (R Z6791 u4 4) u85 85) u118 118),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z754 79),Z4646,(R Z7685 u118 118),(R u79 Z754 79)⟩,⟨(R Z1918 u102 102),(R Z5539 u96 96),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2852 127),(R Z6219 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3617,(R (R Z6901 u70 70) u82 82),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3864,(R Z7066 u118 118),(R u65 Z29 65)⟩,⟨Z1247,Z4882,Z1247,Z1247⟩,⟨Z2247,Z5764,Z2247,Z2247⟩,⟨Z3087,(R Z6564 u118 118),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z346 79),Z4186,(R Z7232 u82 82),(R u79 Z346 79)⟩,⟨(R u12 Z1402 12),Z5186,(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨Z2477,(R Z5978 u4 4),Z2477,Z2477⟩,⟨(R u127 Z3250 127),(R (R Z6728 u4 4) u70 70),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4458,Z7596,(R u15 Z634 15)⟩,⟨(R u106 Z1752 106),(R Z5306 u84 84),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2664,(R (R Z6095 u70 70) u118 118),Z2664,Z2664⟩,⟨Z3452,(R (R Z6824 u4 4) u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z793 79),Z4704,(R Z7764 u118 118),(R u79 Z793 79)⟩,⟨(R (R u38 Z1948 38) u40 40),Z5573,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6260,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,⟨Z3672,(R (R Z6930 u70 70) u118 118),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3923,(R Z7113 u108 108),(R u1 Z101 1)⟩,⟨Z1292,(R (R Z5062 u84 84) u96 96),Z1292,Z1292⟩,⟨Z2319,Z5787,Z2319,Z2319⟩,⟨(R Z3120 u108 108),Z6600,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4239 u84 84),(R Z7269 u82 82),(R u1 Z424 1)⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z5227 u84 84),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u113 Z2527 113),(R Z6008 u4 4),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3267 63),(R (R Z6748 u4 4) u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z694 u30 30),Z4510,(R Z7623 u108 108),(R Z694 u30 30)⟩,⟨Z1808,(R Z5459 u96 96),Z1808,Z1808⟩,⟨(R Z2697 u84 84),Z6132,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3496,(R (R Z6854 u4 4) u118 118),Z3496,Z3496⟩⟩,⟨⟨Z923,Z4754,(R Z7813 u118 118),Z923⟩,⟨(R u104 Z2074 104),(R Z5604 u96 96),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u113 Z2955 113),(R Z6311 u85 85),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3729,(R Z6978 u70 70),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4026,Z7162,(R Z190 u84 84)⟩,⟨Z1324,Z5112,Z1324,Z1324⟩,⟨(R u38 Z2350 38),Z5856,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3165 127),(R Z6668 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z484 u42 42),Z4350,Z7333,(R Z484 u42 42)⟩,⟨(R u94 Z1533 94),(R Z5250 u84 84),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u49 Z2545 49),(R Z6028 u4 4),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3318,(R Z6771 u4 4),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z735 15),(R Z4552 u96 96),Z7651,(R u15 Z735 15)⟩,⟨(R u104 Z1850 104),Z5502,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2775 u22 22),(R (R Z6176 u82 82) u85 85),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3560,(R (R Z6877 u4 4) u108 108),Z3560,Z3560⟩⟩,⟨⟨(R Z966 u84 84),Z4803,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u106 Z2116 106),Z5703,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u106 Z2997 106),Z6436,(R u106 Z2997 106),(R u106 Z2997 106)⟩,⟨Z3767,(R Z7010 u70 70),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3843,(R Z7040 u82 82),(R u1 Z16 1)⟩,⟨(R Z1154 u24 24),(R Z4857 u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2197,(R Z5743 u96 96),Z2197,Z2197⟩,⟨(R u127 Z3049 127),Z6547,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4158,(R Z7215 u82 82),(R u15 Z308 15)⟩,⟨Z1388,Z5156,Z1388,Z1388⟩,⟨Z2401,(R (R Z5955 u4 4) u70 70),Z2401,Z2401⟩,⟨(R u63 Z3234 63),(R Z6712 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u12 Z577 12),Z4407,Z7568,(R u12 Z577 12)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5288 u84 84),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2623 113),(R Z6072 u70 70),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3399,(R Z6809 u4 4),Z3399,Z3399⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),Z4678,Z7742,(R u15 (R u12 Z759 12) 15)⟩,⟨Z1923,Z5545,Z1923,Z1923⟩,⟨Z2870,(R (R Z6226 u82 82) u118 118),Z2870,Z2870⟩,⟨Z3632,(R (R Z6909 u70 70) u82 82),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z35,Z3874,Z7098,Z35⟩,⟨Z1261,Z4892,Z1261,Z1261⟩,⟨(R u12 Z2251 12),Z5774,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3095,Z6572,Z3095,Z3095⟩⟩,⟨⟨(R (R (R Z376 u4 4) u24 24) u40 40),(R Z4198 u84 84),(R (R Z7236 u82 82) u118 118),(R (R (R Z376 u4 4) u24 24) u40 40)⟩,⟨(R u12 Z1406 12),Z5190,(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R u104 Z2495 104),(R Z5989 u4 4),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3254 127),(R Z6732 u4 4),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4466,Z7601,(R u79 Z648 79)⟩,⟨Z1765,(R Z5310 u84 84),Z1765,Z1765⟩,⟨Z2668,(R Z6100 u70 70),Z2668,Z2668⟩,⟨Z3458,(R Z6828 u4 4),Z3458,Z3458⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4712,Z7770,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z2004 104),Z5577,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u49 Z2920 49),(R Z6274 u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3686,(R Z6961 u70 70),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),Z3980,Z7117,(R Z113 u4 4)⟩,⟨Z1302,(R Z5068 u84 84),Z1302,Z1302⟩,⟨Z2329,Z5825,Z2329,Z2329⟩,⟨Z3124,Z6615,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z440 65),(R Z4251 u84 84),(R (R (R Z7285 u82 82) u108 108) u118 118),(R u65 Z440 65)⟩,⟨Z1447,(R Z5232 u84 84),Z1447,Z1447⟩,⟨(R u113 Z2531 113),(R (R Z6012 u4 4) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3271 63),(R (R Z6754 u4 4) u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z704,(R Z4524 u96 96),Z7627,Z704⟩,⟨Z1814,(R Z5463 u96 96),Z1814,Z1814⟩,⟨(R u49 Z2706 49),Z6140,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3510,(R Z6859 u4 4),Z3510,Z3510⟩⟩,⟨⟨Z934,Z4766,(R Z7817 u118 118),Z934⟩,⟨(R u104 (R Z2078 u102 102) 104),Z5613,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨Z2965,(R Z6336 u85 85),Z2965,Z2965⟩,⟨Z3738,(R Z6992 u70 70),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z194,Z4034,Z7167,Z194⟩,⟨(R u94 Z1333 94),Z5123,(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨(R u38 Z2357 38),Z5860,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3182,(R Z6676 u108 108),Z3182,Z3182⟩⟩,⟨⟨(R u106 Z504 106),Z4358,Z7354,(R u106 Z504 106)⟩,⟨(R u94 (R u86 Z1543 86) 94),(R (R Z5258 u84 84) u96 96),(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨(R u49 Z2549 49),(R (R Z6034 u70 70) u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3325,(R Z6776 u4 4),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z742 79),Z4574,(R Z7662 u108 108),(R u79 Z742 79)⟩,⟨(R u104 Z1857 104),(R Z5510 u96 96),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u63 Z2814 63),(R Z6194 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3574,(R (R Z6881 u4 4) u118 118),Z3574,Z3574⟩⟩,⟨⟨Z974,Z4818,Z974,Z974⟩,⟨(R u106 Z2169 106),(R Z5712 u96 96),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u106 Z3005 106),Z6455,(R u106 Z3005 106),(R u106 Z3005 106)⟩,⟨Z3774,(R (R Z7014 u70 70) u118 118),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R Z7047 u82 82),(R u65 Z21 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z4863,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2230,(R Z5747 u96 96),Z2230,Z2230⟩,⟨(R u127 Z3057 127),(R Z6552 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z318 15),Z4170,(R Z7221 u82 82),(R u15 Z318 15)⟩,⟨Z1393,Z5171,Z1393,Z1393⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5959 u4 4),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3239 63),(R (R Z6718 u4 4) u70 70),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u12 (R Z587 u4 4) 12),Z4420,Z7574,(R u12 (R Z587 u4 4) 12)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5298 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2634 113),(R (R Z6082 u70 70) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3420,(R Z6814 u4 4),Z3420,Z3420⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),Z4686,(R Z7746 u118 118),(R u15 (R u12 Z763 12) 15)⟩,⟨(R u38 Z1932 38),Z5549,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6236 u85 85),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3641,(R (R (R Z6915 u70 70) u82 82) u118 118),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3878,Z7103,(R u1 Z43 1)⟩,⟨Z1282,Z4898,Z1282,Z1282⟩,⟨(R u12 Z2261 12),Z5778,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3101,(R Z6583 u108 108),Z3101,Z3101⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z4211 u84 84) u96 96),(R Z7253 u82 82),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u12 Z1411 12),(R Z5212 u84 84),(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨(R u49 Z2511 49),(R Z5994 u4 4),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3258 127),(R Z6738 u4 4),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4482,(R Z7607 u108 108),(R u79 Z660 79)⟩,⟨Z1786,Z5421,Z1786,Z1786⟩,⟨Z2678,Z6107,Z2678,Z2678⟩,⟨Z3464,(R Z6844 u4 4),Z3464,Z3464⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4718,(R Z7792 u118 118),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2029,Z5581,Z2029,Z2029⟩,⟨(R u49 Z2929 49),Z6282,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3703,(R (R Z6966 u70 70) u108 108),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3998,Z7134,(R u65 Z118 65)⟩,⟨(R Z1309 u30 30),(R Z5072 u84 84),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨Z2339,Z5829,Z2339,Z2339⟩,⟨(R u63 Z3140 63),(R Z6624 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4320,(R (R Z7290 u82 82) u118 118),(R u65 Z449 65)⟩,⟨(R Z1471 u30 30),(R Z5237 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2536 113),(R Z6019 u4 4),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3291 127),(R (R Z6760 u4 4) u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u94 Z713 94),(R Z4536 u96 96),(R Z7632 u118 118),(R u94 Z713 94)⟩,⟨Z1820,Z5470,Z1820,Z1820⟩,⟨(R u113 Z2743 113),(R Z6151 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3522,(R (R Z6869 u4 4) u108 108),Z3522,Z3522⟩⟩,⟨⟨Z939,(R Z4774 u84 84),(R (R Z7846 u108 108) u118 118),Z939⟩,⟨Z2083,(R Z5657 u96 96),Z2083,Z2083⟩,⟨Z2983,Z6410,Z2983,Z2983⟩,⟨Z3758,(R Z6997 u70 70),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4044,(R Z7172 u118 118),(R u1 Z213 1)⟩,⟨Z1356,(R Z5142 u96 96),Z1356,Z1356⟩,⟨Z2364,Z5864,Z2364,Z2364⟩,⟨(R Z3199 u30 30),(R (R Z6684 u108 108) u118 118),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4370,Z7361,(R u15 (R u12 Z518 12) 15)⟩,⟨(R (R u94 Z1549 94) u96 96),(R (R Z5264 u84 84) u96 96),(R (R u94 Z1549 94) u96 96),(R (R u94 Z1549 94) u96 96)⟩,⟨(R u113 Z2570 113),(R Z6039 u70 70),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3342,(R (R Z6781 u4 4) u85 85),Z3342,Z3342⟩⟩,⟨⟨(R u79 Z746 79),Z4626,(R Z7676 u118 118),(R u79 Z746 79)⟩,⟨Z1871,(R Z5521 u96 96),Z1871,Z1871⟩,⟨(R u127 Z2834 127),(R Z6200 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3585,(R Z6885 u70 70),Z3585,Z3585⟩⟩,⟨⟨(R Z992 u24 24),Z4823,(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R u106 Z2179 106),(R Z5716 u96 96),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u106 Z3011 106),Z6472,(R u106 Z3011 106),(R u106 Z3011 106)⟩,⟨Z3800,(R (R Z7025 u70 70) u118 118),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3860,(R Z7053 u85 85),(R u65 Z25 65)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),Z4867,(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R Z2237 u108 108),(R Z5751 u96 96),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3068,Z6559,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z335 79),Z4178,(R (R Z7225 u82 82) u118 118),(R u79 Z335 79)⟩,⟨(R u12 Z1397 12),Z5181,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5964 u4 4) u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3245 63),(R (R Z6723 u4 4) u70 70),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u12 (R Z591 u4 4) 12),Z4430,Z7591,(R u12 (R Z591 u4 4) 12)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5302 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2647,(R Z6088 u70 70),Z2647,Z2647⟩,⟨Z3436,(R Z6819 u4 4),Z3436,Z3436⟩⟩,⟨⟨(R u15 Z767 15),Z4694,(R Z7760 u108 108),(R u15 Z767 15)⟩,⟨(R u38 Z1942 38),Z5563,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u88 Z2892 88),Z6248,(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3649,(R Z6922 u70 70),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3882,Z7108,(R u65 Z65 65)⟩,⟨Z1287,Z4903,Z1287,Z1287⟩,⟨Z2300,Z5783,Z2300,Z2300⟩,⟨Z3112,Z6591,Z3112,Z3112⟩⟩,⟨⟨Z406,(R Z4232 u84 84),(R Z7261 u82 82),Z406⟩,⟨Z1416,(R Z5220 u84 84),Z1416,Z1416⟩,⟨(R u49 Z2522 49),(R Z5999 u4 4),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3263 127),(R Z6744 u4 4),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z682,Z4500,(R Z7618 u108 108),Z682⟩,⟨Z1791,(R Z5443 u96 96),Z1791,Z1791⟩,⟨Z2687,Z6123,Z2687,Z2687⟩,⟨Z3489,(R Z6848 u4 4),Z3489,Z3489⟩⟩,⟨⟨Z888,Z4726,(R Z7809 u108 108),Z888⟩,⟨(R u104 Z2064 104),Z5585,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u113 Z2946 113),Z6291,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3719,(R Z6972 u70 70),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4008 u96 96),Z7148,(R u65 Z129 65)⟩,⟨Z1317,Z5105,Z1317,Z1317⟩,⟨Z2344,Z5834,Z2344,Z2344⟩,⟨(R u127 Z3154 127),(R Z6655 u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z459,Z4332,(R Z7306 u85 85),Z459⟩,⟨Z1492,(R Z5245 u84 84),Z1492,Z1492⟩,⟨Z2541,(R (R Z6024 u4 4) u118 118),Z2541,Z2541⟩,⟨(R u127 Z3296 127),(R (R Z6764 u4 4) u85 85),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4544 u96 96),(R Z7647 u108 108),(R u15 Z728 15)⟩,⟨(R Z1839 u40 40),Z5487,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u38 Z2761 38),(R Z6164 u118 118),(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3542,(R Z6873 u4 4),Z3542,Z3542⟩⟩,⟨⟨Z960,(R Z4780 u84 84),(R Z7852 u118 118),Z960⟩,⟨(R Z2108 u42 42),(R Z5662 u96 96),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z2990 u42 42),Z6420,(R Z2990 u42 42),(R Z2990 u42 42)⟩,⟨Z3762,(R Z7001 u70 70),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u38 Z251 38),Z4130,(R Z7182 u82 82),(R u38 Z251 38)⟩,⟨Z1370,(R Z5146 u96 96),Z1370,Z1370⟩,⟨Z2378,Z5870,Z2378,Z2378⟩,⟨(R u94 Z3210 94),(R Z6695 u118 118),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4380 u96 96),(R Z7395 u118 118),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5269 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2597 49),(R Z6054 u70 70),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3375,(R (R Z6787 u4 4) u85 85),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z750 79),Z4636,(R Z7681 u108 108),(R u79 Z750 79)⟩,⟨Z1897,(R Z5534 u96 96),Z1897,Z1897⟩,⟨(R u127 Z2846 127),(R Z6212 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3613,(R Z6893 u70 70),Z3613,Z3613⟩⟩,⟨⟨(R Z1045 u22 22),(R Z4838 u96 96),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R (R u106 Z2183 106) u108 108),(R Z5729 u96 96),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u63 Z3023 63),(R Z6486 u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨Z3826,(R (R Z7030 u70 70) u108 108),Z3826,Z3826⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36826 ok36826)
