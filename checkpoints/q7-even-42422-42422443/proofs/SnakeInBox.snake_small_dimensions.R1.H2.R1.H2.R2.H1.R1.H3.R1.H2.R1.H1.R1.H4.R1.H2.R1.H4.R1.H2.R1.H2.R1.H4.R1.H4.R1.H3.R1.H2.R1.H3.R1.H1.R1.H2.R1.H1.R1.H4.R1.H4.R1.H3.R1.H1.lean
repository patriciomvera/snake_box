import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s30917 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391835) (lf 57349) (lf 57349)) (node (lf 1053944579064422562) (lf 7527082309176361648144) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 131405532717255) (lf 1004400582565707784) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846332147) (lf 801722104780570644) (lf 16846332147) (lf 16846332147))) (node (node (lf 5033517067) (lf 878300893047848976) (lf 5033517067) (lf 5033517067)) (node (lf 11363716797751741530132) (lf 7600878299267658596380) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 12618104419557713788950) (lf 122607895412792) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 141303956283625) (lf 1044926379995037734) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1237015) (lf 864786796906020910) (lf 1237015) (lf 1237015)) (node (lf 102816351084699) (lf 1117005965339246632) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827023) (lf 7748434226463977652232) (lf 1827023) (lf 1827023)) (node (lf 8658067569) (lf 7748515317645549535288) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319055) (lf 107215269298240) (lf 1319055) (lf 1319055)) (node (lf 8486466157489704943750) (lf 9298140896832749518900) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196226605860044840) (lf 882806686598234124) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3359023) (lf 990900775847329862) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1204363) (lf 3211625) (lf 1204363) (lf 1204363)) (node (lf 16040452267) (lf 864770298930003984) (lf 16040452267) (lf 16040452267)) (node (lf 7583965201) (lf 14965932044) (lf 7583965201) (lf 7583965201)) (node (lf 66528305913909) (lf 9002893894868871446548) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5301985295) (lf 1080971122617221136) (lf 5301985295) (lf 5301985295)) (node (lf 93696104730989123407855638) (lf 8855364982673246896156) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 67626206978075) (lf 1004423676739420234) (lf 67626206978075) (lf 67626206978075)) (node (lf 8255135803) (lf 9002839863767970807850) (lf 8255135803) (lf 8255135803))) (node (node (lf 10805747849) (lf 1135014320159031342) (lf 10805747849) (lf 10805747849)) (node (lf 138550948823196) (lf 810743596075876398) (lf 138550948823196) (lf 138550948823196)) (node (lf 1876131) (lf 8117513223126915891208) (lf 1876131) (lf 1876131)) (node (lf 3187075) (lf 8117513249515194957880) (lf 3187075) (lf 3187075))) (node (node (lf 270365) (lf 963883583041880142) (lf 270365) (lf 270365)) (node (lf 129206509478091) (lf 1080966172667183162) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040943787) (lf 1044942872669356044) (lf 16040943787) (lf 16040943787)) (node (lf 3326265) (lf 945866979670638666) (lf 3326265) (lf 3326265)))) (node (node (node (lf 565253) (lf 3309941) (lf 565253) (lf 565253)) (node (lf 131954281660560) (lf 981863889644453904) (lf 131954281660560) (lf 131954281660560)) (node (lf 981902380672499858) (lf 1004423673115541524) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1117027414004498612) (lf 1044916484390453268) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 10035389081661512728584) (lf 918841536836894748) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 35737953558581) (lf 927840484519739432) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956933029609626) (lf 122610311331932) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14020102025499227553884) (lf 990885383758381098) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 12550643867) (lf 1135006070465912884) (lf 12550643867) (lf 12550643867)) (node (lf 1581217) (lf 7527109350565335220276) (lf 1581217) (lf 1581217)) (node (lf 7315693637) (lf 945837291111350284) (lf 7315693637) (lf 7315693637)) (node (lf 3375377) (lf 891820484265033796) (lf 3375377) (lf 3375377))) (node (node (lf 827445) (lf 1135024766928781398) (lf 827445) (lf 827445)) (node (lf 59928820162635) (lf 981896874993287244) (lf 59928820162635) (lf 59928820162635)) (node (lf 7449960527) (lf 120952453726220) (lf 7449960527) (lf 7449960527)) (node (lf 3195205) (lf 1098999263142838352) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13355901063) (lf 3473789) (lf 13355901063) (lf 13355901063)) (node (lf 6863008549520194945170) (lf 85767544438812) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 51133264076821) (lf 1004403883382341674) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577650871) (lf 828753596807315494) (lf 16577650871) (lf 16577650871))) (node (node (lf 7748434236364146507923) (lf 112163272884264) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526453) (lf 918839882200645672) (lf 12953526453) (lf 12953526453)) (node (lf 8389369885) (lf 8559955857719852957704) (lf 8389369885) (lf 8389369885)) (node (lf 2105595) (lf 8117459203021131530290) (lf 2105595) (lf 2105595))) (node (node (lf 10537361557) (lf 864793393975787578) (lf 10537361557) (lf 10537361557)) (node (lf 11953940561512599404548) (lf 9298077846437966217268) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15638257863) (lf 882798990016725004) (lf 15638257863) (lf 15638257863)) (node (lf 3473695) (lf 1098986069003206724) (lf 3473695) (lf 3473695))) (node (node (lf 7046766631) (lf 810727101253877776) (lf 7046766631) (lf 7046766631)) (node (lf 59928551661581) (lf 8855419053356566134862) (lf 59928551661581) (lf 59928551661581)) (node (lf 70926084186217) (lf 127550597431308) (lf 70926084186217) (lf 70926084186217)) (node (lf 3408207) (lf 134148204101720) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 155655) (lf 3375457) (lf 155655) (lf 155655)) (node (lf 352269) (lf 8043591143241168617488) (lf 352269) (lf 352269)) (node (lf 1071978770998050958) (lf 1004418174752014344) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577880243) (lf 7748461254658811691028) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624369291) (lf 878304191582781456) (lf 13624369291) (lf 13624369291)) (node (lf 12148170901) (lf 837755298235498524) (lf 12148170901) (lf 12148170901)) (node (lf 1108007568553951430) (lf 1004418178778546244) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153058410315284712) (lf 1044926379995103270) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1237139) (lf 927848737299611694) (lf 1237139) (lf 1237139)) (node (lf 16980123835) (lf 131948912214056) (lf 16980123835) (lf 16980123835)) (node (lf 1585337443753328672) (lf 828737104132898824) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 1056889) (lf 882806689282687032) (lf 1056889) (lf 1056889))) (node (node (lf 1269903) (lf 1116999922857476160) (lf 1269903) (lf 1269903)) (node (lf 15637979273) (lf 7527136373262611120182) (lf 15637979273) (lf 15637979273)) (node (lf 16712016103) (lf 945857082320945164) (lf 16712016103) (lf 16712016103)) (node (lf 3162419) (lf 8117513257211776352326) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1597587) (lf 3178861) (lf 1597587) (lf 1597587)) (node (lf 96218744414351) (lf 7600977371862391160848) (lf 96218744414351) (lf 96218744414351)) (node (lf 47834460741651) (lf 127558314950668) (lf 47834460741651) (lf 47834460741651)) (node (lf 112434676557187077582258228) (lf 9002902902068126203924) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 13892722831) (lf 1135014318145765392) (lf 13892722831) (lf 13892722831)) (node (lf 135802102669491) (lf 1116978477548601372) (lf 135802102669491) (lf 135802102669491)) (node (lf 12765696388745191309338) (lf 14965997648) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 16980598971) (lf 93464394596394) (lf 16980598971) (lf 16980598971))) (node (node (lf 828750302433935496) (lf 864790095440904244) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 516151) (lf 7600977388355065577518) (lf 516151) (lf 516151)) (node (lf 1892515) (lf 1098953083654438920) (lf 1892515) (lf 1892515)) (node (lf 3293443) (lf 1044936275599753272) (lf 3293443) (lf 3293443))) (node (node (lf 1319069) (lf 1117005968225271886) (lf 1319069) (lf 1319069)) (node (lf 129206375243915) (lf 9150503900445091135552) (lf 129206375243915) (lf 129206375243915)) (node (lf 1126030764498567338) (lf 108857020432396) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3473723) (lf 990902975944425546) (lf 3473723) (lf 3473723)))) (node (node (node (lf 107762072748165) (lf 3375481) (lf 107762072748165) (lf 107762072748165)) (node (lf 32439284424723) (lf 8855401004873196158992) (lf 32439284424723) (lf 32439284424723)) (node (lf 51133264076883) (lf 1004403883113906214) (lf 51133264076883) (lf 51133264076883)) (node (lf 8121147479) (lf 9003001981259928535060) (lf 8121147479) (lf 8121147479))) (node (node (lf 3422724115) (lf 981891931620196380) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023607) (lf 1116991671687872552) (lf 66524816023607) (lf 66524816023607)) (node (lf 6241869901) (lf 747672307484426248) (lf 6241869901) (lf 6241869901)) (node (lf 16980599029) (lf 1098971775352274986) (lf 16980599029) (lf 16980599029))) (node (node (lf 12550627467) (lf 878307492667850806) (lf 12550627467) (lf 12550627467)) (node (lf 1597507) (lf 7527136372163099492404) (lf 1597507) (lf 1597507)) (node (lf 827461) (lf 81371108376588) (lf 827461) (lf 827461)) (node (lf 3522833) (lf 909834882237677636) (lf 3522833) (lf 3522833))) (node (node (lf 30239321546759) (lf 1117024662070427760) (lf 30239321546759) (lf 30239321546759)) (node (lf 42336231399437) (lf 8855401037858544992332) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194347) (lf 115454627168268) (lf 16175194347) (lf 16175194347)) (node (lf 3342661) (lf 990907372917162066) (lf 3342661) (lf 3342661)))) (node (node (node (lf 22541129293831) (lf 3383707) (lf 22541129293831) (lf 22541129293831)) (node (lf 8929061901273685835922) (lf 7527055294175667142684) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327672045637) (lf 1099000916034355242) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528440295481) (lf 9002839861568947552294) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10182836931262867980292) (lf 117660831105064) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1116998273120780468) (lf 1116998268757737512) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 68725718491165) (lf 747672310303211528) (lf 68725718491165) (lf 68725718491165)) (node (lf 2105535) (lf 1044932977064804402) (lf 2105535) (lf 2105535))) (node (node (lf 14832345237) (lf 927843788759089210) (lf 14832345237) (lf 14832345237)) (node (lf 13758931077) (lf 8855364995867386429492) (lf 13758931077) (lf 13758931077)) (node (lf 16577781959) (lf 93464394285068) (lf 16577781959) (lf 16577781959)) (node (lf 3195173) (lf 9002956971651933814852) (lf 3195173) (lf 3195173))) (node (node (lf 7046897705) (lf 927820693310341136) (lf 7046897705) (lf 7046897705)) (node (lf 120960038027460) (lf 1080981565829988436) (lf 120960038027460) (lf 120960038027460)) (node (lf 13577380161132323242064) (lf 747678907372978196) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3342673)))) (node (node (node (node (lf 1138821) (lf 3490145) (lf 1138821) (lf 1138821)) (node (lf 164933992267788) (lf 7084369458605781860368) (lf 164933992267788) (lf 164933992267788)) (node (lf 62127843434573) (lf 122605478772748) (lf 62127843434573) (lf 62127843434573)) (node (lf 9224480056519836713138) (lf 7305793440084505690132) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 42333143965709) (lf 918841536031588368) (lf 42333143965709) (lf 42333143965709)) (node (lf 16443187381) (lf 918820091528314908) (lf 16443187381) (lf 16443187381)) (node (lf 9076798001593970114710) (lf 122608834707526) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315186360) (lf 1044926380263669798) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12282159251) (lf 963877534318641198) (lf 12282159251) (lf 12282159251)) (node (lf 12953493661) (lf 1117010363385823272) (lf 12953493661) (lf 12953493661)) (node (lf 942181) (lf 9002893888271801679880) (lf 942181) (lf 942181)) (node (lf 1056833) (lf 891813888537444408) (lf 1056833) (lf 1056833))) (node (node (lf 1564823) (lf 112163272949836) (lf 1564823) (lf 1564823)) (node (lf 127556637982856) (lf 918834385179476022) (lf 127556637982856) (lf 127556637982856)) (node (lf 16712081641) (lf 101162317971468) (lf 16712081641) (lf 16712081641)) (node (lf 3375413) (lf 9003002008747719229510) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1409359877) (lf 3375473) (lf 1409359877) (lf 1409359877)) (node (lf 12953444497) (lf 9150503874056812068880) (lf 12953444497) (lf 12953444497)) (node (lf 63228026183699) (lf 1004400583371014164) (lf 63228026183699) (lf 63228026183699)) (node (lf 139104933028083) (lf 81371108868116) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13892706439) (lf 878297595318222876) (lf 13892706439) (lf 13892706439)) (node (lf 135801968418983) (lf 9298140883638609985564) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003542139083) (lf 134155384815696) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846250171) (lf 1098971775352045610) (lf 16846250171) (lf 16846250171))) (node (node (lf 101165808402568) (lf 927848737702264884) (lf 101165808402568) (lf 101165808402568)) (node (lf 1564855) (lf 1116988373153251374) (lf 1564855) (lf 1564855)) (node (lf 1990851) (lf 1098953083654602760) (lf 1990851) (lf 1990851)) (node (lf 3482023) (lf 990893080339775544) (lf 3482023) (lf 3482023))) (node (node (lf 1581217) (lf 119859854393428) (lf 1581217) (lf 1581217)) (node (lf 8634058124478226456770) (lf 963875879145603136) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 68727060930637) (lf 945866977925742604) (lf 68727060930637) (lf 68727060930637)) (node (lf 3375425) (lf 115454627168336) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4765048839) (lf 3506553) (lf 4765048839) (lf 4765048839)) (node (lf 11289920815357093109778) (lf 9298140877041540218896) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 51132995625029) (lf 122606687223846) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130803) (lf 765703201487142950) (lf 16712130803) (lf 16712130803))) (node (node (lf 10403094675) (lf 95668450738216) (lf 10403094675) (lf 10403094675)) (node (lf 66524279119913) (lf 927841584031383592) (lf 66524279119913) (lf 66524279119913)) (node (lf 68725718605909) (lf 74772159496200) (lf 68725718605909) (lf 68725718605909)) (node (lf 17249050845) (lf 828760195219259442) (lf 17249050845) (lf 17249050845))) (node (node (lf 1286173) (lf 107214598209590) (lf 1286173) (lf 1286173)) (node (lf 680003) (lf 8043645206227906461748) (lf 680003) (lf 680003)) (node (lf 134155989721284) (lf 828753594659684364) (lf 134155989721284) (lf 134155989721284)) (node (lf 3326229) (lf 8560199085085080240196) (lf 3326229) (lf 3326229))) (node (node (lf 10847144912193109417990) (lf 6641530507245635469328) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 51132727140421) (lf 9150666036628746534988) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040943823) (lf 1098993765584617484) (lf 16040943823) (lf 16040943823)) (node (lf 3293511) (lf 9003002015344788996178) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1188972292462395396) (lf 95668450910254) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 64325255864371) (lf 7600869292068403839004) (lf 64325255864371) (lf 64325255864371)) (node (lf 102762974726248130400632900) (lf 1004413779524010034) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 66527500640313) (lf 9002893904764476096550) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 83418980840616371454885892) (lf 131954482479144) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11585104751532957909018) (lf 963882476215304232) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 139103053652125) (lf 747672312182259720) (lf 139103053652125) (lf 139103053652125)) (node (lf 2023663) (lf 8117513246216660074546) (lf 2023663) (lf 2023663))) (node (node (lf 270351) (lf 963877535123947578) (lf 270351) (lf 270351)) (node (lf 12027736550504854511682) (lf 981883680853753908) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1908841) (lf 828760191729549324) (lf 1908841) (lf 1908841)) (node (lf 3162407) (lf 1098986069003272260) (lf 3162407) (lf 3162407))) (node (node (lf 3959808043) (lf 1134986279256391696) (lf 3959808043) (lf 3959808043)) (node (lf 14765629636) (lf 1117012562409111636) (lf 14765629636) (lf 14765629636)) (node (lf 17248952553) (lf 765693306419363860) (lf 17248952553) (lf 17248952553)) (lf 3424597)))) (node (node (node (node (lf 1138823) (lf 3195235) (lf 1138823) (lf 1138823)) (node (lf 11142328850567594852366) (lf 837748701165731856) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 62127843434513) (lf 122607492284428) (lf 62127843434513) (lf 62127843434513)) (node (lf 68727597867109) (lf 882786896731209748) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 81000833945388945089052676) (lf 107212048072720) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1499191) (lf 9150503880653881835548) (lf 1499191) (lf 1499191)) (node (lf 8120901717) (lf 1099000917913403462) (lf 8120901717) (lf 8120901717)) (node (lf 8389615675) (lf 828755795293700138) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429905047) (lf 1080971124630487086) (lf 14429905047) (lf 14429905047)) (node (lf 105565599989916) (lf 1117024657037197352) (lf 105565599989916) (lf 105565599989916)) (node (lf 1892581) (lf 945830694042075144) (lf 1892581) (lf 1892581)) (node (lf 17249018097) (lf 1044936275599687736) (lf 17249018097) (lf 17249018097))) (node (node (lf 8191210140627507527822) (lf 1117004870861127756) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 50033081294923) (lf 9150512902146787754038) (lf 50033081294923) (lf 50033081294923)) (node (lf 7315742763) (lf 107757508788236) (lf 7315742763) (lf 7315742763)) (node (lf 3522871) (lf 1044946171204337738) (lf 3522871) (lf 3522871)))) (node (node (node (lf 106501) (lf 3506545) (lf 106501) (lf 106501)) (node (lf 12886327440) (lf 8855364976076177129488) (lf 12886327440) (lf 12886327440)) (node (lf 120410953375891) (lf 1004413777510744084) (lf 120410953375891) (lf 120410953375891)) (node (lf 136905641205941) (lf 8560235087493820203028) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 44531361882121) (lf 878301993364799516) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653869361651925142) (lf 1116988373152940072) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003407790235) (lf 1099000918718709842) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727329366109) (lf 1044928579018358826) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6107144219) (lf 981891933230809140) (lf 6107144219) (lf 6107144219)) (node (lf 11806492703664705568800) (lf 7896026217641687826484) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852597349) (lf 828743699054886924) (lf 7852597349) (lf 7852597349)) (node (lf 3227913) (lf 1098979471933669432) (lf 3227913) (lf 3227913))) (node (node (lf 434217) (lf 138551552344148) (lf 434217) (lf 434217)) (node (lf 8634058124478159274122) (lf 8855365009061525962828) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 110016824881924623630630988) (lf 111057922768908) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3506497) (lf 127550328864848) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13355786375) (lf 3375485) (lf 13355786375) (lf 13355786375)) (node (lf 133602945179827) (lf 810733698323644444) (lf 133602945179827) (lf 133602945179827)) (node (lf 46734814781461) (lf 1044957720237375526) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880279) (lf 801731998506172454) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161207443) (lf 102265520603176) (lf 14161207443) (lf 14161207443)) (node (lf 12416639157) (lf 918836583665713192) (lf 12416639157) (lf 12416639157)) (node (lf 8389369941) (lf 74774038544392) (lf 8389369941) (lf 8389369941)) (node (lf 1056879) (lf 882803390747803698) (lf 1056879) (lf 1056879))) (node (node (lf 10478164982626875818004) (lf 1080971125167358006) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1728707) (lf 918833285667848244) (lf 1728707) (lf 1728707)) (node (lf 7047274535) (lf 91266713174028) (lf 7047274535) (lf 7047274535)) (node (lf 3490077) (lf 107758045757508) (lf 3490077) (lf 3490077))) (node (node (lf 1035927981061849222) (lf 702640712344371216) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 51132727140365) (lf 1117005965339295822) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040714415) (lf 134148203937804) (lf 16040714415) (lf 16040714415)) (node (lf 3244363) (lf 120953527566424) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1187977) (lf 107212047712272) (lf 1187977) (lf 1187977)) (node (lf 3825639445) (lf 9150395794262824747036) (lf 3825639445) (lf 3825639445)) (node (lf 48934106587207) (lf 122607492759602) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955258445145505848) (lf 909818391442309158) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10537312389) (lf 810743601377476654) (lf 10537312389) (lf 10537312389)) (node (lf 16845856947) (lf 1135019264605519912) (lf 16845856947) (lf 16845856947)) (node (lf 1135028616763637916) (lf 8117333079141820743688) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 1958079) (lf 1098976173398622258) (lf 1958079) (lf 1958079))) (node (node (lf 516111) (lf 1116999922454822970) (lf 516111) (lf 516111)) (node (lf 15503843527) (lf 8855401024664405458996) (lf 15503843527) (lf 15503843527)) (node (lf 13282196226605860044900) (lf 945853783786012684) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3457321) (lf 9003056050843736145988) (lf 3457321) (lf 3457321))) (node (node (lf 129205167055019) (lf 783705505637187600) (lf 129205167055019) (lf 129205167055019)) (node (lf 43435743043599) (lf 1135043453861691476) (lf 43435743043599) (lf 43435743043599)) (node (lf 7852679219) (lf 7305712375291212873748) (lf 7852679219) (lf 7852679219)) (lf 3490135))))) (node (node (node (node (node (lf 155653) (lf 3473755) (lf 155653) (lf 155653)) (node (lf 1053937981793255562) (lf 7600869285471334072336) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 131405532684431) (lf 1004403881100640264) (lf 131405532684431) (lf 131405532684431)) (node (lf 16443662547) (lf 9002812830075578630164) (lf 16443662547) (lf 16443662547))) (node (node (lf 11476787339) (lf 819744752043212816) (lf 11476787339) (lf 11476787339)) (node (lf 12416622771) (lf 819740899725983772) (lf 12416622771) (lf 12416622771)) (node (lf 12618104419557713690646) (lf 1099000916973879352) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 141303956283577) (lf 91266713518118) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3691175955) (lf 918829992434565166) (lf 3691175955) (lf 3691175955)) (node (lf 9224227823600260169882) (lf 1135020364117164072) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6241853521) (lf 801715507710803976) (lf 6241853521) (lf 6241853521)) (node (lf 1056893) (lf 882806687940509752) (lf 1056893) (lf 1056893))) (node (node (lf 1564833) (lf 963877535526600768) (lf 1564833) (lf 1564833)) (node (lf 15637995717) (lf 9150666023434607001652) (lf 15637995717) (lf 15637995717)) (node (lf 13282196226605860028456) (lf 891813885987192844) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3408175) (lf 1044943972181082182) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1335435) (lf 3260777) (lf 1335435) (lf 1335435)) (node (lf 11745419407) (lf 8855301925681393827856) (lf 11745419407) (lf 11745419407)) (node (lf 12396716465226540220432) (lf 122609640030220) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 68727329169461) (lf 7748524305053594992660) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9731956875) (lf 1116982327450206224) (lf 9731956875) (lf 9731956875)) (node (lf 93696104730989123407757334) (lf 963856087936303132) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12765696388745191374922) (lf 122609103372362) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 16980599027) (lf 882798992701292586) (lf 16980599027) (lf 16980599027))) (node (node (lf 12416458901) (lf 819754099167117364) (lf 12416458901) (lf 12416458901)) (node (lf 138551351476380) (lf 9150395804158429397038) (lf 138551351476380) (lf 138551351476380)) (node (lf 1925351) (lf 9002956938666584981512) (lf 1925351) (lf 1925351)) (node (lf 3195139) (lf 945857084065988664) (lf 3195139) (lf 3195139))) (node (node (lf 4362346513) (lf 981897981551394894) (lf 4362346513) (lf 4362346513)) (node (lf 113813212455051) (lf 7600977398250670227520) (lf 113813212455051) (lf 113813212455051)) (node (lf 16846250187) (lf 107759387836428) (lf 16846250187) (lf 16846250187)) (node (lf 3359035) (lf 9002956974950468698186) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000343173) (lf 3342709) (lf 10000343173) (lf 10000343173)) (node (lf 16107700368) (lf 1080943082922999824) (lf 16107700368) (lf 16107700368)) (node (lf 1089988771729391762) (lf 122605479493652) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1135041812513980596) (lf 81371108933652) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10035389081661512712200) (lf 927848736091652124) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 31339772813353) (lf 98961684070440) (lf 31339772813353) (lf 31339772813353)) (node (lf 9224371956382669815962) (lf 127558314983528) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020088513050675347548) (lf 9003001993354556440618) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14698127515) (lf 1135014320561684532) (lf 14698127515) (lf 14698127515)) (node (lf 2105537) (lf 8855274923874838855732) (lf 2105537) (lf 2105537)) (node (lf 893029) (lf 81369766199308) (lf 893029) (lf 893029)) (node (lf 3408145) (lf 8117459212916736180292) (lf 3408145) (lf 3408145))) (node (node (lf 1315106070263562244) (lf 1080983770423492698) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 44535388921869) (lf 1080976068271833164) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449960495) (lf 127550328799244) (lf 7449960495) (lf 7449960495)) (node (lf 3227973) (lf 127550597431376) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13356032135) (lf 3506557) (lf 13356032135) (lf 13356032135)) (node (lf 8929061901273753084066) (lf 1080949679992406044) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 64327403610181) (lf 122606955659306) (lf 64327403610181) (lf 64327403610181)) (node (lf 9150697582724241866934) (lf 8117396146029278461990) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1220629) (lf 113260637044776) (lf 1220629) (lf 1220629)) (node (lf 136902151184565) (lf 927847081589604392) (lf 136902151184565) (lf 136902151184565)) (node (lf 68725718556749) (lf 666607518889443336) (lf 68725718556749) (lf 68725718556749)) (node (lf 2105591) (lf 9002902918560800620594) (lf 2105591) (lf 2105591))) (node (node (lf 14832345243) (lf 878307492936286266) (lf 14832345243) (lf 14832345243)) (node (lf 11953940565910645915652) (lf 927840484922605620) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638257831) (lf 891806189405683724) (lf 15638257831) (lf 15638257831)) (node (lf 3490079) (lf 945863679793578052) (lf 3490079) (lf 3490079))) (node (node (lf 57728185999399) (lf 819734300642836496) (lf 57728185999399) (lf 57728185999399)) (node (lf 59929625468941) (lf 9150666037728258162766) (lf 59929625468941) (lf 59929625468941)) (node (lf 62129722695761) (lf 1099005860212703244) (lf 62129722695761) (lf 62129722695761)) (node (lf 3440975) (lf 9003056064037875679324) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 155659) (lf 3408225) (lf 155659) (lf 155659)) (node (lf 892971) (lf 8855247882485865283600) (lf 892971) (lf 892971)) (node (lf 1071978770998018190) (lf 122604674023432) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846315731) (lf 828743701202665492) (lf 16846315731) (lf 16846315731))) (node (node (lf 13624500363) (lf 864780748316999696) (lf 13624500363) (lf 13624500363)) (node (lf 16443154611) (lf 7527136358968959959068) (lf 16443154611) (lf 16443154611)) (node (lf 999917328870719638) (lf 122608700555332) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9445854497302812360888) (lf 91266713583654) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1237127) (lf 95668451049518) (lf 1237127) (lf 1237127)) (node (lf 12550840477) (lf 136347495596072) (lf 12550840477) (lf 12550840477)) (node (lf 1585337443753263136) (lf 8560117987306438590472) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 8658034753) (lf 9002893914660080746552) (lf 8658034753) (lf 8658034753))) (node (node (lf 1564827) (lf 1135014321366990912) (lf 1564827) (lf 1564827)) (node (lf 15570878660) (lf 7600923349557583544374) (lf 15570878660) (lf 15570878660)) (node (lf 136905372803301) (lf 101160975794188) (lf 136905372803301) (lf 136905372803301)) (node (lf 3195187) (lf 9002956972751445442630) (lf 3195187) (lf 3195187)))) (node (node (node (lf 7158066364012550996100) (lf 3244397) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131403384971431) (lf 918813494458548240) (lf 131403384971431) (lf 131403384971431)) (node (lf 63228026200147) (lf 14966161420) (lf 63228026200147) (lf 63228026200147)) (node (lf 112434528969722038816768052) (lf 7748542319452104507412) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 11745222795) (lf 89620666974236) (lf 11745222795) (lf 11745222795)) (node (lf 101717107859607) (lf 1134992876326518812) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733439179) (lf 122610311200848) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846315739) (lf 990885382684540970) (lf 16846315739) (lf 16846315739))) (node (node (lf 87970997764232) (lf 878307492533633076) (lf 87970997764232) (lf 87970997764232)) (node (lf 516143) (lf 918829987132964910) (lf 516143) (lf 516143)) (node (lf 1990891) (lf 8560280116893024223240) (lf 1990891) (lf 1990891)) (node (lf 3318163) (lf 101162318233656) (lf 3318163) (lf 3318163))) (node (node (lf 10805813393) (lf 1117005970372755534) (lf 10805813393) (lf 10805813393)) (node (lf 129207314800843) (lf 927847081992372288) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584194667) (lf 108857557303308) (lf 7584194667) (lf 7584194667)) (node (lf 3506491) (lf 9003002010946742485066) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1105927) (lf 3424633) (lf 1105927) (lf 1105927)) (node (lf 63225878470707) (lf 9150548910053085855760) (lf 63225878470707) (lf 63225878470707)) (node (lf 48933972369477) (lf 1004410480183771174) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121147447) (lf 9003056024455457079316) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570207763) (lf 1080971123422527516) (lf 5570207763) (lf 5570207763)) (node (lf 66524279136297) (lf 1135006070465789992) (lf 66524279136297) (lf 66524279136297)) (node (lf 8389369947) (lf 765686706262343688) (lf 8389369947) (lf 8389369947)) (node (lf 16980599005) (lf 7305739413381651562546) (lf 16980599005) (lf 16980599005))) (node (node (lf 14698111115) (lf 918841538581725238) (lf 14698111115) (lf 14698111115)) (node (lf 565315) (lf 7600923348458071916596) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 1098959680723648524) (lf 16443580645) (lf 16443580645)) (node (lf 3178773) (lf 7748542345840383574084) (lf 3178773) (lf 3178773))) (node (node (lf 56628540153895) (lf 1135039060579942512) (lf 56628540153895) (lf 56628540153895)) (node (lf 59929625469003) (lf 9150548943038434689100) (lf 59929625469003) (lf 59929625469003)) (node (lf 16175194343) (lf 990907372917112844) (lf 16175194343) (lf 16175194343)) (node (lf 3162439) (lf 115455969394770) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9740061023700435124228) (lf 3473791) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1482805) (lf 783712102706954268) (lf 1482805) (lf 1482805)) (node (lf 51132995510293) (lf 1004403883919212594) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528306077785) (lf 882796791798988838) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10182981046450943836164) (lf 119857706909736) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1531963) (lf 1135012667535654952) (lf 1531963) (lf 1531963)) (node (lf 139103053766861) (lf 747672310840082440) (lf 139103053766861) (lf 139103053766861)) (node (lf 2056439) (lf 97863783284786) (lf 2056439) (lf 2056439))) (node (node (lf 990879889489084564) (lf 927848738104918074) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1026932878448541828) (lf 9150512901047276126260) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16577781927) (lf 990885382684229644) (lf 16577781927) (lf 16577781927)) (node (lf 3260709) (lf 990899676335767620) (lf 3260709) (lf 3260709))) (node (node (lf 7046766601) (lf 79170474672144) (lf 7046766601) (lf 7046766601)) (node (lf 13758972100) (lf 1117010363385823316) (lf 13758972100) (lf 13758972100)) (node (lf 13577380161132323209296) (lf 747678907909849108) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3162451)))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1204357) (lf 1204357)) (node (lf 1433647) (lf 7527091316375616405520) (lf 1433647) (lf 1433647)) (node (lf 44535523155985) (lf 105014500835340) (lf 44535523155985) (lf 44535523155985)) (node (lf 2007157) (lf 7453367392674450538516) (lf 2007157) (lf 2007157))) (node (node (lf 5167521805) (lf 927831143100301328) (lf 5167521805) (lf 5167521805)) (node (lf 134702591025301) (lf 7896125283639350624284) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973401685) (lf 1004418178912763974) (lf 5973401685) (lf 5973401685)) (node (lf 1153058410180968632) (lf 9003056034351061729318) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 14429642899) (lf 981880387217866798) (lf 14429642899) (lf 14429642899)) (node (lf 16980123829) (lf 1135024762163740712) (lf 16980123829) (lf 16980123829)) (node (lf 942183) (lf 891787498379329544) (lf 942183) (lf 942183)) (node (lf 17249050873) (lf 909828287046959160) (lf 17249050873) (lf 17249050873))) (node (node (lf 1826967) (lf 963882483530252364) (lf 1826967) (lf 1826967)) (node (lf 15570878600) (lf 7896125297933001785398) (lf 15570878600) (lf 15570878600)) (node (lf 1117024664621465828) (lf 1098979471933243404) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3359031) (lf 1098987168515063878) (lf 3359031) (lf 3359031)))) (node (node (node (lf 73733) (lf 3408241) (lf 73733) (lf 73733)) (node (lf 16174817455) (lf 9298077826646756917264) (lf 16174817455) (lf 16174817455)) (node (lf 102158438002440724053245970) (lf 1004403881905946644) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 136905641320629) (lf 1098959680724140052) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 13892968591) (lf 810737553593761820) (lf 13892968591) (lf 13892968591)) (node (lf 135801968320663) (lf 9298275991627431346204) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510733373595) (lf 122609640079442) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846119099) (lf 8117513241818613563434) (lf 16846119099) (lf 16846119099))) (node (node (lf 101165808386184) (lf 107214463991860) (lf 101165808386184) (lf 101165808386184)) (node (lf 1564847) (lf 1135002771931168814) (lf 1564847) (lf 1564847)) (node (lf 1990819) (lf 747678904554258444) (lf 1990819) (lf 1990819)) (node (lf 3383707) (lf 9003002001051137835064) (lf 3383707) (lf 3383707))) (node (node (lf 1368227) (lf 131952334995540) (lf 1368227) (lf 1368227)) (node (lf 8043708269824413548682) (lf 1080969471202066496) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8389533805) (lf 111056580591628) (lf 8389533805) (lf 8389533805)) (node (lf 3408193) (lf 990907372917112912) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9597689991) (lf 3539321) (lf 9597689991) (lf 9597689991)) (node (lf 11289920815357227327506) (lf 9150666003643397701648) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 64327672045651) (lf 1004418176765280294) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130791) (lf 8117333095634495160358) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013707411) (lf 98966985670696) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023593) (lf 963870381587218472) (lf 66524816023593) (lf 66524816023593)) (node (lf 51133398294557) (lf 74772696367112) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980549853) (lf 7305793456577180106802) (lf 16980549853) (lf 16980549853))) (node (node (lf 51129237020685) (lf 963877534855512118) (lf 51129237020685) (lf 51129237020685)) (node (lf 1614019) (lf 8855301945472603127860) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 91264834125836) (lf 1892455) (lf 1892455)) (node (lf 3375389) (lf 909834884116725828) (lf 3375389) (lf 3375389))) (node (node (lf 819750800901554310) (lf 7084252365015470014480) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 59928820162629) (lf 963883575726997582) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943791) (lf 120952453791756) (lf 16040943791) (lf 16040943791)) (node (lf 3342663) (lf 9003056058540317540434) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1188972292932182020) (lf 734172510832263184) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 3557187605) (lf 810733700471226396) (lf 3557187605) (lf 3557187605)) (node (lf 102762089264516544363790356) (lf 122607492530226) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 113643749955258445950943320) (lf 891803991053746214) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10182981059645553156100) (lf 136350381572136) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 11585104751532957843482) (lf 981896874993221672) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 138553297944780) (lf 9002758780282980319240) (lf 138553297944780) (lf 138553297944780)) (node (lf 2023647) (lf 945853785531105330) (lf 2023647) (lf 2023647))) (node (node (lf 221207) (lf 981891933633462330) (lf 221207) (lf 221207)) (node (lf 12027736546106338197510) (lf 1080962874132299828) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66527500754985) (lf 882803388063301644) (lf 66527500754985) (lf 66527500754985)) (node (lf 3211559) (lf 990899677409542212) (lf 3211559) (lf 3211559))) (node (node (lf 3959775243) (lf 6641611572038928285712) (lf 3959775243) (lf 3959775243)) (node (lf 1695823) (lf 1135026961187029076) (lf 1695823) (lf 1695823)) (node (lf 140753663541480) (lf 765693307761541140) (lf 140753663541480) (lf 140753663541480)) (lf 3490133)))) (node (node (node (node (lf 1204359) (lf 3260771) (lf 1204359) (lf 1204359)) (node (lf 11142328850567594819598) (lf 9150422809263519252496) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7583965261) (lf 122608700391436) (lf 7583965261) (lf 7583965261)) (node (lf 68727597867093) (lf 8117450179329202356244) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1171471) (lf 963877532305375248) (lf 1171471) (lf 1171471)) (node (lf 31339772796967) (lf 9298077833243826683932) (lf 31339772796967) (lf 31339772796967)) (node (lf 1549304248486510676) (lf 122609103142986) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 8255332443) (lf 8117396148228301717546) (lf 8255332443) (lf 8255332443))) (node (node (lf 10134659209) (lf 1116988376039227438) (lf 10134659209) (lf 10134659209)) (node (lf 138551351525556) (lf 1135039055815114792) (lf 138551351525556) (lf 138551351525556)) (node (lf 1925349) (lf 1044909887320621064) (lf 1925349) (lf 1925349)) (node (lf 17249018049) (lf 101162318168120) (lf 17249018049) (lf 17249018049))) (node (node (lf 1318945) (lf 1135019269370642508) (lf 1318945) (lf 1318945)) (node (lf 99740291179273090748661770) (lf 1080963973643927606) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8255266891) (lf 945863679390810124) (lf 8255266891) (lf 8255266891)) (node (lf 3211577) (lf 111057922818122) (lf 3211577) (lf 3211577)))) (node (node (node (lf 4630618117) (lf 3539313) (lf 4630618117) (lf 4630618117)) (node (lf 16107700398) (lf 9150512881256066826256) (lf 16107700398) (lf 16107700398)) (node (lf 133605092909203) (lf 122605479264276) (lf 133605092909203) (lf 133605092909203)) (node (lf 1135043461982863588) (lf 945837292856688660) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10035172900632860393480) (lf 878304192388087836) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 9076653869361651826838) (lf 819754091852234792) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029675210) (lf 122610311200856) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658419804) (lf 93465736839210) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6107389979) (lf 1080971125033140276) (lf 6107389979) (lf 6107389979)) (node (lf 1441222253865320480) (lf 9150404814656219037748) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7047258181) (lf 882786895388639244) (lf 7047258181) (lf 7047258181)) (node (lf 3293449) (lf 7453376426261984362564) (lf 3293449) (lf 3293449))) (node (node (lf 335877) (lf 981902379597906006) (lf 335877) (lf 335877)) (node (lf 1679437) (lf 9150512914241415659596) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 1098989367538040844) (lf 1957999) (lf 1957999)) (node (lf 3522881) (lf 7248478288) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208351879) (lf 3391869) (lf 11208351879) (lf 11208351879)) (node (lf 102816485367955) (lf 819740897712603164) (lf 102816485367955) (lf 102816485367955)) (node (lf 64327135158293) (lf 105014501408806) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880247) (lf 801732000385220646) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013756563) (lf 107214866432040) (lf 12013756563) (lf 12013756563)) (node (lf 12953526455) (lf 963872580610506792) (lf 12953526455) (lf 12953526455)) (node (lf 6241820701) (lf 1098953083653816328) (lf 6241820701) (lf 6241820701)) (node (lf 1007735) (lf 9002893911361545863218) (lf 1007735) (lf 1007735))) (node (node (lf 10478164982626875817996) (lf 1116992774085738550) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1613893) (lf 8043699249423435006004) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 1098969576328445964) (lf 6912794663) (lf 6912794663)) (node (lf 3522845) (lf 990899676335702084) (lf 3522845) (lf 3522845))) (node (node (lf 8486322024707295297670) (lf 8043483056850111528976) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928820162573) (lf 1135020364117213262) (lf 59928820162573) (lf 59928820162573)) (node (lf 8855513644349823500462) (lf 1044956066809085964) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3293515) (lf 1098999263142838360) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1138699) (lf 783715955024183312) (lf 1138699) (lf 1138699)) (node (lf 7852204085) (lf 9297969746852769595420) (lf 7852204085) (lf 7852204085)) (node (lf 48934106587159) (lf 1099000916571226162) (lf 48934106587159) (lf 48934106587159)) (node (lf 136905775554793) (lf 945847186716491814) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12147990677) (lf 819750800632234030) (lf 12147990677) (lf 12147990677)) (node (lf 12550758555) (lf 113255335444520) (lf 12550758555) (lf 12550758555)) (node (lf 138553297830044) (lf 765686710691774472) (lf 138553297830044) (lf 138553297830044)) (node (lf 9445859000902036996286) (lf 1098976173398786098) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10551816850932691550222) (lf 1135014320964337722) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 13893165191) (lf 9150548929844295155764) (lf 13893165191) (lf 13893165191)) (node (lf 108807751488355205487820840) (lf 97862440861708) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3522857) (lf 1098986069003436100) (lf 3522857) (lf 3522857))) (node (node (lf 129204361715851) (lf 6715425569931664982032) (lf 129204361715851) (lf 129204361715851)) (node (lf 12322785372643846045710) (lf 122604673400840) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 7986896947) (lf 801722102901522452) (lf 7986896947) (lf 7986896947)) (lf 3178841))))) (node (node (node (node (node (lf 548869) (lf 3490139) (lf 548869) (lf 548869)) (node (lf 1053944578863022218) (lf 810727103401459728) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1071978770998051014) (lf 1004411577682149384) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16443662515) (lf 7231952420594004721684) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624270987) (lf 878301992559493136) (lf 13624270987) (lf 13624270987)) (node (lf 101716973740181) (lf 9150404801462079504412) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804116164807) (lf 1004411581708681284) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905641238713) (lf 1098969576328790054) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 5838659591) (lf 918841538044854318) (lf 5838659591) (lf 5838659591)) (node (lf 12953542837) (lf 117653516222504) (lf 12953542837) (lf 12953542837)) (node (lf 1585337443753328720) (lf 9002812823478508863496) (lf 1585337443753328720) (lf 1585337443753328720)) (node (lf 8658067521) (lf 8117450199120411656248) (lf 8658067521) (lf 8658067521))) (node (node (lf 1826977) (lf 981891934036115520) (lf 1826977) (lf 1826977)) (node (lf 13356277897) (lf 9298239976024551850036) (lf 13356277897) (lf 13356277897)) (node (lf 136905372803303) (lf 909828284765110284) (lf 136905372803303) (lf 136905372803303)) (node (lf 3440943) (lf 1098987168514834502) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1597579) (lf 3309929) (lf 1597579) (lf 1597579)) (node (lf 16040452263) (lf 9150449830861283524624) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 14965997580) (lf 1728595) (lf 1728595)) (node (lf 112434676557187077582389332) (lf 891794095985967124) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 9731956871) (lf 1116999919636250640) (lf 9731956871) (lf 9731956871)) (node (lf 101717107957927) (lf 981870486714220572) (lf 101717107957927) (lf 101717107957927)) (node (lf 12765561280206010400794) (lf 1099000918181838922) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 16980599019) (lf 9002893906963499352106) (lf 16980599019) (lf 16980599019))) (node (node (lf 12416360585) (lf 837768497676632116) (lf 12416360585) (lf 12416360585)) (node (lf 532543) (lf 837765193840148526) (lf 532543) (lf 532543)) (node (lf 1990887) (lf 1044909887320686600) (lf 1990887) (lf 1990887)) (node (lf 3219847) (lf 9002956965054864048184) (lf 3219847) (lf 3219847))) (node (node (lf 270353) (lf 1080977171206242382) (lf 270353) (lf 270353)) (node (lf 129207314784459) (lf 918839882737614912) (lf 129207314784459) (lf 129207314784459)) (node (lf 16846250155) (lf 1098986069003108364) (lf 16846250155) (lf 16846250155)) (node (lf 3391803) (lf 111057922883658) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221568645) (lf 3252619) (lf 13221568645) (lf 13221568645)) (node (lf 1466419) (lf 1116971880478834704) (lf 1466419) (lf 1466419)) (node (lf 1089990970752647314) (lf 1099000914557960212) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1135043461982748852) (lf 1098959680724205588) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 87970662170760) (lf 107212853379100) (lf 87970662170760) (lf 87970662170760)) (node (lf 66524279136309) (lf 963869282075574312) (lf 66524279136309) (lf 66524279136309)) (node (lf 1810525) (lf 134155384815724) (lf 1810525) (lf 1810525)) (node (lf 14020102025498824900700) (lf 1044928579286925354) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 12550627475) (lf 837769597188259894) (lf 12550627475) (lf 12550627475)) (node (lf 12953526433) (lf 9150422829054728552500) (lf 12953526433) (lf 12953526433)) (node (lf 7852564549) (lf 990873288056143884) (lf 7852564549) (lf 7852564549)) (node (lf 3457297) (lf 891820485607211076) (lf 3457297) (lf 3457297))) (node (node (lf 1368103) (lf 1117012567442522202) (lf 1368103) (lf 1368103)) (node (lf 51132458688581) (lf 1117004865827668044) (lf 51132458688581) (lf 51132458688581)) (node (lf 7449927759) (lf 7248412684) (lf 7449927759) (lf 7449927759)) (node (lf 3260741) (lf 1099005860212703312) (lf 3260741) (lf 3260741)))) (node (node (node (lf 7305658333200028598407) (lf 3539325) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8929043885775664726162) (lf 1116978477548240924) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48933972254741) (lf 122606955724842) (lf 48933972254741) (lf 48933972254741)) (node (lf 2039929) (lf 8560118003799113007142) (lf 2039929) (lf 2039929))) (node (node (lf 46731190509587) (lf 113262784528424) (lf 46731190509587) (lf 46731190509587)) (node (lf 16711622837) (lf 105558753935400) (lf 16711622837) (lf 16711622837)) (node (lf 51132995575837) (lf 6272640657369000624136) (lf 51132995575837) (lf 51132995575837)) (node (lf 2105583) (lf 945853783786258482) (lf 2105583) (lf 2105583))) (node (node (lf 10805813397) (lf 918836589504331834) (lf 10805813397) (lf 10805813397)) (node (lf 97926681115943859833552900) (lf 7896134304032744914996) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911047) (lf 909820588183601164) (lf 16040911047) (lf 16040911047)) (node (lf 3522847) (lf 8117513256112264724548) (lf 3522847) (lf 3522847))) (node (node (lf 57727112241161) (lf 864770297587630096) (lf 57727112241161) (lf 57727112241161)) (node (lf 121509793849541) (lf 9298239990318203011150) (lf 121509793849541) (lf 121509793849541)) (node (lf 13577380161132323242088) (lf 134148204101644) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3457359) (lf 1098999263142969436) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 9518817189505810874372) (lf 3440993) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 7315218445) (lf 9150395787665754980368) (lf 7315218445) (lf 7315218445)) (node (lf 8781650092016033906830) (lf 122604674187272) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315699) (lf 828743702544842772) (lf 16846315699) (lf 16846315699))) (node (node (lf 909820593553129611) (lf 878307490117713936) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 134702322573461) (lf 9150449837458353291292) (lf 134702322573461) (lf 134702322573461)) (node (lf 1108007568553951382) (lf 122608700719172) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153058410315284664) (lf 1098969576328855590) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1499287) (lf 107214061338670) (lf 1499287) (lf 1499287)) (node (lf 16980074677) (lf 138546787287080) (lf 16980074677) (lf 16980074677)) (node (lf 1585337443484827680) (lf 828737105475076104) (lf 1585337443484827680) (lf 1585337443484827680)) (node (lf 1056881) (lf 891813886658396216) (lf 1056881) (lf 1056881))) (node (node (lf 1826971) (lf 927853686511222860) (lf 1826971) (lf 1826971)) (node (lf 13289160840) (lf 9150449851752004452406) (lf 13289160840) (lf 13289160840)) (node (lf 16175145189) (lf 990893079265738764) (lf 16175145189) (lf 16175145189)) (node (lf 3277107) (lf 108858899628102) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1089541) (lf 3309933) (lf 1089541) (lf 1089541)) (node (lf 131403384971407) (lf 7896125277042280857616) (lf 131403384971407) (lf 131403384971407)) (node (lf 63227623530515) (lf 134155384815628) (lf 63227623530515) (lf 63227623530515)) (node (lf 112434676543674628493180980) (lf 81369766690836) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 13892706443) (lf 107212853018652) (lf 13892706443) (lf 13892706443)) (node (lf 135802102669479) (lf 9150548916650155622428) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003542139091) (lf 7248412735) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846315707) (lf 1044928579018293290) (lf 16846315707) (lf 16846315707))) (node (node (lf 101165808402580) (lf 918841538447507508) (lf 101165808402580) (lf 101165808402580)) (node (lf 1581247) (lf 927837186387722286) (lf 1581247) (lf 1581247)) (node (lf 1925315) (lf 1044909887589253128) (lf 1925315) (lf 1925315)) (node (lf 3326211) (lf 1098979471933505592) (lf 3326211) (lf 3326211))) (node (node (lf 12953329821) (lf 1135020368882270286) (lf 12953329821) (lf 12953329821)) (node (lf 120410416439435) (lf 8855365002464456196160) (lf 120410416439435) (lf 120410416439435)) (node (lf 7315742797) (lf 108858899480588) (lf 7315742797) (lf 7315742797)) (node (lf 3522875) (lf 1044946171472969802) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2617319431) (lf 3449251) (lf 2617319431) (lf 2617319431)) (node (lf 11289668611578937106450) (lf 8855419019271705673744) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 64327403610195) (lf 1004411579695415334) (lf 64327403610195) (lf 64327403610195)) (node (lf 7986667575) (lf 1098959680724369428) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570453523) (lf 1116999920441557020) (lf 5570453523) (lf 5570453523)) (node (lf 35737953542185) (lf 864791188308672552) (lf 35737953542185) (lf 35737953542185)) (node (lf 6241869853) (lf 801715503818178568) (lf 6241869853) (lf 6241869853)) (node (lf 141304224719069) (lf 828760193340211250) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14698373275) (lf 927841589735833654) (lf 14698373275) (lf 14698373275)) (node (lf 581699) (lf 864790090139303988) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 765703198936973324) (lf 15638241477) (lf 15638241477)) (node (lf 3277077) (lf 909834882774548548) (lf 3277077) (lf 3277077))) (node (node (lf 10847144907794660253702) (lf 1135043458626453624) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 51132458688525) (lf 8855419052257054507084) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175194319) (lf 1044950569250865164) (lf 16175194319) (lf 16175194319)) (node (lf 3211591) (lf 1098993765584666706) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1188959098322862084) (lf 3506559) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 3825639475) (lf 6862999529118679597084) (lf 3825639475) (lf 3825639475)) (node (lf 64327672045589) (lf 1004410480989077554) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528306077753) (lf 882796792335859750) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10182981059645553156114) (lf 119859854393384) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 11584834533905444192282) (lf 927853678659469352) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 121510733389981) (lf 8117315064743311228936) (lf 121510733389981) (lf 121510733389981)) (node (lf 2056431) (lf 1098976173398556722) (lf 2056431) (lf 2056431))) (node (node (lf 270363) (lf 107214866645050) (lf 270363) (lf 270363)) (node (lf 1630279) (lf 9298086853637220974644) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 1044928579017981964) (lf 15503777959) (lf 15503777959)) (node (lf 3309861) (lf 1044942872669519940) (lf 3309861) (lf 3309861))) (node (node (lf 10920940896786378440712) (lf 1080943082922639376) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 14765629642) (lf 1135024762163740756) (lf 14765629642) (lf 14765629642)) (node (lf 13577380161132188991568) (lf 9002758786880050085908) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 3342675)))) (node (node (node (node (lf 1335429) (lf 3539297) (lf 1335429) (lf 1335429)) (node (lf 11142112669538808283150) (lf 9150404794865009737744) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 7583965263) (lf 122606686879756) (lf 7583965263) (lf 7583965263)) (node (lf 68727597867123) (lf 882786896194338836) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1946263557) (lf 927848735286345744) (lf 1946263557) (lf 1946263557)) (node (lf 16443154581) (lf 8043699236229295472668) (lf 16443154581) (lf 16443154581)) (node (lf 66526426882133) (lf 122608834773062) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056315) (lf 1098969576329019430) (lf 2056315) (lf 2056315))) (node (node (lf 12282159239) (lf 981891932828155950) (lf 12282159239) (lf 12282159239)) (node (lf 16980123805) (lf 1080983764853276712) (lf 16980123805) (lf 16980123805)) (node (lf 942187) (lf 891787500258377736) (lf 942187) (lf 942187)) (node (lf 17249050865) (lf 945857082321141816) (lf 17249050865) (lf 17249050865))) (node (node (lf 1564815) (lf 981896882039767116) (lf 1564815) (lf 1564815)) (node (lf 15570862216) (lf 8855355989767643299894) (lf 15570862216) (lf 15570862216)) (node (lf 1925227) (lf 891820483057057804) (lf 1925227) (lf 1925227)) (node (lf 3424567) (lf 111056580640842) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630585349) (lf 3457393) (lf 4630585349) (lf 4630585349)) (node (lf 16174669969) (lf 927820693713305616) (lf 16174669969) (lf 16174669969)) (node (lf 102158438020455122562727954) (lf 1004410478975811604) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104933028069) (lf 945837291514511380) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 7600842263877932630150) (lf 878300893853155356) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7010591510958326464662) (lf 864786790262095912) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 120410684874907) (lf 1004423677276291154) (lf 120410684874907) (lf 120410684874907)) (node (lf 9298289549712696230074) (lf 945849387484594218) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1269787) (lf 963877534721294388) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 7084369478396991160372) (lf 1581121) (lf 1581121)) (node (lf 8929278100447367282850) (lf 765693303332175884) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178761) (lf 1044936275868319800) (lf 3178761) (lf 3178761))) (node (node (lf 1400995) (lf 131954482479188) (lf 1400995) (lf 1400995)) (node (lf 8634004080183119200394) (lf 927853679062138956) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584194637) (lf 990902974870536204) (lf 7584194637) (lf 7584194637)) (node (lf 3440961) (lf 1044950569250865232) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10134560903) (lf 3187075) (lf 10134560903) (lf 10134560903)) (node (lf 102816619602099) (lf 9298239956233342550032) (lf 102816619602099) (lf 102816619602099)) (node (lf 51132995624981) (lf 122606687289382) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130775) (lf 8560054953404329705510) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161191059) (lf 100066497314856) (lf 14161191059) (lf 14161191059)) (node (lf 11511308769138242404404) (lf 1116992771199516712) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 68725718605853) (lf 990866690986311688) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153060609606975708) (lf 7748515314347014651954) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10477894764999764770828) (lf 981884785264377910) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1630403) (lf 9150449850652492824628) (lf 1630403) (lf 1630403)) (node (lf 7986815079) (lf 91265370996748) (lf 7986815079) (lf 7986815079)) (node (lf 3391773) (lf 9002920942854914785348) (lf 3391773) (lf 3391773))) (node (node (lf 1035927981531652258) (lf 7526974222785304559632) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 44535388872717) (lf 981897974504915022) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911055) (lf 127550328864780) (lf 16040911055) (lf 16040911055)) (node (lf 3162443) (lf 1098993765584830546) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1122439) (lf 878287698908119056) (lf 1122439) (lf 1122439)) (node (lf 7852171315) (lf 8043591149838238384156) (lf 7852171315) (lf 7852171315)) (node (lf 102762974726248130400632852) (lf 1004418177570586674) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 113643749955258445950943288) (lf 891803991590617126) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10537312403) (lf 138549404860456) (lf 10537312403) (lf 10537312403)) (node (lf 12550824107) (lf 1080976068271767592) (lf 12550824107) (lf 12550824107)) (node (lf 121510666272924) (lf 6789167505832317108232) (lf 121510666272924) (lf 121510666272924)) (node (lf 2023615) (lf 9002956961756329164850) (lf 2023615) (lf 2023615))) (node (node (lf 221199) (lf 1080971125435793466) (lf 221199) (lf 221199)) (node (lf 12027736550504384708614) (lf 1116991671688134708) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 66527500738601) (lf 891810587452260364) (lf 66527500738601) (lf 66527500738601)) (node (lf 3309863) (lf 9003002007648207601732) (lf 3309863) (lf 3309863))) (node (node (lf 7181131819) (lf 7527055287578597376016) (lf 7181131819) (lf 7181131819)) (node (lf 44535523139655) (lf 1117024657037197396) (lf 44535523139655) (lf 44535523139655)) (node (lf 1990771) (lf 6789203541226405904404) (lf 1990771) (lf 1990771)) (lf 3408215)))) (node (node (node (node (lf 1335431) (lf 3309923) (lf 1335431) (lf 1335431)) (node (lf 11745452199) (lf 7527136352371890192400) (lf 11745452199) (lf 11745452199)) (node (lf 5436448785) (lf 122608834625548) (lf 5436448785) (lf 5436448785)) (node (lf 68727597867061) (lf 8560172037099036901396) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3154255887) (lf 981891930814890000) (lf 3154255887) (lf 3154255887)) (node (lf 65424633258007) (lf 927827290783072284) (lf 65424633258007) (lf 65424633258007)) (node (lf 1794139) (lf 1004418179181199434) (lf 1794139) (lf 1794139)) (node (lf 8255332411) (lf 8560118005998136262698) (lf 8255332411) (lf 8255332411))) (node (node (lf 12416376981) (lf 1116999921649516590) (lf 12416376981) (lf 12416376981)) (node (lf 1135012671697354908) (lf 1135043453861691432) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 1990885) (lf 74774039101448) (lf 1990885) (lf 1990885)) (node (lf 17248952513) (lf 1098979471933440056) (lf 17248952513) (lf 17248952513))) (node (node (lf 2214830097) (lf 113260637093966) (lf 2214830097) (lf 2214830097)) (node (lf 99740291233316286277107722) (lf 918836584202731578) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7181262891) (lf 107758045659148) (lf 7181262891) (lf 7181262891)) (node (lf 3277113) (lf 1098989367538090058) (lf 3277113) (lf 3277113)))) (node (node (node (lf 172037) (lf 3178869) (lf 172037) (lf 172037)) (node (lf 16107552912) (lf 9298086833846011674640) (lf 16107552912) (lf 16107552912)) (node (lf 133605361344659) (lf 1004418175557320724) (lf 133605361344659) (lf 133605361344659)) (node (lf 9298276040563618513076) (lf 9002956945263654748180) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10035389073414974177288) (lf 878307490923020316) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 9076653868811560468630) (lf 864790088797028392) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8191345281055680184474) (lf 14966161496) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 14020102025499227619436) (lf 1098971775352111146) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10537361555) (lf 1116991674574110772) (lf 10537361555) (lf 10537361555)) (node (lf 11806492703664705568800) (lf 9297978767246163886132) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 860261) (lf 891794094777597964) (lf 860261) (lf 860261)) (node (lf 3326217) (lf 891820483728162884) (lf 3326217) (lf 3326217))) (node (node (lf 827433) (lf 1080981571400237142) (lf 827433) (lf 827433)) (node (lf 44535388921925) (lf 9298086866831360507980) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584211023) (lf 115454224498700) (lf 7584211023) (lf 7584211023)) (node (lf 3547567) (lf 134148203937872) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355835527) (lf 3416479) (lf 13355835527) (lf 13355835527)) (node (lf 102816619585683) (lf 864776894657396764) (lf 102816619585683) (lf 102816619585683)) (node (lf 51133264076869) (lf 122606687453222) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577781975) (lf 7231952430489609371686) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161240211) (lf 105564055535656) (lf 14161240211) (lf 14161240211)) (node (lf 136902151184567) (lf 1080966172666970152) (lf 136902151184567) (lf 136902151184567)) (node (lf 8389369933) (lf 7231790284410349322248) (lf 8389369933) (lf 8389369933)) (node (lf 1007727) (lf 891810588123512882) (lf 1007727) (lf 1007727))) (node (node (lf 10478164980977407000588) (lf 1135007172595253302) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11953940565911115702338) (lf 8855355988668131672116) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16040927463) (lf 801734195516096524) (lf 16040927463) (lf 16040927463)) (node (lf 3359007) (lf 1044942872669454404) (lf 3359007) (lf 3359007))) (node (node (lf 3825541159) (lf 8855139796094808195088) (lf 3825541159) (lf 3825541159)) (node (lf 59929625468997) (lf 8855401038958056620110) (lf 59929625468997) (lf 59929625468997)) (node (lf 1974385) (lf 120953527566348) (lf 1974385) (lf 1974385)) (node (lf 3342667) (lf 127550597431384) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2885787659) (lf 878297594512916496) (lf 2885787659) (lf 2885787659)) (node (lf 64325255864341) (lf 7084369465202851627036) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426915254343) (lf 1004411580903374904) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905775554745) (lf 91265371340838) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12147925125) (lf 878301994572759086) (lf 12147925125) (lf 12147925125)) (node (lf 16845856939) (lf 963883575726948392) (lf 16845856939) (lf 16845856939)) (node (lf 1827035) (lf 7305712368694143107080) (lf 1827035) (lf 1827035)) (node (lf 2105473) (lf 7453367412465659838520) (lf 2105473) (lf 2105473))) (node (node (lf 1319067) (lf 918841539252813888) (lf 1319067) (lf 1319067)) (node (lf 15503909063) (lf 8855419039062914973748) (lf 15503909063) (lf 15503909063)) (node (lf 13282160193960349040680) (lf 1044932977064558604) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3391789) (lf 909835983628353606) (lf 3391789) (lf 3391789))) (node (node (lf 129205167022219) (lf 6862999522521609830416) (lf 129205167022219) (lf 129205167022219)) (node (lf 12322920481182758551566) (lf 1004384089891045384) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7718199347) (lf 7748434233061047418900) (lf 7718199347) (lf 7718199347)) (lf 3277145))))) (node (node (node (node (node (lf 90119) (lf 3318163) (lf 90119) (lf 90119)) (node (lf 8633913991695749628042) (lf 7896017190651223769104) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 999912930287337614) (lf 122604673957896) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577880275) (lf 828743700665794580) (lf 16577880275) (lf 16577880275))) (node (node (lf 11476885643) (lf 837759150552727568) (lf 11476885643) (lf 11476885643)) (node (lf 134702591025331) (lf 7527109337371195686940) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804116164759) (lf 1004413780731969604) (lf 135804116164759) (lf 135804116164759)) (node (lf 141303956185273) (lf 945847188461338662) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5838921751) (lf 927837191689322542) (lf 5838921751) (lf 5838921751)) (node (lf 12953542813) (lf 119852807913512) (lf 12953542813) (lf 12953542813)) (node (lf 1585317652275527712) (lf 828737103596027912) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 8658034801) (lf 8560172056890246201400) (lf 8658034801) (lf 8658034801))) (node (node (lf 1269911) (lf 1080971125838446656) (lf 1269911) (lf 1269911)) (node (lf 15637995657) (lf 9298276004821570879540) (lf 15637995657) (lf 15637995657)) (node (lf 16175145191) (lf 101160438923276) (lf 16175145191) (lf 16175145191)) (node (lf 3506479) (lf 945864779305205830) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1335443) (lf 3342697) (lf 1335443) (lf 1335443)) (node (lf 16040452239) (lf 9298023783451228373008) (lf 16040452239) (lf 16040452239)) (node (lf 50033618231379) (lf 122610311200780) (lf 50033618231379) (lf 50033618231379)) (node (lf 112434676557187077582389300) (lf 8117459186528457113620) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 11745239183) (lf 1134996725959720976) (lf 11745239183) (lf 11745239183)) (node (lf 101717107957911) (lf 1080949679992766492) (lf 101717107957911) (lf 101717107957911)) (node (lf 12765696388745191374874) (lf 122609640030288) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 16980599003) (lf 891806191956049962) (lf 16980599003) (lf 16980599003))) (node (node (lf 12416458889) (lf 878304193998700596) (lf 12416458889) (lf 12416458889)) (node (lf 516155) (lf 864786791604420654) (lf 516155) (lf 516155)) (node (lf 1892547) (lf 74774039166984) (lf 1892547) (lf 1892547)) (node (lf 3285391) (lf 990893079266000952) (lf 3285391) (lf 3285391))) (node (node (lf 532513) (lf 1080977173353726030) (lf 532513) (lf 532513)) (node (lf 120410282221707) (lf 8855355995265201438784) (lf 120410282221707) (lf 120410282221707)) (node (lf 15772246187) (lf 909835981346619404) (lf 15772246187) (lf 15772246187)) (node (lf 3440955) (lf 1098989367538155594) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221666949) (lf 3277175) (lf 13221666949) (lf 13221666949)) (node (lf 32439284441139) (lf 1134986279256752144) (lf 32439284441139) (lf 32439284441139)) (node (lf 8929206034056095482002) (lf 1004400584578973734) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2023543) (lf 990873289130475540) (lf 2023543) (lf 2023543))) (node (node (lf 1204243) (lf 963877533110681628) (lf 1204243) (lf 1204243)) (node (lf 35737953558569) (lf 1080962874132037672) (lf 35737953558569) (lf 35737953558569)) (node (lf 6241869909) (lf 666607512983797768) (lf 6241869909) (lf 6241869909)) (node (lf 139105067245789) (lf 9003056036550084984874) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14698111123) (lf 864791194952532022) (lf 14698111123) (lf 14698111123)) (node (lf 17248559289) (lf 9297996781644673400884) (lf 17248559289) (lf 17248559289)) (node (lf 958565) (lf 1044916484389896204) (lf 958565) (lf 958565)) (node (lf 3490065) (lf 9002902928456405270596) (lf 3490065) (lf 3490065))) (node (node (lf 30239724216359) (lf 1135026965952036954) (lf 30239724216359) (lf 30239724216359)) (node (lf 59928551710789) (lf 1135019264605585484) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449731119) (lf 134148203872268) (lf 7449731119) (lf 7449731119)) (node (lf 3293509) (lf 134148204101712) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1122313) (lf 3359103) (lf 1122313) (lf 1122313)) (node (lf 8929061900174174208146) (lf 6641611578635998052380) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 64327403610133) (lf 122606955888682) (lf 64327403610133) (lf 64327403610133)) (node (lf 66528440295513) (lf 828753598149492774) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 46732801187861) (lf 13086916648) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711688377) (lf 1080969471201902632) (lf 16711688377) (lf 16711688377)) (node (lf 68725718556701) (lf 6789149491433807593480) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105567) (lf 97862441107506) (lf 2105567) (lf 2105567))) (node (node (lf 14832378013) (lf 918841538850160698) (lf 14832378013) (lf 14832378013)) (node (lf 15369609413) (lf 8043708256622689763380) (lf 15369609413) (lf 15369609413)) (node (lf 16040911015) (lf 93463857414156) (lf 16040911015) (lf 16040911015)) (node (lf 3178789) (lf 945863681135755332) (lf 3178789) (lf 3178789))) (node (node (lf 3825541129) (lf 918813493921382416) (lf 3825541129) (lf 3825541129)) (node (lf 120960038027460) (lf 981902372551442516) (lf 120960038027460) (lf 120960038027460)) (node (lf 13577312605488510992464) (lf 7231871355800711905300) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3539279) (lf 1099005860212736104) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1106053) (lf 3473761) (lf 1106053) (lf 1106053)) (node (lf 892941) (lf 9297969740255699828752) (lf 892941) (lf 892941)) (node (lf 5436465229) (lf 1099000913752653832) (lf 5436465229) (lf 5436465229)) (node (lf 16309182643) (lf 9002839851673342902292) (lf 16309182643) (lf 16309182643))) (node (node (lf 1946296333) (lf 918823943845543952) (lf 1946296333) (lf 1946296333)) (node (lf 12416622741) (lf 7600977378459460927516) (lf 12416622741) (lf 12416622741)) (node (lf 1108007568553853078) (lf 1099000917779185732) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1121531563521933496) (lf 8560280133385698639910) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1761431) (lf 963865988708352046) (lf 1761431) (lf 1761431)) (node (lf 16980074653) (lf 1080981565829988392) (lf 16980074653) (lf 16980074653)) (node (lf 843877) (lf 882780299661443080) (lf 843877) (lf 843877)) (node (lf 8657969217) (lf 8117459206319666413624) (lf 8657969217) (lf 8657969217))) (node (node (lf 1237135) (lf 112161125466188) (lf 1237135) (lf 1237135)) (node (lf 127556637982856) (lf 7600977392753112088630) (lf 127556637982856) (lf 127556637982856)) (node (lf 16712016101) (lf 1044936275599491084) (lf 16712016101) (lf 16712016101)) (node (lf 3309875) (lf 1098987168514900038) (lf 3309875) (lf 3309875)))) (node (node (node (lf 872488965) (lf 3285391) (lf 872488965) (lf 872488965)) (node (lf 8781505959233624260750) (lf 8855355968876922372112) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 63228026216531) (lf 1004393986301149204) (lf 63228026216531) (lf 63228026216531)) (node (lf 112434676557187076642734132) (lf 1044916484390387732) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 11745222791) (lf 783715955829489692) (lf 11745222791) (lf 11745222791)) (node (lf 100617327796375) (lf 8855419025868775440412) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733439131) (lf 14966161488) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846250203) (lf 93465736773674) (lf 16846250203) (lf 16846250203))) (node (node (lf 101165137297544) (lf 927840490224205876) (lf 101165137297544) (lf 101165137297544)) (node (lf 1564859) (lf 963865983540953134) (lf 1564859) (lf 1564859)) (node (lf 1925283) (lf 9003056017858387312648) (lf 1925283) (lf 1925283)) (node (lf 3350935) (lf 8560280143281303289912) (lf 3350935) (lf 3350935))) (node (node (lf 1319057) (lf 117660831105108) (lf 1319057) (lf 1319057)) (node (lf 129206509461643) (lf 9150512907644345892928) (lf 129206509461643) (lf 129206509461643)) (node (lf 7584194661) (lf 111056043720716) (lf 7584194661) (lf 7584194661)) (node (lf 3350935) (lf 1098989367538319434) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764803079) (lf 3473785) (lf 4764803079) (lf 4764803079)) (node (lf 11289920813158069854226) (lf 9150566924451595370512) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 48933972369429) (lf 1004413778718703654) (lf 48933972369429) (lf 48933972369429)) (node (lf 113038991888536552793096246) (lf 6789167522324991524902) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 10134659219) (lf 1135014318951071772) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023605) (lf 918834384642424872) (lf 66524816023605) (lf 66524816023605)) (node (lf 51133398294605) (lf 828737101985054728) (lf 51133398294605) (lf 51133398294605)) (node (lf 17249050869) (lf 7748461271151486107698) (lf 17249050869) (lf 17249050869))) (node (node (lf 8043618171440365453450) (lf 927848737836482614) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 614467) (lf 7896071253637961613364) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 801731996492808204) (lf 16443547845) (lf 16443547845)) (node (lf 3293461) (lf 8117477227315245695044) (lf 3293461) (lf 3293461))) (node (node (lf 10847144912192706764806) (lf 702640709391581200) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 59928551710733) (lf 9298140910026889052236) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175194287) (lf 115455969345548) (lf 16175194287) (lf 16175194287)) (node (lf 3227975) (lf 990907373990936658) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9740061023700435124228) (lf 3539327) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 31339638579221) (lf 7527082315773431414812) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135043605) (lf 1004411580500721714) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528305946681) (lf 8560172046994641551398) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10182981059645083369476) (lf 131952334995496) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11585104751532957909034) (lf 112155823800360) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 139103053766813) (lf 8560036922513145774088) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056415) (lf 945853784188928050) (lf 2056415) (lf 2056415))) (node (node (lf 270359) (lf 963872585778118714) (lf 270359) (lf 270359)) (node (lf 47834057990151) (lf 963869282075836468) (lf 47834057990151) (lf 47834057990151)) (node (lf 9076870068535266164902) (lf 1098971775351734284) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326245) (lf 107759388000324) (lf 3326245) (lf 3326245))) (node (node (lf 1400875) (lf 1116971880478474256) (lf 1400875) (lf 1400875)) (node (lf 120960038027460) (lf 1080983764853276756) (lf 120960038027460) (lf 120960038027460)) (node (lf 16175194345) (lf 7231889370199221420052) (lf 16175194345) (lf 16175194345)) (lf 3391829)))) (node (node (node (node (lf 1597573) (lf 3162467) (lf 1597573) (lf 1597573)) (node (lf 11142328850567594852390) (lf 9297978747454954586128) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 5436465169) (lf 122606955347980) (lf 5436465169) (lf 5436465169)) (node (lf 66528306159701) (lf 7748515297854340235284) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 5167620109) (lf 89619862028304) (lf 5167620109) (lf 5167620109)) (node (lf 1098979476296319124) (lf 8855355975473992138780) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8120901719) (lf 122608834936902) (lf 8120901719) (lf 8120901719)) (node (lf 8389615707) (lf 6789203553321033809962) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429642887) (lf 1080959579020197934) (lf 14429642887) (lf 14429642887)) (node (lf 16980025501) (lf 1117012562409111592) (lf 16980025501) (lf 16980025501)) (node (lf 13060808272824844976194) (lf 909801898767892488) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 17249050817) (lf 101160975990840) (lf 17249050817) (lf 17249050817))) (node (node (lf 1826959) (lf 1080976073842098252) (lf 1826959) (lf 1826959)) (node (lf 1663051) (lf 9150503894947532996662) (lf 1663051) (lf 1663051)) (node (lf 7315742795) (lf 909834881834975244) (lf 7315742795) (lf 7315742795)) (node (lf 3506487) (lf 990902974870585418) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1409392645) (lf 3482023) (lf 1409392645) (lf 1409392645)) (node (lf 16174817425) (lf 7896134284241535614992) (lf 16174817425) (lf 16174817425)) (node (lf 133605361377491) (lf 1004411578487455764) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104933028021) (lf 8117513229723985657876) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1187857) (lf 819744752848519196) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925158) (lf 95663149137960) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003407855771) (lf 122609640243282) (lf 138003407855771) (lf 138003407855771)) (node (lf 2072701) (lf 990885382684606506) (lf 2072701) (lf 2072701))) (node (node (lf 3959660571) (lf 981883685752750132) (lf 3959660571) (lf 3959660571)) (node (lf 1441187619047669792) (lf 819754093865517108) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 7315726437) (lf 801722100888010764) (lf 7315726437) (lf 7315726437)) (node (lf 3211529) (lf 9003056044246666379320) (lf 3211529) (lf 3211529))) (node (node (lf 1466531) (lf 136352529055828) (lf 1466531) (lf 1466531)) (node (lf 8634058123378647646346) (lf 7896134317226884448332) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8389501005) (lf 1044946171204288524) (lf 8389501005) (lf 8389501005)) (node (lf 3473729) (lf 120952453791824) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11208302727) (lf 3219847) (lf 11208302727) (lf 11208302727)) (node (lf 100617462112403) (lf 9298275985030361579536) (lf 100617462112403) (lf 100617462112403)) (node (lf 64327135158341) (lf 1004423674323501094) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130743) (lf 765703203366191142) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013723795) (lf 107214597963816) (lf 12013723795) (lf 12013723795)) (node (lf 11511308769138242388008) (lf 1135007169977434152) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 6241820749) (lf 1044909887320064008) (lf 6241820749) (lf 6241820749)) (node (lf 1056891) (lf 882803389405626418) (lf 1056891) (lf 1056891))) (node (node (lf 85837127537679366701088780) (lf 981891933365026870) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1663171) (lf 7600977391653600460852) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 1044926379994693644) (lf 7047274567) (lf 7047274567)) (node (lf 3473693) (lf 945863679390908484) (lf 3473693) (lf 3473693))) (node (node (lf 1035923583015338118) (lf 7600761199080276983824) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59929625501773) (lf 1080977167783460942) (lf 59929625501773) (lf 59929625501773)) (node (lf 16040911023) (lf 7248478220) (lf 16040911023) (lf 16040911023)) (node (lf 3195211) (lf 1044956066809086040) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1122437) (lf 89619861667856) (lf 1122437) (lf 1122437)) (node (lf 64324987412501) (lf 8855247889082935050268) (lf 64324987412501) (lf 64324987412501)) (node (lf 1761367) (lf 122607492595762) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445950812216) (lf 891803992932794406) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12147925139) (lf 138551552344104) (lf 12147925139) (lf 12147925139)) (node (lf 12550824091) (lf 1117004865827602472) (lf 12550824091) (lf 12550824091)) (node (lf 138553297944732) (lf 765686708812726280) (lf 138553297944732) (lf 138553297944732)) (node (lf 1958111) (lf 97863783350322) (lf 1958111) (lf 1958111))) (node (node (lf 188431) (lf 1116994973108994106) (lf 188431) (lf 188431)) (node (lf 14430101703) (lf 1135006070466052148) (lf 14430101703) (lf 14430101703)) (node (lf 66528037642281) (lf 97861903990796) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375401) (lf 1044942872938086468) (lf 3375401) (lf 3375401))) (node (node (lf 102816082649227) (lf 7600842263873569800208) (lf 102816082649227) (lf 102816082649227)) (node (lf 61028197556295) (lf 1135039055815114836) (lf 61028197556295) (lf 61028197556295)) (node (lf 7852679251) (lf 7231925398996240449556) (lf 7852679251) (lf 7852679251)) (lf 3424599)))) (node (node (node (node (lf 1597575) (lf 3178857) (lf 1597575) (lf 1597575)) (node (lf 11745452175) (lf 7600923328666862616592) (lf 11745452175) (lf 11745452175)) (node (lf 62127843418129) (lf 122609103093772) (lf 62127843418129) (lf 62127843418129)) (node (lf 66528306045013) (lf 882786898073387028) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 5301739535) (lf 1080953530431176720) (lf 5301739535) (lf 5301739535)) (node (lf 93696104730989123407855654) (lf 8043708243428550230044) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 51133398278219) (lf 122609103208522) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255266907) (lf 828755797172748330) (lf 8255266907) (lf 8255266907))) (node (node (lf 12416376969) (lf 1135002774548742190) (lf 12416376969) (lf 12416376969)) (node (lf 138551351525532) (lf 7527082325669036064814) (lf 138551351525532) (lf 138551351525532)) (node (lf 1876163) (lf 1098953083654373384) (lf 1876163) (lf 1876163)) (node (lf 3162371) (lf 945857082723811384) (lf 3162371) (lf 3162371))) (node (node (lf 4362346525) (lf 113262784577614) (lf 4362346525) (lf 4362346525)) (node (lf 120410416455883) (lf 981886979388637242) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943819) (lf 990899676335603724) (lf 16040943819) (lf 16040943819)) (node (lf 3309881) (lf 8117513259410799607882) (lf 3309881) (lf 3309881)))) (node (node (node (lf 4630683653) (lf 3277173) (lf 4630683653) (lf 4630683653)) (node (lf 131954281660560) (lf 963849490866536464) (lf 131954281660560) (lf 131954281660560)) (node (lf 1089990970954113218) (lf 122605479329812) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1135043461982863540) (lf 990873288056700948) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 10035389081661512728588) (lf 918823944650850332) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1515577) (lf 918833285130780712) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675162) (lf 134155384815704) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14020102025499227619420) (lf 8560280135584721895466) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10537361547) (lf 1116999922052169780) (lf 10537361547) (lf 10537361547)) (node (lf 1581241) (lf 7084387492795500675124) (lf 1581241) (lf 1581241)) (node (lf 7852630117) (lf 81369229328396) (lf 7852630117) (lf 7852630117)) (node (lf 3326221) (lf 7748524331441874059332) (lf 3326221) (lf 3326221))) (node (node (lf 434181) (lf 1117010368419266646) (lf 434181) (lf 434181)) (node (lf 51132727140427) (lf 963882476215369804) (lf 51132727140427) (lf 51132727140427)) (node (lf 7584210991) (lf 5906235404) (lf 7584210991) (lf 7584210991)) (node (lf 3178821) (lf 120953527566416) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208417415) (lf 3441021) (lf 11208417415) (lf 11208417415)) (node (lf 133603213598867) (lf 918820090991149084) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327672078421) (lf 1099000915765919782) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577781943) (lf 828753596270444582) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161436819) (lf 107215269134376) (lf 14161436819) (lf 14161436819)) (node (lf 16711622839) (lf 1116994970222805032) (lf 16711622839) (lf 16711622839)) (node (lf 6241755165) (lf 666607517547266056) (lf 6241755165) (lf 6241755165)) (node (lf 14093889000144529899582) (lf 7748524321546269409330) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 10478164982626875768844) (lf 1135014320695902262) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 11953868503918561476612) (lf 9150503893848021368884) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16577798375) (lf 828755793682972684) (lf 16577798375) (lf 16577798375)) (node (lf 3408159) (lf 107759387934788) (lf 3408159) (lf 3408159))) (node (node (lf 2751782921) (lf 9297861653864642740240) (lf 2751782921) (lf 2751782921)) (node (lf 51132458639373) (lf 9150548944137946316878) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129856946281) (lf 1098999263142838284) (lf 62129856946281) (lf 62129856946281)) (node (lf 3359055) (lf 1099005860212703320) (lf 3359055) (lf 3359055)))) (node (node (node (lf 5033271307) (lf 810737552788455440) (lf 5033271307) (lf 5033271307)) (node (lf 7852171285) (lf 7527091322972686172188) (lf 7852171285) (lf 7852171285)) (node (lf 12618104419557713788998) (lf 122607895248952) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 136905775456441) (lf 990883183661285414) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 810733704834072708) (lf 837765199141748782) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16845856923) (lf 1080977167783411752) (lf 16845856923) (lf 16845856923)) (node (lf 1827031) (lf 801715505831755784) (lf 1827031) (lf 1827031)) (node (lf 8658067577) (lf 882806687403638840) (lf 8658067577) (lf 8658067577))) (node (node (lf 1319063) (lf 927848738507571264) (lf 1319063) (lf 1319063)) (node (lf 14430036103) (lf 9150566944242804670516) (lf 14430036103) (lf 14430036103)) (node (lf 13282196222757368004648) (lf 1098976173398310924) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3457325) (lf 108857557385286) (lf 3457325) (lf 3457325))) (node (node (lf 837765199679471754) (lf 7084360451406527102992) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12322920481182758518798) (lf 1004393985495842824) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16577896691) (lf 801722103438393364) (lf 16577896691) (lf 16577896691)) (lf 3359067))))))
set_option maxRecDepth 524288 in
private def p30917 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x409627f9024a08706dc8215031866240c280ec1b3203944ce023900896770404086810f16762dec32682a283af15b40eb475f8ebe05ea898cde71bda3a342328e70a25f05840cc512d807e0d8a854d0a906c544ae06590e88e9f201c3a780eea253152c2c985250c79449e08790e502551fe640987f88f2b21343ca511fa23e18aa892c1250729448e315912186c6447e3e38840a23b0324874511b843e020c1015119a15e210288bc56b0ac61a2a88ac05700c60e42293c0630ada0e02057c0af015600aa1b1c34b06c5007e293801f20cd444e1988657021a0ae2888c7110a1141ee20d907a9cdb43fc2f94deb9bd6113423384631c2d37ae6f5845b08ae38626f5ce3508de3d8a221c3590885379e6f38e6d08de37aa6f3c46708c6379a887c4db21c5443608790e6a217067c09b8158a2131c2488284270ffe2004434885d10121fd4852816f0901441e0d0881502b21d6e3de875aa1c7069c871510582761a84881c427094d440603c81af025143fe2e585c90a6943f6198810d056943ee0d084db21f31c24852867321ef2034425c84d109543d60d084db0a1143ce2b18592a1e3087410050ef9c423dc42278f68a1db39247ba84591fa143ae37186eb0da943a61a5803f01de42a41b144438c1e110a873c4ff0cba0df424750e589fe3ff486b865d091d110e06f8442a1c71c4428490510e65438609c84270949437e1ab85a70a6943760be818702510dae1f2836aa1b7035422250d9a1a6435e02b81d8a1ab13f427f843ea1a715ac2b386faa1a306a409450cf86b2035422150478e2a411a866c3590885432e2ab804f0afe01c4864c8250e77201c39d50c7835e04c2862c10d05753d1e7a38f5507ea3d82861c1b30ac60752807c09d065216fc386842120b217ac3c0d00f0f01430604e821aa17f169c04582049b6b175c2e98534893711e424d435f86960d7a1e2cdb5078a367c1e38ddc878b36d485f83c51b4542fe1e58db59b7236d41ee8d96a17b1bac3708690a177043c24650b9865e18043028302a16f0f341e48f72a16b05f40c3812aa16715041b247c7900e1f1a858c17d030e04c2857c8070e9d42b62f885ef0df542ae369863ea1531f243a8c7af0ea13ff62b68ffca14f039c0ac50a589321422851c5bf0656027410c483390b62174419433b864a069c19d50a18b7e16cc2f4509f8e0a0ce284ec70d0842142a84dc34b07a615041b0509981de093c3a5c7890e95425e83487130df542561aa850109fe0e02849c67f0d0e1bea848c46701dd1e2642a8788a11f06bc846c0a90189422e2a385431ef504ce0998f5f0a8a3f1a099c53f0a823d82097c12f02fe04ca844c0df088d0a8619482a0a10f00d41b0806d210b1cdc3e0433d864a0cf2841c35500ba02cc1c041d78366018c11281d6a1030a947fe507f9eb20f747db507d9eb20f846df507b8842105451450798f6241de4348780a0eb060c0ca80c4a0e7142c0ab907190161d5642e8754a0df06c4836c10f0261413e325904ea0d7403c3ef50698d4a1a8c29a50678366075a7fec1b31ff941967cd8f5f20ba3d227cdcf9b07920f1c6e24f9b9f360f846d750638a961a142c9506182ea02fa82fc139095141761e783c71b31416e2df85eaa0b316fc0e3821a881314040598408a0af415c7af83df1b89415e1ee83e31b313d6e6e08fbf07c23d6a82ac1a7067a414e28590518f7220464098810867b069c19e504f8652071c2df821b02ee0a8a826c10d03620b6c098504b8d4204ec1785049865e1ac4823c5c90df5411627e832f0d661bea821c60f01be0992820c5ff0a6a194c32040f184ee11bc06480f0a07f14f40e1503d8ab601441ba503b835e031281cc7690e6f215c39b4693809e01c2347c6930dc61a3a81bc7150da940d635c846d0c5940ce0d4812c90572114415502f8bba08f2795d02f1e551c9e393883f0c5940c6330811905711f563ea88550f7d40be1078d8aa05b048408d8198a057151401f846f06c940a630686b304cd409e22d80cb01e14096330811909191d363b5882f0e99408e33d86810df5408633c879310d2212280fc6a7097d405e1ab9016a03b158c155805f03b1406e0919019823a066280bc5a701160ed2067c0d1019e0662204c5d90811405628085d908193fce0db828d1fe5404e2808408a0231dd43e8c8070fa1403e4348830a01b21543ea47cb86a60daa390c7210f9540261a99008a017008407f48218f9a1f5a3d0c10f03311cbe39787a0800b0014000855706e51c9639288208f1b1c9c3c647cd8e4a1f323b9c8570ee540262a7836a8fb7034c07f472b8e561f6a3b8c8550ee1401e06a80fea00b030c801c80f0e8b20dc3a241178226045c0154115822a04440155001821604240154fff8d4e050c25f4ffd80c607627fdc4fd073e10220bcc17902ea1a6417986c11ff31e8c43488588e670c9419d47318b7e106c386809d034a142c404880f0e661cc43ff8745106a12a405f83cf0bd12e3614280d304c9191604780ba8c7f191428e863e959b2b3416782c1059a2b52566cacd171a0b0c5744acd858a0b445664ff7948a125c51f4ff59fea112422e8f009feb3c0c2288f1e9fe7034c30282649fe306a408681309dfb3fc478983e11df93fc61e783c91e113fbe21389929fdb016c02f81989fd7112c22e8e369fd300cc01e8039198d) (ReplayFast.packedGroup 6 0x1c0c270850b1016203c3aa8745011e4186830815aa34f173c2f951a58ac6419a8d1c2371705467e3828732a333050c2605197831203128cac13909aa45fe34b84a897072e0c8cc9195062a0c3c5aa870f034e1ccc3d8907704862e0c5a2917f035646028cacb8314f2465c5aa819f232a458c829519b873e13028cbca79170646641848b45026e465c8cd8a0d011e458c8b95175873e45d28b9c1a122e5466e5648b8323320c245a2916303421c3409b850b101620443aa815b041e08243c387ab10720bcc36e82310bca2c8c0f08216a3332e1c8cc919b16aa069c8cf91a1a142414a8cfcb83084210545068b6b035601e4846519b97062e1c8cc8307168a16cc8cd8857164608c450690a122b946761cf8408a30b0db41c6515d8e02461484e48578d32215c2df81f1106241dc3d1915d0431466e2d98701084228341188b230b7e07c485081798d321b040bc885920ee08628cccb83170e1c0453c919709c2068428585b32309465e5c19195884210548c9ca0d231a2daa8c8c39f231f053435984c0a31b01e4847518b86ee101a2f6c37708161bc424745e78bda1b642f351898342142a8c3c19f230d4616405880f105e20d48c251878e1e1cca8c2c6c10dba17a28c1c3330a02102437d83a10bfe14d28c0c079018945fe04d80a7164616fc8bec1f1043145ee3a387b8a2f3414c26b8b74a2ef1c443995175881208f28b9d09d22e341c40ad516d80f206bc0d084eb16fe2dd409c916d170608dc5aa87110e66438c3dc84930eb22dec0ac810f22df038c095516d882a42345b550538e22414c399516b825e04341745169813e0ff28b3c8350bd5459609b815aa2c7136c5ba516182b641c4285515fa2ae14328aec17505e5440e09c86972205456e2de85eaa2b3142c8abc811107145563ef8740a2a70cfc19151518ac6435a8a7c0c10e9217aa8a6c0c322971d143ab51498d2e129a419c8330d81451e3fb8480a28b063c09851438d824506417880aa27f427489ed0030181449e1b087c70ec544261f883eb073e13da87dd0e516f543e640c8808a1e31cb44045005834a107404990050a1501560298055033143be3948762a1cb124c5ba50d98842401484e50c58342023c0af87570eaa1d144058645213a02745c18233164520ee05f85e90e931d2441d50c18b9a102a85bc08f0c8a05d40ad50b38a8a448a852c83f0a2d428626c8b74a13f17342f9509186ee123a82fc69720bd421e04f80c0a0e71c0c2708508a0bb037c3078266a0af003c00d80fe8e63132439850558366449a827c6492211411e24c90f8a06b0cc48624f5b83664362437c1a120e521b61a5908690d70b2c8274869893243ea433c1b321c921766f590ee806300c4848485b8e12429242bc7012141215629f9034909b0c9482a4847a0ae3d6a322c19d0c8921161e790b68d4b1a948234837836643c21b5c35706d5204e19590c0900f0c9484f4805869642ca3dec3c120b903c601f80f084330cac10c4371869a0dc21bac34d06e90a8e19482a284370cac10d4215865608521cdc34f07350a7e194829e85df0c9c17742178656085a19cc32506710cde192833686c30d2c1b0435d86960d721b2c34b06c910ce1a8843286e70d341b9475d8f7a1d723ddc7bd0f751eb63de87ac8f331ef43cc477b8f7a1dea3a4c7bd0e9105ee409817a8fe7204c3f9475990261d623d7c81310091d1e4098746801b1ebc006476f8f5e1dba39fc7af0e7d1cf63d7873c8e53201c3944835906e20d23f2c8370fc91dfe41b877e8ef320dc3bc47f1909a1fc23fbc84d0fed20be42e885a9003217440047ef90ba1fba3d2c85d0f491df642e877c903321a440c472d90d21cb23ffc8690ffd1f7e43487de8f4721a43d1479390d21e4a327c82f0c9d20fe417883e8ffb20bc3fe479d905e1e723ecc8450fb11e6e42b879a8ecb21543b2471f90aa1c7a3f5c8550fd51b7e43586de903b21bc36f481b90da1b7a40cc8670dbd193e423864e8a2f206c28b48179032145a3b2c8170a2d1d8e40e851682f71d8c0bd47618ec205ea3aec76502f51cb63ae817a801b1cb400647298e520032391c72300191c7e38f800ca2770fc41db5139808e1f2a176c32705d90bc619382f085e70c9c179439d869e0e7221ac35108693fae2328feaa23706d488d5111834e444280fc4fd203d435e0d990d6a17713fc85d50df836a437a86dc35921b542062b69080a13b069484e51378e220cf2844c60f211140ae1a5902aa05306dc814504b864e412a81ec34d20793ffe2778ffe845f0ccc117440d8a0210320ffc1b503fd080e0da8202840306d410044bb89fa12ea1dcc35707710ece1ab83b287630d5c1d84b8d836e2e32203c501080d101628084048817140420542b786620ada15dc33105750af619882bc887f0d6421f4303865e0c0a0ecc1b303b107560d981d483b706cc0ed4205836a0812130c1b704c109960db8264888f0d64223444186b211020e9c1b303a5124627f8490891f13fc247448d89fe123215ac33105690ae619882b884d306dc1344263836e098a133c1b704cd081e0da820687030d541c043b586ae0ed21dbc357076d11161ac8444891313fc244448b89fe122a89ac5cd1ff5130e27e84c2897f13f425f44bd89fa12f2260c4fd0981149e1aa8526a2270b7c88950d586b2435285fc1b5217d)) (q (ReplayFast.packedGroup 6 0x15dc8ad52338b66450a918c119092148be34b9142a45b192433b4fa9878a21147a783e11f5148ae06e80d9033148a6591810d051204b2913c4dd09be135c5555225883a103c51d5223865e05040cc51c9816217348e4522197b2105c522521f882e2eba90ec70d0b661a5c26586c0a437486c529841717c5486e2108415147548662ec80b3081547ce08391f2a42f02e47fb47a58f4a1eca8eed1dd06c1485683c8218a2ef069c8bb52138f460bca729c4eb1ca548463028640a41f04e426990a68f071a843c1520d826e1a8426682f323ca056a418c819106141860ce87470eb2418285bc19d08421c3426d90b6a417027c0ce84172385400e80180bea3671c340d291b28ec31d8405f514da29a0552903d207028e0982903d043240e098a904c5a50409481e30684bea0531bac81482b8a40b0ff4901c7e5101d480615a865b04cd47fe123904aa3fb034c13051fb8232123a8fcc10f091d47de26c915ca3eb14248a0d1410d7d05e60f88178a2871c0c8a150a386b20d5c25e478383e2428c3c182f2a3e7193415051f1874e052c26051e9873e47a28f7c701033a16cc047883aa3db051c0cc51eba2aa03028f4c6e10dca479e260818920251916322815aa3cb1d643d547838f4a1e0a3adc1370d321d6c0ad515d8b6610848ae51e3821e42428f0c139094d477e0c484c0a3bb15fc8edc7250f81476602180550055475e1bb8404a3ab4504284519b8d4e466a8e9c37b080d47467fe8392a39f043409651cd8a3614ac32051cb8fee20328e4c37b0815471e68d81e119d147162a58640a38702fc3a2880f2189470680190e4a37f200440551bda2f644da8ddc73302b646e63ac87b8a36f027c05f51b59ace0d8a8d9c5bd013e20ea8d7c8110a1504f609e813f005546b62da85e8a347180c86751a183320abc11747618e8a1d823f0c8010fc120c641885e8a327153c320518386da0ffa8b1c5bf013a202440790770e8a20d48519163017d1cc609d86a10e6142de85b909ca2f3196437d51738732171c1fe516d8c121bea8b4c5c70431458e10685e8a29715fc897c7250ed143ee3dc88110a19439604e80bea18b1384381850aa16f203c41a8745101241dc04e85bf20b6204c0f280c0a14304dc34c82f28f4313fc3d050538e661b0475fc82f0f653ab607c8eac9d5f07c41794e538d4e050c8cd4e51834e414a6b4d15f0bd1359e3b787c899f3400c2864b838d420e642544b7589c22d525b5c19f09c22cea5afc6b309852d560d08421011e42748b9880f02ea1d1405f4b458c9a041c2414b3b8842414a591c10d05712b262de916884bf1ab40a2825f060528363ff8752927b1d543af475b8d8219163ad8864842b2b245c1864516be085418a830f09e22d5419281a722ee1ed43dc87950e8e24f45918a0d04720ccc5a280c3017e019c0f381df0136027c59d8b6b03521404897812a968b083c10483ed217e3aba591cb45046a2c8c8d781f114f33abc49fc20f1acd24f653c84f10e2a24fc49e850316ea2d1411a8b23235e07c45bd4b8782761a841794b7b9ad2083c75d4a7996aa069c2788715127e24f48298a7916eb283411c84170b9e2dac2f9858d0b0e41a48c186d494f32d1411a8b23235e07c46b5820f1d81085653c916316ea29e40d08b8320a62d5411b821514192dd653c8b75141a458c5c18b5f082e2dac0d0821516aa45dc3dc87470eb233e485b421583422e0c3228ac9061208cc5a28b23011e04dc04e81f102b61d4c3ab90770e8a08540ef80ba96eb29e48b18a7903422e0c11b8b5522ee1ec483b823516462dd48c68b6b0142171c10c820b041237725bacb5f22da19125afcb830c8a2d7c5ba8315061e2d540d39179034e45dc3d9877d168a10742078a0d16d608d42e680a908162c8c1bb81f116f62e1c1eb83d904212e1e87290e296eb2d7c3228b8314f2068426f8b7520a62d54184823704662d145068b23012e04dc04e8b7f82b6452c05f4b7596be29e426f8b83083a103c5068b6b046e1734054840b16aa0ddc87d90e28c8b2e1c3228b55034e46845c390a11ca2283420b8b6b1ca62d7c3228b55034e45dc3d9882f0f721ebc5c3870321c62dd4204823896eb0e5c1cf8b7f0d2e128c35f844d16e939467298b5f1ca2191418d814100f206ac062818f0146029474c816b07e224fc49e83691d5b03d40154e9982d204aa729c41d081e464a728c645064533e603380b902b6057c09c80e316fe44d467bc181031e04aa322cb8717062b243228cf9060e2d1434c833f046e08cc5068b23034a07c48d58b5f1ca646bc74c81e903ce07747568cf71ca23a6e2b191b09ca713148624cf98c8a2e1c5c18a79046e46a4506464597062e1c8d18a0d067e08cc322830721422c8c5a281f1083a2d7c0d28ac9218a46b48d78e9b19f207a40ee8ebf1ca6161c8d8c05720cd46be85f83eca35b02e40f38d8ca18b1a6438184ed16fe2dd409d82f30f561e8c40887af10b21424253844d0d7d19165c191a3141a29e40478b8709c208cc591809d06820cfc20b8b6b083a2d7c0d291ad00ce1914862874301c61d540ad813916fe44d40c7812ca35b2e0c8d18a0d14f2023c5c384e104662c8c1958341067e2b248d690c501c604ba8d6cb8714f213840d281e703be04bc09880e31676057c3ac8796a3571c0c26e85b72287450c28551a9834a) (ReplayFast.packedGroup 6 0x403403f839b0f921cfc1ad84fd18760fac04c84f8888f30dc2238c35070a2ff461486f7032e1b9c0c284fd1876031462185f30172178c5264447985201fc29d803b07920d843df900d179a0e721e6c185031a0f342238c4102d6301a605c4ff0a0215642ab8c2f0a4e30da603cc4518521b9c3798c3f0d1219ac22f8c0b099a2aa25e6c5971885111e1e68bcd1956111c96286e70de613f43448c07210a127c2248bf0a10b140c6534cc198120e146494c0789fa32fc65984531981111e5e683cd088e32ac96284ff09fa301c65f8cb908924bea603cc290cd632cc2298c0699f319ac64f4caba5fa327a04cc151082e0262645c417013e069467c80c0990f13fc28085590aae312e62585271909111e5e683cd18521b9c3798689088e321c6478c8b0cd6117c605849f18ff4b146444c0b89fa2fc2223c6f3079a1b9c3448bcd185214ec01d908923021efc3908cab088e19b43358c7f252a049460581e5009a421405c8ca8a52b30a49828c9f024a302c94a83f519514c1627f850118aa149c64a4cab985232fc01d853b2112460465287c90e7a1bcc3738689088e19c46419305195614949838125181e07ac349530789fe14049468c98a60b32fc27f84fd19724bee24f92c7892e2f9a844c46908ba32fa661c4ff0a02317c2938c98888f111c6528cbf08ba4b1427e8cb91983127c5f84cab89fe13f49634447807614ec27e846923021f1441f844717e2132c26686250c5e2fe455485f50bf217dc135830f18ea32860698266888f11a429d84ff09fa0d6484480d5088e17d4312862b0d7209d463c4bcd99420fb49628cb518521bdc37384ff09fa33041e78cab0be6178c5e68bc9084e2f0a1e6d2fb19860f3497fc20f19810f3697f92c10dde0fa498083cd2607083c65b43cd88a20f32980c20f19194bfe1078ca299870fb48994c07893e065c0c284fd0a022f54603850307ea105c64a8cc31481301e27e84ff17ce30a42808ca908f23244293838518a2301c0f28b06a5fb32842818c9aa5f74b040c2818d09fa310461c816b187a127c97d8aa5089230fa97dcc3918824b0461e86ef09b60fb41e652f98c0a034c1468266a5ef01442ad8372a5eb13fc27e844121aa006c2929094a5e71f6494852f1a1ee19e2977c05921294bb63df835c99870e140624c299986083c61447278e4e1f12975c4ff09fa14041d983b100424ba62958446a5cf13f455584cd17e54b9627e850125c7022c2d383b8a5c3181413352df87ca4b6296ec6d309ed4b6e35b84f6a5b313f428083b30762004428d87caa5af1b6428552d585ea0c6a969c4ff09fa4aea925c2f5063146061ef8364a2d3077c9254a49814245a251bc4ff0a0228dc5ee9181082e2922968c1a12596142a90ac0a10b8e4852967c6f70dce17ca8c0c197030a46028b3d16706714b363868421213a4b2e8ab85ea946f065c27f81850a0210542109181146d459e8b387b6900f069c38886970996201c75f86bea593112c9628c22a58f035422352c589fe13f495f52c388ae308a960c60321a94afe06a8440a57b308c60c92bb86b2422295cc27f03854ade60e852718291b1638186c4a56b01e412152b395564ac62658aa4a0a71c1434b9052a55f136430d885b255b43dc33b52ab8e321a423a5c0c90bf209dc077874b04a1476e8ed857c83c719c40f1857ea32f05f48cb526d8a7249b20e6c05103994aa62b1929299f7082467d52a78a560812952c7190d124a8e37885f2879b109426283cca5431a9c25d43cd8976127c1e68bc0a53f0c34102529d8b4e0eda94dc21d20cd4a660a184c2a52f00240384dfb84ea37ea948c07f0b2e4a4294ac557009e0dca949c2a503b14a461e7839aa51f043c24552318cc248c2946c38100b20e52908c28d24214a2e3b9876883970a4431f41c98392072c8775289833e46ea943c7bb10a54a163858338908318b43a78840a507146c295863aa5031f243a880eea4bb0ccc196824098271be43748c1324b949fe2f1857ca19343242be482190420e6a93ec603219949c693881c2a4f7180c29a5085806a0d8c842806ea4f31f443b1511d88de4472939c66d042946d6295863c98b746d40e1485598b62152897d12f0af9304e9398c12a4ef16741cd514b8a7a452c81f52758a8e09d40e1527386620ccc86152718eda1f1c1b051b9a3720562937c54d227149b633584670c554976199832d24b9189e3b5883f0c4d49ae301863aa4d300f4077511981be183c13450998bf2032484c82cb01de446431552678c0a098a932c66b0429498e2ab804f06e91d3601e80ef0e9a070a930c62b18b720fc3b54c1398b6083c609525f8bf218aa92ec5f30475496e30190daa4b30cc4199925780ae074a92ac3270d322062160c1070c9a091c16082a1100e1e4c3d85253887612428b6c60d22d91b0634c86c09c0f381c13f8f1ca4a3043c095524f810a0faa902c1a5013e4814286524d80e240e681c81c2a497013401a8071210a0d7a924c14d0d6612fa8fac70323e9491e05180a5005545ee8bd8338a48b197c15e52438e06132c2854f9789920e642078f96a36f069420b91b6a483193408382a2a47f07c4850523d89c2056a91dc54906c548e60d08139099a45c68b88508a41b068490652338d3206842709232a46f48dc79a866f1fcd48de33586711e7148d612b8b22a2b7))) (q (q (ReplayFast.packedGroup 6 0x2cee0d28b3aa207134c88150e189a6438282cc32b20b14cce2a49332a4a71964929519f833e467a862c1a12189466e275919a9fff02a48604c5989fa3ffa627cc4f18b14cce0208360a66306dc0da932f86360c8c0a08302a65b105c576532b8a8a0d8a994c4ab076d4c9e2998531022e00ac1bf848ea64b033c07f5323874602b420351fb8cc247ea990c55d0abe1bea94dc56325354abe24c92aea63f192c15052038a16480c1ff531d828612fa98dc6f10dda184487f5319830e05fc0b54eed8b3e0ee202ec05d03310fee04f841707f537ee6fd827304fe3bb26fdcdfb1c654c5e8698fed03b14c568b68266a62713342844cb5892e32d2140c24705014c462e88534a61f02742109003213946ee0d0871123752136388884ca61b16cc38085e8a617027c20c85bd07fd4c26302863aa60f1c4c34451ed89fa47b2982c5bd25994c0e172812ca52b113c2338465252a323a97dc139242d4b0e2499105237e141a0acc1a102b14a460d284172485485e0d0815a99774b0c60d4cb58e1248b25d8c3c107ea2ee2582cca525ca31a2171cc5b030a06342b8929105c6309404c80e323022c140b58571013232ec0a986f70dce140454e8ca90be610545534b058dee1b9c280857125be327c65e85f3160a32a2171d2912582316c37b86e70a0215c497d82e3184632d404c92df2302327465b85f3194e2c161fa85e317ad0b8e62d857108f20b8c0718099259e28dc61042e38ae2316c97d84790dce13fc3798501180646045e992cf17d21c3420a8b050aee2fac34882bf109a2ec490b82e316dd4bee62d85712606112423c84c509fe06140c692fb154605ac07180990a06308297dc4cd25f54c0e9609084a5fb178c1fa847917b94bee27f84fd08f211245f34287850e099297ac0c904e643a296dc2db02594ade24b8b04a52b4b046445293867e4ad2948cc5b06da15c41c5463d8c0a18f293fc53d0af9315e13c81c298ab1c2491c4c5397ae105c5214c4f989e3152628c6b709f1313e60a8c5d0ae202648c08c57189e316c27f927f2582314c967847918a2178c5f4527f98b61b9c37985010ae21a2493f8bd907ea314262bcc5b06da15c462b92df0715315e62b850318a149fe62f866b18a94996152924ca42f1b9c379857104d609fc13c8273242e317c6418c7b054a1a24926c33f05d1485e891918118b64b04844847909fe06e45825181a246119c2279089258245be616912b841e3312891cc25041e32f2844d3031845330e5fd820f1819312e27f8501189532ae15282e898fb06140c9812a98b7316c63e8c87841e325a074c76d215e03a263ec50109fe149c62d820f18b93126280807924412ffe065844f01dd012e2a985590aae31f45ff92ef211215642ab8c7d17fe012c2a98c4d04e609e4623912b189131f60338193030a45bc8444c4789fe14046234c6784e631ba025c5570ab24c142ab855918ce012c6618c7d2246321a63ec5570ab2012c661866b0de615c4373868918ce460463e8c03024a2c2c0f58bfe98fb155c2ac804b198631f48c0855301c6064c0c2812b05b20e14655512b80ae4a4a891c66b0a1e144c891404b8aae156402592c121b1012e8958c67242e15642ab8bff0a1e154c2b8803303d6070c3b6873b00960e4a90bd1810aae156428985530ae20e1462690d700ae4a4c14c8c6f019a093c3c790af24d20494601512b990e319c8c0850f0ae244ac8928c0298cf155c2ac921718ce330a90bc5570ab215c42268467242e4362633c5570ab215c496090d9089e319a8c0c5570ab215c48c08c66a42f4b1460151238082448a623cc6f0a4e311a8c0c193030a038c09650d989fe14046298527192542262ac85570ae2319a655d0d71899012e84a804b00e12ffe27f8501180a149c5ff4c7d8c26155c2ac86e70de615c434492652609319e04c8c5a989313fc2808c7d0a4e312262dc4ff0a024ada39ac7710e6931060f081eb17fd30e60208c5a981701349264c07854a098a601c09918212ff660b92e5183d2f860d290d8979b09941814a4d9946127c65b409981321f5e972873f841e0824633462787ea4bda29cc15125b510c629d8360879b03ec27b4099879a026410792c5196e30a401c81970dce13fc0c286f309fa05a43e18cc50bee13dc35b8caf041210c439f81250d1232f460680c5089a485a218c53904d60a3c64084310cda189a3e1c16909fa4b7239fcc8118521b9c3798cc50d1619b413d82148e3f192c40c4447867e0a3c191443183261bcc135903f03d207840f58c611892300c1448057043a0ae40e9434f834e1c4419c9051222102666148c3901320d3c61a853b00760f241b087bf201a30ec1fa9291188510be19f8242885713f436984f2869f0d3c6148c0b0dee1b9c27f84fd0a0230ec1e183f50856310c2f985370b2e178c9488be117ba1f5c806872b06ce1c94414876317ae15e42dc85f5085e185c33286b721aa18ec71e442b89fe14045db8c3f09262ed204ccc39185230dc2238099186a310c28084ff0a4e30bc1c28bfd009a079401792f5187a01fc1a78c0b0a6e165c215881f24fe30ea215c71f08621d9204ccc39088e0d3c6148c0b0a7600ec1e483610f8e310c2cb873f0ec61adc2fa90d5187a10ac04c473f8f8620ac1e4853b0b2e16e42f18c3a81330f3461c8c29079200ec29d83650f7e) (ReplayFast.packedGroup 6 0x24fc53c82091b893586107820b1ac151564de89c3084e26d2a29c59f07613b167628de09ea7514c1e183d51ea5514e6d183bd1b7151460f08dc2a7474e8c812544f823e0662a26c55d0bb5512e1bb91fa9c7b21746f58465089638f2a24c45f08ba3d82a23c0572851511604484b5029d49c62a4804124e13aee7bc81e11ce1074602881d096f72dec75d5443898a438aa20d4171a5933b667681eb03be3a3a8acc70d22b217a2115c56704553a366f38e8c927f082c49f5417a82e332a567caf715c20b24567543fa87e079c0ee8cf0a87f34340ef8e66a87b36441048e9ea82f083ca0b4ceb9a4a07846754ccb841e332aa0bc1df282d50ee74181df1a3950e669381df1d1550de4268ae09b2f1ef41ed83d31b2d3aee75d82091bad50d61ed83c11b6534b6a1a8e9103be34b2a1ac1eb03c233c2a19d3ed218d50c62348364a4ef020493b542f889e11847e8542d88ce117c2268e369a57119c66e4ced99da0784695542b83be355a877c05121dd335e66481e119ad3996053903a9a17032c22c90e899df14f47f34ce79cca339c0f481dd19dd339e6738d0a9ccb079c0f581df1cc950a62b39066a84f159c112906699cf078467354258ab207848a554238bee17e468054219cce082c727541f8bee18b23eac7d507355076172868ca38f50648e3541b851e04aaa0cc1eb03be3a02665c20b1995505e1058d4c9d8b08247624cfb99f633625bdc20b16f501ae2a1803300d550568008130a827504c22584631fa9504e7f084571f95504601f846f21654f5e30793d6a81f150c0e14073806601caa06c6d3052d502e164884ca8131c349655407899a2f02a02c4991521500e09b9288a80336441e18f12a7ff083c79a4d698e1a35a29fed22b088135a620d85b51ad14fee09c84cd02b14fe63878338a7ef1c346b453f5834e4fce388850d20a245da9f8c6370d194fbe1b6842527d54fb60bf818f01894abe23192aea7d7192423f53e986aa0d4c1c853e786aa0d4c1c653e58d2e04e426a84a6a78f4f1c9b750f78e12125c87b8cb4903b099429890008f5b061c0c7808d20011e66193864b058a091c40e87990f5a458698f817305e13ea60d29160908b186c24c84d923e90f161e28fa9108a0f8c1ef8f52a2c3024426f9160a7c701440e750e7a1ce14d29f0c751104d48b6943922ca7bf3c643358f1c9e2f3c5c9eecfbd0cda3ee29edc1a70a194f669ec8a22a5e31c24324849725e14f6620d8a1ca7af037c22250d181f643425d3c421083a2e9a9eac61d0c42291a9e9c37b00c94dfe09b937ea7a300e46a153cf8aca0e029e6c5b1245d4f2e3028264a79302a420353c7883610545dd53c58e164d2a73ac04f009a39d259cc64916714cb62cf83b493d34cb44f4840f13cd4f0e007801101690bde06d82f704c14f062d08202a77f137c57753bd810e06628f2c4db069d451e4068425228d466624c919885db479417653a382324e8c15e53bb8cda3f6a99fd33f26254ee626e84cb16b54ede1ac9249138d4e06270938124794ed62d08200a76716cc2da8b60a51b4a341c5425985b209629d8c1a5082e14329d7c2cf069d4eb6292852b0bb5429e09b90a6a75706cc0db82b6a75315742c953118baa4c429d3c6ff0c3619da71dce3b0896387a9d2c35906aa12229d1c1b706b2183c29a533d85924cf212cc25916454e86350813b094d4e7e3018640a73b0a4485553938e064e4a9cdc14302d54e6630d86be93a706844e951998e12188426b9198a72f13ac26053958c46039c23a539389ba14129c8c6210c3a2c329bfd37f0a0d48360f8920ca6eb123c9ba8488a71f020c10147e197061f848b9538d8c460852956c79505414666956850489df13bc8cc49f7881e27da594c417083a2ca29c5c7090a194e26010801b01694e1e08c82bca65b107499651d5a3aa1b129c2c4df012237029c1c1070901441e883850a85bb0b743455381a0e214229bfd071242d4df61828269052d4dee184831304cd1f463e881cca6f31c0c26c8508a6ef13841a753758226111239bc09709be4dca391c7370e454dce0d09164a6e3130425d814721994dbe5f1840f17a14db63248482a6d71c3428650398e1a1412151c795054501ae81c806aa6d3155c8a5425b852e096c18f4efd9dfa36446c083c71b094d9e08c82baa6cb153c1f753638082070a9a4c033007233620e6c55b03994086810924082bf036c9a4415d82ba05b40af536196d2105c505535f85ea0c7a9aec4c507e14d6e4f6841513d14d6602f81d8a6af417415e535589d61b529a9cbd1092e2f229a8c14d06054d3e03190668557017c155534d8b6616d457c4a399472103c5174bad882e2eb29a5c339250e19e29a4c2f704cd4d1e37f861d0ced1f463ba87d120790aae15581d8a1f7069c87d53458f7e1c841ba534385f6081287dc71121f644da9a0c66d1fc14cfe35090f8a5e34bc4286533d8c9619e287bd0f70a1908ae11585daa677035c132533995ea16dc58d53378bf2032412851dba3b60d8299ac0190405426613e9098a64f196499352c3898e4b0a957c53b1871496637f92aea45f132c9175205882e48128d9c419236548f60d0923ca4530b64914504f892e413a7add2591eb54cae231932aa6270684989530f834a4c3a97dc4cd25f5315e01e8c56a25b14ec8965173814245ca5c1c13b1705)) (q (ReplayFast.packedGroup 6 0x3faa85c5690caa0e02a84c3d500760d82a83c3810a460ee2890d1210c59541670e84671ef110ee1aa837d022610ea4fbcb2913ed10ee246843b0a69540e4f282c913c55406227874e875f0ebc8094c398a9230e2a7fc5cd279d53f605494baa9f7043ca7cc6550919538e0d084cd0a154e2e2b18762a70f16d420d84df22b14c7e27883f0a4c70b2c59a50a9834a4e2a3b1c10d26b11ca685480028b3319849c3442989564f5a094c1b102510d4679c94e31b25078e2ac81e280fb4c7c293402f809e155c1a8802f0a6e01f42cc88170ec61f34394842924c553de2d184b1076d53d604585a7040553cea468444801b0d440278479001a1fb421954f1895611129c8c26b272151d632b9474a9df146c2958642a2f300fc940480389fe45e23f2d16d04d105c61cc86a102762e0c254880302e21f941fe54a38446419a472c97f11ca0b4c4d540c38086528a05ec0bd02e2030a9e6c41b27991fbe3f7880aa9db1c1409c84d5251153ae2648399095147ae0d1809f23d64c2a254c50b237e12a2a74c3a526e1539e1cf84eb0b9a479a7d4c41d1f51539628c85250c854cd60ea81d30a464cd2a71c20d1d4146be38691aea77b07fc04193bca9c30b4c89b54df8b7e1c34a3684212595458e386946d0842458aa1ac4ad087d3696a1a8de51b4a0f4c6e354c39b96082475954a18aee07b2a4dc3531ea5368e1ec83d71b45525606694a0a86b50d41ea83e11f8d50d67bd83db1ec14e96378944705753f2e1e98fcaa0fb4e94246819901aa491a78fd4951db609cc7104f039e063c7c22c8e0a9b3b41f41ed83d31b393eb67e183c31f593e56a4d94351f2a0f3c6df549b9f76375c1e18fa4a8c3148c28d859285030a047a053e18a5214842c95347836a518298fd0251ff94bfe8fd91a124a5095e12b82b49d47358475182091b4547562ac857c9f970d6c42383d507a2377271dce3b1c863dbc22c8fca9c7738ec232844f1ecd458631b94c2984f2a442708bc68fab0e246144799889e2f4a3c8c3bd0faa4cca30ed2ff184d177e20d949a853f1c0c8ea42819f1e115c7c341038196116c2fb843481d70b1412386990dfe18748b088590d7a03ac3d3820b05dd03ae30e86990dfe091c162916110b21af435f864b109219d429b879105024d1c01e8795053e4c7c0f0855902061e642ef846109c203ac9f0857ca2c31e4c3d19160a3eb13840d091f4a7f351b482893f8a3c3134c8f0480189a6483c50691048feb20043fa45d78666175c37d54dd852a0a440965171834245c2a6dc4eb23e1531e0a594c6a9b319548fc54d7821e53560d4812aa9a706a40b546458c8a1afaa68c8650f761cca848c655212152ce1c594b3072553362a585f2a3af53341cf91d6a99f1484299863aa99b1bc48f154738dca1b8ca3954cb85ce0902a64c37723c61bc420254c7828e00aaa62c2e5025d530e389941ca983122c244818f0de2102aa5fc405080e1bc40c78490a97b1a9c26151df880a101c37691de96bf05345af46ab8d561abc29a54bb8b9a404aa5cc313047152de2af86590a6952d610e91a0a96701143e554b182d20a2407f54af8e3217caa56c7190caa1a22a55c73b00e552a6109823ca94f015c94d47fb8fd61fea62bc76f18ad1fa6037873d0fd152960f48c56a947035401550e786a60d9c87354a18bfa093a220c4af088a1104a4fc65923f10e762cb839ca93b16f426d841525a1526e386850aa93318c431a9310a92f0cc432b86faa53b022c94e45858b16161429a4fed9fda076aa4ac27f04ea37da411c8230af1524e32e848ea4130bf49045491a2da098aa47d48f137227343108942a91f4e344db861d12654e3630d938ca91b182c30386faa917196437d860b092152262b181d89ff33fe417954879ff21afaa42c6010bfe1beaa41c2910d0a42aa916c1a30e1648b419c5481833a023c0ad547f8d520c0aa3ec5910be5450638184d90c461a648a08504a8f7171c0e38812a8f3194c3288534a8ef16f420c85e8a2f7068c8bd4f2d9e3e3cb422b8f02a8eb0b7c81a547386ee42440c7840aa8e31644955517ba2f60302a37c58928dd4dd635386a30dd64c1c31a937506fa41a2a36c70d28d951be2c79068a0b71c4c36a505986ee48623c0c5770e0e027482d878120b151b60d284210a1951ae0548fff0b9a1c540d585f3070e0312a34c631260d519e32a848ea8c715a437d5391a722518aa32d0b502d504fe07c80f5066602bc0cc813f1d59518e10a8b0b0c462c72a30c1b3045d50260d18732a6cf45ec05f4129821a04a2074c03d01d2070a9abc35706a60f9a9a7c603087d20760db8109021a207290ac6ed0dc217ca3eec5870b1a41a208cc11923f640948d093568e57162c2c2906881e748548bb40ed85c630a2001c0f3000603b2216c35107361f74395800d085a1d8a968c70d25a12abe26d84c7155d413e263904e84571684115532b806a4caa12cc65b04b113be35384eea4a719849b351a18ada4d3a5cbc11324a51d3e065874e97130ccc8d04acf959e2e5c5c48ba8972f0b1c1698b9697130b2c5c4536ba8124daaa2fcf2903c23982a2ec1e903ba3a22832c3db078236127a9d0651b2f365c7a9545b9e32078472f5459a8b2516c1e983db1b01516e6c383e11dfd516678d8f0907aa3642a2bc7090a1139a60f08e689cc7398c0f08f2e94f3) (ReplayFast.packedGroup 6 0xa0c262853100524dec18b830d111a2314134896d021a04dc09681af1132023c8dd4d739db6558c499828b06a63bcc6b9820f1db13bce77994b11a6f34dc1078e00a963032cab04ef386b235e41078ef29db714c428f83591db6112c23294b10da6190c14a828b1bf952c676d8463089600a41a9801706b238f4a588ef49db700a41a9801706b2559c71e94b106a60d6476a844d1db5559e298851f06a60d643698643052a0a2c6fb844f1da955960c686faaac70a5494f55618a9243a2a5ec54926c5526e14a83228ee70a6c3b994948f171d6c48647738f161dcc878542b87d626429f8d56128d94f8e298851f0c854e1616f8264a70316441c552cb8e064e02744c1df1d114a7e01480172a1948ce13a90b2a43b16fc2de8905081a26328f7c5bf0b7a26ac206891ca37f1bac370868ca2071c4c9f850f18ab64f8a801c33504853d5e72284591f9925fe4af923113811f8626487e092fb34644368f56928713ac4b1493b86aa0d5c9e4493186ae0d64a5e40bf834a02fa495c1a52006142a478c4e103421c0c2499103237e1422470c35506ae554246fc8df12fe233a3adc75b046222361a9835707d63d4c4be487986a60d5c27883ee8eb7103444688e110f21d6c90e8233125623c4498893b083247bc41c893b126216f4012852d261a43c44a151ef898a47ba478c1b9081a009429688f121e30c3c10290f091e321e447884c522ba23da495c92b243b08cc1898879098a0c4420688c3243a233a8a7c707229d44f689e850aa29f027c20c85bd0aee453a90ec8cb083216f4986883923df204484e50f186a60d5c1f58f5314f241ec4cb4983855a0762495c8b5037222b23adc88d11c2260c1198879011e0674262840d06ae0d643ad89a7013e24ac05f87430eaa52048b2813912ea2d7c4e1492b86a60d5c20983eb132d1d6e43c808f033a131420690f10eb626b44bd809f083204dc5bf475b811e067438085b30eb624ac4b550f186b20d5c5af815106a60d5c6dcc3eb09f1260e446898311c135960f5942a930708cc43c840d004a14b41848205130229e2450c357293521e643c8233114121e64c188750342103444a84c50e1a1054285880910161ffc3aa882f10f222946b2888906b20d5c5af889d243a0c244544d658e1a13141ac9373012e224462a88a909d6227444c910529f6226a62ac5b30d8122164429231113521e6262898310ea103444a84150b7a21e42bb92d093131c24282849717c2226a4c1c879062206e444048e1911a23841198983110a2624206889511421054a3a898b843a29e24c1c40d112a22844c4841510f20b9c4c182c311020c44189830510ea22a4919888893070d64a7d889b1132260c2498f269313229445089890aee21e24c4c8a1081a225444c88a50e0e16f420a84991306261e96585049307136c26388752aaa2272470c88d130623824c2c7090e1a27224c1c233062a0c444c1835306ae0fbc1e2899723ee266a4c1c8e7037224ca470c8e11119260620b8421134d22e645c9231118d25fe26689c692c70d5c1ac92a091c310341a9835707de0f14470898d1182027c1198997083216f48f7899b062606e44964949925a22d449c821501263152495c09f083216f48f748df89c2132c46448bd89c21364462488d911a173c4c3488da70a1314446840d12fe4a444be8413034a22f44c587030a16202c417835906ae237c4c28b5f12c616dc36048bd86b20d5c46f898516be258c19384fd270a131444681a5081a25fc948897d0826261c04f83330e2a316435388bd0df6260409b892b13121c2424c91709257525c32a89491306124c08390f10a0d237e206897f252225f41cc888d004a14b41ab88df012636e40dc820b0b6e24ac6b2929f13154e16206897f252222344be841306ae3e5c4c29555270a22f2ab0c80f0e8a46daaafc71928f94a461a9835707d52f861aa8359251d261e9f38987111a10344bf8419013e019c948898b17c226140d280c10e8a203c84e84c713012f861ab835909de1a9c45e84bb098a13ac4be809117c155762769554a523019c4c3840d252225faaadc5b10bd110362ec840ca523027c20c81a501821d14407909d2522431426289852aaa22f2206c35506ae02cc206555986a60d64aabcfc91ed6115c7ed55558286428a267c4e3099e271aaa9c35306ae0fa41a98357078a2642aa8c5cd080940560599014aa9f254491889aea5c34b8482e80db203d52b62c894acaa9b0b7c8e752238352488a9cdc1a927354c0e0879302aa970b6c87e5171826e137c04b9170aa9340b40b5554785b6494aaa2cf591f7a11bc716510783421334883536d82024db2aa1c4c909be135c552554189d60ee2a9fc4e10342450aa9ec089077154ee26e84d7161949ee1aa837d24f653e2a9cd377139d4e8e33093a2aa6f180c3214dff9c8a09d46ff55359462126451555338dc21842a98c7130d2154be25584f68aa318e42a851b58a3646d2a96c41715fd54ae2cc952981be4092a93d05d029240b2a92c27908ca30e2a91c7130c85548608994f8aa3f020c04285a8aa3b1bc43728690875f02b41d7551b8c6218d429a5519883a282a9a0d3411fb9545e0d4813f0259545619980ab01120662a89c49909262c42a88cf01089a3c2a710ce2108be386aa87d50f1c86118c726550f88ca11bc7f0550d82d2)))) (q (q (q (ReplayFast.packedGroup 6 0x14143258811103616fc484940b0eb50e661cc84ef12f10e662ef929106ae0d645af839909e6138a1ccc30f073113be15092911332177c4e4841b136e135c81c88090ffe0e6445283570d82273427789c5170636e2360c2a1252226642ef89c9083626dc26b9039101e20d48f789852ab5177e1cc88a5136e4a444cc84d705420d541ab83591ffe26ac20785df138a2d7c62c8979139a1c0c9c9880b105e1b041cc83590bbe271462c89cd252216dc4cc45dfa52226641aa88a51ffe26ac20789b709ae0a8411b888d222220243ef91731b610e66452929113320d541ab8e1709ea27141cc8fff1f2e26aa1ccc8cd1c2e271409c891d073206844db92911332135c4e489850836177c437881501ce1eec10a8313230e223270bc8cd25222664150835706b22d7c4bc8e17130a45c270bc979123a23340d088a5136e4a444cc84d705420d547ff89ab081e4dfa48ec8cd2522025c4cc4399919a068445289b72522266426b82a106aa0d5c1ac89cd09f61c0c9bc84e310123ffc3ff89ab073227145af917112f122964529291133210744db84d705420694283880f0e8a024c872891d081a46dc4d54e11879e46da6dcc93b135517a621085e88b630fd41a983551c52115c70844e38a62147c31d8999139226dc1a98359139a138c2d88fcf1ee6115c7f24db1846a24726d3c7092625235e1aa83590c92235a6cdc1a522c52606381940920a24ec24bfd4e11119255e1699376929f0d541ac894f24622682442c35506b22212499cb5f12f523f638482a106aa0d6433b8cb511af192c4bf48b986aa0d6447e9231122120761aa835911d248c446b47a786aa0d64324864b11710b064dd923112ad0a865f08d9b0926125c4db8d9b0926260446282c1099a1e9c0d08d9b09260a847698ecf136a4f349ab89908f4f366c24982a106aa0d6447387a705ca440c1898657111a25441638f2108f23c3a3d3cd9b0926239c38982a10c3a26042988029004a005c07f89330f4e1aa46d88da704ca207416f8657292e4404a3886910b7622644da8571259936c6150835506b236c423c82731c6d36c61398e269b4f0a841aa83591de211e477047a7926614c4014826712da444c4a881070c9a47fc12387a6858306846d38d9b09260a841ab835913622d7c4b184bb12da3b4c8df82e705ca0b7c4468933058225426d3cd9b09260a846d393e312c626c26d3cd9b09260a844d890a302fa061ca6e47a785864ab43d34d9b935e260446382a100520d4c00b835909b6366c07f8da71eca118c14a8fd09b4f005c4c08029118e136c6cd80ff05420d4c225844d052a3dd26cdc2a106a60d644df498185420d4c1ac95551b3626ec4d784c7130226fe7f58e1b089e3d924c0c9bf0542366caaa89bb135e131c4c0895311d203ec49a82c31b4e04949f34da785420d4c1ac8f2108963c124c0c8e903520b7c32b94751fe25534a38801f00f203ec206875b113624d44c082cd1099366e15084932aa526fe4df8ed89b2b112470b4cfda35e20e259dd51108c6112c79247fb830e04b2219c49b08f203342fe87fb086526fe2498ed4878f16ec20242a185420f1c94882a1092626421e3c35306aa0d6459d83c7137e0f3c67e8d9a96770d541ac8b3b1d960f246e784791b5933f623c8d94937f0d4c1aa835706b233f21e3c3e1078e26fa59dc35306aa0d647b384791e8926fe1aa835706b2369c23c8db085432f844d782a1048a131424c89bf2226254c75f88c703422cec3ad888d1b7224ec03c823713424fa44de8571293936e648884c506a60d5444d8ee31db610846dc4ee3a7d2164411e4edb813a019c06088e90e821d140e39077101e4b5c10d4b3b967626849f38079113623a420b82c710993afe4d78499137e0a84122911312a613141ab83591d7e2d7c94c89710dd6091c49a831101f60b94a62888d217a51c403c8b3b0ae226f444d930513413afe4dd89af093226fc28f8531098a0d4c1ac81691c7a37ac369864313820c44a6287030d2e223403c86bf11363afca044ed9935e12644df4ed5892e26da769c49313713b3e1a9835527013b2e1aa835706b23e8423c8f7c9bf310344864db9871616444de4cfd9e9611e479d4b3b86aa0d5c59d93c911352cee59d88e113791e568dc940887330e6482f42a197c20a841358edb0a6200a428f929f135e36e44db8df90c861e5413282df1de51e563ca827f19f937e636886d31db636e44db89af054209ac29880291bf233f413282df0cae1a326fccedb1b7226dc4d782a104d64a7c1a98357285609ac298802906a60d5c13f827b0f2a4e1477e4db99db6125c4d74d7392e22d7c4dd4d018d2e1c1435f4cfd86aa0d6477a84791dc51e561aa83591bfa11e46fc42a19db60a840b4835506b224cc4628289051e1e545f089af19fa01e444c8d0108f2023c6bc4d01811e35d267eccfd06a60d541ac8ed508f23b4a67ec35506b2340423c8d7319f934066808d7383ce30e23cac35506b23b2c767847917c226ba150cd731db624cc6dc82971db60afc1aa835905c20b9416c888d136e2544385864b067a1ed43ca82a123e6040424589ae9b733b6c76c82830a6200a41a9835706b23bcc1348b5f061636e2944c08f25113bce262835506ae0d64918810d135e04b40be81af036206a444c888d09ee2cec24b84c3136a26dc2c890bc9db3) (ReplayFast.packedGroup 6 0x5be5f084cf0732120c0b7869909ca254c0758845126a069c188888c82df0e6426786ff0d320c9c150802f136226bc4a8840d0276267c0b787b91036171c48684ef0eb5120e1cc84cf0dfe1a6419382a106aa0d6491884e9005e26c44d7813b081a267c0b7881b0b8e2434871875a82df20443fc87af0a1214148bf816f07ea120a206c2a1081a24ec470890d113226d4a3685bf21f113a626783990c360d541ac923105321bfc34c84e5137604ec42286bf034e21643ad87a31d5e22e2272c4cf0732413c324861b0dfe1a6442286bf034a069c42c889d0eb6495449d89150b8e268a267c171003e0e641aa83591372233c28692311382133c4cd904f2aba271a267c01f06aa0d64286923113820e644dc84cf209e271a267c01f137205c446784cf09d20e6446b8327054219a44d68709081e1414404881510321eec2e3892109ca1d6a267c4c52aaa133a286c01f073226e434e850d138d1a761cc8709003e257c0b888cf09d2235c4dc832705420d24aaa8669098a13b44d6899b081e14144068809102a212c40c87bb0b8e16f42e085c512421d6c164933d11fa187c30b88170e4a53842be4669803e05c4467835706b24a6437683550809177e9ab899a8a1b413c5f089c089df0b2489b44e986ae0d6434a86a12532271a272d13705a623da0b8d29102e10f1ea5f89ac82e3007c0b886991142266a0b8c01f02e20f1c27484e513710f1e4cd84e7132105c600f83991142266c4c886ff0c361afc42c88650f461eec8cf875b247e241200fc171003e24c403c919682e3007c4b184c506b231644a18399054205c446088c510ea1c240d28509102a1eec1e340718e4601c21e3c41d0f4e0f1c45a919905a222b21e3c313111a53844564171803e250c4b184c507320a840b883c70e12068487a880b0eaa429c49683130fc10f1e1cc8709054245c20b8c01f126204d44a18399132222643848fa8805f0e641aa835909dd007e1cc802f003e26c41a9835702e20fac4ca41718e120a8426b8171113a10740d283c70a1a245440a875b09c71eeca04417186aa3ffc11b89a3111a103c728401f805e4a440b8888d046e0e6401792910e120cec0b8875b111a007c1cc82a10a6200a428f8353002e0d6418a831309ea190407f90ed0c42252444043c7883a069485480932381007e01282eb0a5a081c4c8890d03e208dc44c88e7003e401404981df1a9905c619d82a1222220243ff83c7170623840b84491a9c2239a1e3c33b07320a841aa83591322413c4c992310922252a19dc4c7099226420b8c3990542267c82784e2805f0e641aa835706b226140178171136a270c82784c7137a48c44ac833b078e1d6c48c85c7297e269a1e3c2a109210cee1aa8359209e26f491889590c960c9c150933f10f2232a0b8c02f130a0a840b889b10676268c206893b122a366c44e433b878e41dc20a85bd0bbe0a849ed88150f760cea2efc75b122a02848be43c78542202487a887911910b06213938282e326141cc82a102e20b0449d83c70b7a16fc4cf8909209e131c3ad84e3929e1246164834e878f26140b882c107320d541ac83c7082a124427184ef8c92192caa744e38d420c9c1508819267e202446293db062a2232248c98502e20b041e384150d420c9c1cc82a1209e131c28288091032192c2488577103912461508986878f24ec19383990542267c827894f0c964cfc43c88c285831a84193839906aa0d5c1ac8899209e131c44d88850c960b0440c880913121054a5f8894858316f42df8895081a21f20b8c13b0d420c9c1cc82a1034a1084a36880902e2192496182c082e30a84a36880907320d541ac8171135e48c44a8864b058320642de85bf1bf2267a0b8c2a128da202426381710582192c40c85bd0b7e2684206891085830a84a368809034a0f1c40c92cd0cd24fe46cd875b117105c6150946d102a20240d2835506b205c41e388190c8e1244080875d013a027c16043c78b7a16fc160c94f081a22e20b8c2a128da20240d2864b103216f42df81710eb60b249fc417186aa0d5c1ac94bf121100be4c2832707320d541ac85df005e26444cb921d132a224482784c70d4242743608992805f0e641aa835706b205c4271802f136a270c82794bf137900be0b884e3081a261401786a1081a2614193839905420d541ab84c90836141440882c1078e206a160c6490c9622e43988884805f0c9c1cc82a106a60d541ab835913622454160889d09ae106c282809d29be16fc0d2930f1012203c8ac907710321d141e783e104321a740608f3b005e3d2a0b8c98505420d4c277875b0e3e16f420881711362227426b81a5240a1ef48ac44ef930a0a8427781711362270c44e84d7081e14140d39205101e45643a28e108fc3443c446471f9386246420787e08bbf24ec271871f0bbe21bc2de85c7123121be4c282a102e226c44e184d7081e40e4407883523590b061aa83590c92192c160471f930a0c9c1cc82a106aa0d644c88997243a265482784c7082a1a844c986c12071177e4c2832707320d541ac875b0bbe26444cb921d132a413c0d384c70d42264c42d86c1a462202438f894a8bbf1d6c49d84e3130a0a8427781711386069c6b441718992103c0b844ef8dba16f44e181a7081e04eca7544e3930a0c9c1cc82a1133e269c4d1898d209e106c26386a1129e)) (q (ReplayFast.packedGroup 6 0xe64150835306aa0d644b688bb12e60cec4b5870921ea2f8403c880d101225c41c787f70ffe19242b8847f21c221a41b783f50c3e25f2012c16f040e250c00f839905420094296835306aa0d5c1ac80e509e20f1c1e6897311120cec1028709098e06945f08f9f1f123d94759885b12e2167440688090c921fdc3ff848102e6129c34d83250c4211bc49380fb1c6d0f360b7830f01c90f1e0b7801f061e25b2072c16f040e250c0728253136213344624253898e136c46440e582de081c4a1839901ca055c150870910b643d40d2887482af0e6415089b11b4e2312072c16f073220543dd80e50676055c18484911119055e0ab80e50676109c1cc816f040e250c150825312724ebc1a4c3091119094e1cc816f040e250c40a87bb078d055e00f8be1050226bc1cc88150f7605bc5f0889b118e04e40ab80e704a5055e0d2880b0eaa023c0ab433b82de081c4a1801f12da25cc2138be112e1039640a87bb10121ffc40687f702de081c4a1801f07320a84072896d117625cc38491e117c21b6c34d869f12e211fc1928621124e0c4c44694e111b50c9642587f111420e641508349064903961cc833b0e1220543dd88090ffe20340b7801f17c226bc14088c723c21b6c34d869f01ca1884129c93506262234a7088e881cb26bc42587f102de228400f839905420d241aa83590ce619dc23a84710a760394073803f126a0d8418987bf111a1e243b282c904a6155c4a982551dbd0c96339847508e2155c192433b873205bc1038943067626c446483cd0c420c3449c43cd82de081c4a189b1073220543dd880d0fe20a8423a80e712720f1e189897f11d90cee40682a10fee0e64324848102e620243ff84a5094e166c19d847f05420d647d883f50f2201fc6e4433b85420d4c1ac8f62864b00fc29d9126840f228400f835706b2259c1038b5f06762f8419283c711220f3446084f5011e372a1e3c8a1003e259c0b7830f078d0f36450801f12ce0c3c0b743c7914201e405b839917c2264c3248325040e0cec384835906ae007c4b38b5f05420d4c1aa88c109ea369c7c48f651a422034027886d1096151429d8672864b22844c88fef040d0a061ab83591ae5081e450801f06ae0d644b38b5f132905c6213848102e645220b7d29102e205bc298851f0c76228400f839906ae0d644b3899b16be186c26c84f31f8105c600f839906ae0d64017896d13722d7c37f89b10d2e0a040b8840d133d05c61ab816f06a60c947a4832502de0a841cc89b906b20d5c00f896d16be26c4265820710121a5c37f802f050220642e285c111420d241e3816f0a62147c31d8170864b0a841cc816f13720d641ab801f12da2d7c4d884cb040e1bfc4048697005e0a0440c85c50b8214c428f863b06aa0fdc1928f85073222841a483c78c3218543b292ec864b0d4c1aa8f3c85030c94195878a82df22840b79291132105be0b783c7079a14c428f863b003e0a841a9835506ae0d6427b8b5f09ca25ac1fa828082df22841cc835306ae05bc30d83e9133505be1e385310a3e18ec241835902de3f42241c01f06ae0d6446f88bd126505be0b785310a3e18ec22882a12ab10f1e45083c70bbe120caaa83cd0a62147c31d835506ae0d6426c8f911fa20fd426788e1279252fca2a842126ae2242267c4cf084e268a241c01f0732186ca47830b12f50f1e1e3929109e50f1e450801f06ae0d64274416f9142007c1ab8359078e05bc27483c7079a14c428f863b07320d4c1aa83590906186ca4789c709de3cfc1fa89ad127623844548421139513be30d835506ae0d6422d8427138252fc07d85b11359120e298851f0c760d4c1ac8f6906ae0d547a384ef084e120c47084ce8907133c1aa835706b224eca5f8483113513be1aa835706b2268c49d88e1297e2274241c42128a905be1e383cd0a62147c31d88a106a60d64aaa850502de3dd47b4849f26ae26521e3c3cd0a62147c31d839906a60d541ab8359090613bc282850d0c36233c9db84d31eca3d0c21383f5078e2702286c35306b23dd47b4849f1192139c9db45058a62147c31d801f07320d4c4bd89730c3613447ba44ef8a62147c31d801f07320d4c1aa835706b22d7c8ef897b12d6186c7a344838a62147c31d801f06a60d541ab835909063d1c27b8b5f12d6139649d88e1111210844ba4483803e0e641ab83590c3625ec5af84f6879b14c428f863b003e0e641a9835706b213947a58f550c36114ca47845b12f6120c7098b5f079913a62768b5f12cd1396298851f0c760d5c27282a11f4d1396272835706b2523c22b846f01f638aa272c5310a3e18ec27284ef08d213a2277c4e50a62147c31d835706b23e8c22884e989ee120a272c5310a3e18ec00f839905420d5c1ac8b5f12f6186c7d344cf97c22682241c35306ae0d647a78f9f08ae3eaa103c7090a0905c61ab8f9c82df0c2ca47401f9142007a0b6c2d311d9007e00f81710732133c462861b117a1bfc34c816f108a1afc0b68ff882df05c41cc84cf118a120c3ad81f11161007e0b793572aaa133c298851f003e18ec1758399004a14b44c889950676186c241875b040e24140f88ec282df0d5c1ac801f02de13cc94c8399099e2644241888d00521394086831105b640a2272c16f0732133c4c88483111a252c0758311125905be26284ed02dd120e34c81a71089) (ReplayFast.packedGroup 6 0x14f4a5241118222095a2e8c65128d10ebe2e883ae815f005c1098015015d1a76233942e8a5f02c49e941ab8e164cf2050c591035602849f68237025604c407d82e9036e06cc053810d26621bac15e40f387e213b41dc40a1802a03cc0f8873128d606dc1878315002a06cc4b08969034e171c050869d038e25142cc896f0a5e4fcc24b947512ed14be187946b0a66009c011852f0d8213c438f83ec8e630c5430f4723802a07c449240f3862a00541098239062a51ac18b81b901e51c7e38f83b881e7005449480f3125d1c7e8668c588d8704ec3c146c192d2103c4b24157883a055a35ec41f012616d441d469f8626090234ed17720f2086a34dd4a9002919a63ec92768c3f005410982388c33043415e4615836e06ccaa545df83e223622e2c1b912491706a2e945e8b6343f446a40a785b206dc0d990fc802b005405381590b8216c420b88768b8307d411a88e3082a23ba2d8c1f511c5029e0da80a714f114c67df820b1d550726a288d52814f005405385cf0a62557c0d9823503ea06d411985cf045e063c0c081890392229c11a82331116069c45182d3226e1ee4408889709324de20e4c88b11460b4c89b87b90eb2224c207888f036e06d4a3f852d110e07241c480230a5e0facaa083f08393222c0da81310256072407188732216140c5bd41c989e203ec29981b70a4206cc32081c905d114c600a80a70b9e07d4298459b888e0a3c2c2d47f063115be2b8852c8a63105c298955f135114c60da899d09322dea296c7150be5147e1e583e31b5d141604f917a814f029c28f8159002a07d421085048a3f005405381f5036a227c4d2841714f1141620a889289df399c0f08f34814f0054053903b002a08c495a44e99aca335a125cd5103be333a124c1dd287907d605985d9268d07ce3fa9104802b056400a8903083a103c277887a82b306d453c401583e622bc00a890102b2443c485415983ea05644858499092614b448d415982b21c540f9801500461b4c1f6890b0932124c48d890f0c6e51f4087909106320b0477641f382b206cc0da84f103ea0fc44858b7b0932124c48d890f0b2219548fc88d1070a51020acc1f3002a056448982c109da0c6c07d939a82b3247c0ac84d11215056648f801512021c1412487330f6620bc3dc87af03e63404871824b11fe0c2c0ac88f88497247c09d9149089a242a0f9c91f002a22bc18f82c1002a240448984d5049207cc1079052849300540d3890083eb005411d41f3802a240438294ed12260b0447f84e12805072687582bc82b3188c4854015836e06cc00a954b11f500560ac801511fe141447c83130622247c4578699026e07d485081c910f607cc3ac8863041613a436141c98a0a23e4189891f03920b9c0d9823711a2245c2d98079287d07d600a88ff0a0a23e418888af026e0c4c48f869902b21eac3d1875910b207cc43d8237122e1c042d986bc83e7023c91e41c98a3e234448d81b50596072448b93e10aee3a741058f348393005447f8871036e06cc0da823710f606e447c8311115e023c6a88d5f1ae207d40f9824b049206f40dd81c88a3f0b8428f41598a3e056418888ae82b3056448f83130a3f23e4282c1b911a10566282801511fe04dc30981b705ce242c273862311f20a5c07181590ea61d543ac87ff10c6143448b823710f6147c296d4ad121d147e0ce84e7036651d447d8137064e041c88289130ebe026c04f8907226a240c3818fa88a1b1c0462a45059236186c4854015860a0c2448f88f9060e22bc29980270a420054485864301fe039c311833f036e380c0d98ded21fa23ec14d8e0e8583053416044efa31a241a274c4e7121513962e9822e899f1c2c8bd44a7802e06bc07c92470189081e2bb82068923005c39590ac89070974181447f8bb24cb2179c13b0d420bcc108877f0f5111d65dd841526dd11ce01f85452131081e0d384150b7a081a206c0170e32164473643f7843a08ea1e6c499256d0f1e2ac853d03c215fa1ccc42114090e3e37886e50d110dbe329856e86b337ac42e8e3d1ead0d5e270884c86ab005c35686b10b090d4ea118d050bfa348a1a4c55b21dd0cee231844d1ec90c9622f845d08923da2160c1b7036a1acc18140a9816602a411c42a1898612f435384fa850351cc84f425394c22b949bb8b0c840f1c3c8b3416fa4c24d8a0b6c2e70485055e26b884c820b193416040e58a92422a00bc0e5020a3b3c00b4105a7ce08f43ad83352569039603c93e6805f332c67d40298f361da2012c71b0e3208fa00fc09d127a520200bc3990e120394012820702de21e44a182a106a60d5403c838f0ae20d2400b802f02ae2034425867905a6239a00bc16f01ca0d240d3820717c221e44a1801f0542094c888880b0eaa005c14088c7241e0c3449a401782de081c4a1802510f2094c0728349034e0d541a98079071e15c41cc8649208e0e64324816f040e250c012887904a60d541a98079071e15c438482a10c4200a44068017109624e433c831302da2232014c2a1222243d444683131169005e21383990c3e19240b782071286009449d887904a60d541a98079071e15c405b88a1054200a400b8359101a20243fb87f110961ffc23f84810cf204040b98105057e440425280e301fe11cc189886d1a320fd447240e5804a081c0b7893b10f202dc4a188a1003e))) (q (q (ReplayFast.packedGroup 6 0x30a407681e109a6063427e88c287c713fc1e68b0a877f1bbc2a7818d077e131437386f309fa140402383e307120494348829501fe1904010852b07720fb21f1c0470dde153c26992c1031a064c27f818509fa1404098829301fe008446288cd0c8214ac1dc83e3119e234655184971551233e26688c4919b134c377818d0d0a30a407688cb099a2982462c18d008e1bbc0c9818502620a4c07f801b00420afc2a784d309fa2a940d088c50d0a30a40768b071197071462048c589fa14045ea84ff17ce184c3208bf10a4a14ac24b90f7212a0ee464a83f5193d230e53084cd160d134e377818d09a6231422a8449118e232c1c183890326061427e8501187e325414a88c3004204c43428ca9238a0fd429583b9193d232e4628449031a13f461492cf197a32a42f18aae919331c463983f518dd231e9ae83be918b1bbc96090851965230e1c48193030a011c07f829302611bbe46184c50dde1b9c36a48c3831a231446192e6918b131c27e84db09b22ac2269c8c509a613f428084db153d231627e8501098e2a7a461c18d09fa138495845e98b7a10543868ac920d617a224fcb71099a29ca0c6c4c5030a063424f816a9183082c66248bd9442105c5d548bb8a8a447c1ae48b9871217ca45bc075005522d62fa85f70bf2435463a449f81f622d4962849f09fa2dc40dc8b06916b22cc224912291674b1484448b1892e2fe2457cc7508f231ba3ebca4109b2294224fc49f0fae083c526449f9856308c105849f17f90f8e64f849f19650efe1df84fd07c622ac18b84fd077e22bc45684c703722bca457cb5b098e2d62456c1b915dd22ae45584d9098e2f3a455cbc709962f02454d3b916c1229e13f8cb8914b228c62282751861228e13f827318f50f8e1df84fd07bf0f7c26d940687bf2a542638a90879717dc2fc8c8925a631b21dfc3df077e0f5c1e58c9a877f328c1df8cae87bf4b641ef8c8d07c6306a1efc3dd07be30aa450c49921e9217e16f865728ea1a442b191b120ce04bc7f8905682e3218c3d7885f0fee05c244fc64d270522766f2889b84123b2244cc087024e513a319c6390c6614d243bd3a3234247ea393d21128ea3fca34dc5490082115c89045df8a8a11a41ee86b90e4e2012077c0ef0226122a2d8c54b0d0a18f2053c0a1014d0b0610c86dd1d5d056604791c2814f05644698015042616c40ac88d3014e23542ef88f510ee00540db81b3036a023c160830505c223640f88d5d1a9a0a6c6af45df82b2234c00a8213297116c6455831104710b060a886b711ba0c7ca7682c111d5056634d85df01420afc0ac85b1058a23cc2c8868e9123107426e8e508bbf226405081590bbe005230fc71d1135177e30f833f060e177c448489b8dc21c5499848998142056400a8213036e21dc4558239011e0cfc6c982751ae1225e13f8df491271a9c9aa45b1836e06cc2d84891836e06d474b82751d41148638685ea82b31a6c290833d02b1148613585330a4219020acc8911126105c0ac48958eaa5202449c0a110ed224605088e2911f1afc095488d8a96190a02ec06100b9222e2c785890a6922263869188910f02448304885827a05aa441c2ad0cc52206058802a90ff0b648e74845834a211243ec139034212a243dc421034a44fa077c48923f619641324009800200240774879a4f20dca43ac0cb0869160e0d093868b031bc4372868a894f03d4253450f8b06143c2c045658aca518a439d011039907ce0f98104802f005ca8b4871802e546a061c01701851aae00b86aa90df005ca5b4869802e531a09ec0170279219600b946e90bb005c9ba472b802e1caa42cc01728f104fe00b813e9077005ca4c47dd802e1f7240ec01728291eb600b87ac8feb005c98847e1802e4c6a3ecc017248d1ef600b8eac8f63005c6da47a9802e47623cdc01721fd1e4600b90968f17005c8204723802e41a208ac01702291afe00b9000822f005c08b402b802e00aa29ac0170a69185632a9303052a1a3226ad51d2abd0cf62e6955e849307847e1419f8c46136435f40a1802a067c19f824901420cf40e381b3036a17143c5433d85b20b9415f801509aa256c4a3870b067a1ec483b8a49231a25320cfc19f0491135600a81f1128a1e6c18582c1060a22dc4aa84d5128d09260508015042606d411c8305067e0c4430a8249038e220c4a288b703e2023c0ee8d5e849300541098239067e06cc0da82490b8b082c1078d4c8143005410981b7036606d405090fd0f2208e411e87a9038e1c8c2e28307037221fc459808f1a9a082c6ac4723802a071c0d981b505d607c40dc87231c9e0b2c2c882148f5306e449147918142067e03c87908143005410981b7036a0cfc11d823901420c6419182c128fe061c0dc8929057e22cc0cf83370f721d6449b81af27f6038c03c812a8e4700540d981b5038e06e43918e5503d2393a3d3c4cd23751e6e4a2830d12b91e460d981b5287e082c3c881df03ce50823c8c1b3036a33d40ee8ce4849306d4124878b836606d43c1ce570412356226ac19f09aa53b4106905281e703cc1f5477f8b22195495540a180f202823afcd5103c2363a3aec18b2ac9028605081b3036a51023adc1a12595147e1eb851e840f0b4c103433b88be0cea399c41923d51cc60d393f889070514241471f8c1650d2360c6a7272d04a616d812884af) (ReplayFast.packedGroup 6 0x48945dd8417146100de89188d3032e0e24215862b089a1a6c01b81970dce1bcc61486890cd63122315c42b0d36234c0c6861d0c560f940cb8385006e1bdc37384ff0a0232646628ca508f20fd41c48c290be6178c5ee442b8d36234c0c6861d0c560f940cb8385006e1f4c64c8ca519720fd4962842b230231123e9c69b11a600dc0cb86e70de6422496283891852300c344866b08ce312234dc8d3031a187431583e5006e32c46578c9b195214fc2cb87d30d36329a3e9c03711a632c40cb8385192211e422687d5006e32c437384ff0de615c4335868917d51a6e0cb838519220d341f192c525a630ec45a8ca9071230a402590a524d918ae469819707121b9c01b86f30d120f8c614862b0d3632c43358215031a187427e84f3062e13d234dc62b11a6065c1c486e7006e1bcc34486f70be630a4280869b0bc6331433593c68d3718ac469819707121b9c01b86f30d121bdc2f98c29070a14049b7866b193233145d88ca525d628dc23c8cb88c57234c0cb838918521bdc37385f3070a140464a8cbd1952178c5d88c9f25ca16c6632820d184910b60cb8067031a027c43d442b832e0f8c37384ff0de614045b18bd3092e50746244037806e306c9808037831a187496081970a020e14022854f08560dac1dd8389185203b4967804b0b62026401b869b0c56325465e8c9f195201442cb85370bc601fc1fa842d17ad1a6e0cb8067198232746538cb70c4e0fd497987ce8c57065c0c6861d07124b041c280450a9e0dac61492cf0b62321c0cb818d0c3a0e249608385008a153c1b58c29259e16c404c803701da0f8c46687d30ea22ffa2d8c4ff0a0230946158c1f1842308c97e8c1c87ef17dc34d4197a246330c2d8819707ee064c0c2941a87ef0f8c10a849907c613fc1e5c49716dd0b8e28e8592832f0b9433283e305c61a142c88033032e228c1fb8547114e0f2c31588430ede070c0ef91851895229e33286850b220fdc2a3803307c648ec3e2883f0c5e0cfc35b818d0c3a064c0c28e9906450fde1f18c8f1872077c62f88c1067e0fdc63448a3a52a228c6478c4508964b1465c48a3a52a118c2268c7f1869065e2b883e3031a18740cb81850a020e0c4518c9919624b7c6528c2d018a0fd405c8a029147228c22688b318f922961078c2291470f8c0c68197030a14045b18b73018a4c1450242e38cca0f8c37386f318521a2402582e3119621b6019914a906f00cc0ef8c0a8c7b15144704625882e2b8a2d8c193030a04c2269c5250c810f8e0c6861d032606141f1812b02d2038c89188e70b6220dc13584fd09ee13d435b83bb09a618f443680d301fe003c45288a308c61892451cc99114630b2312c6250bee30248b490d8914b306c64288a391ba0262312c54726661f1441f86250cd630a446e92a9180a45a4626486da2460f8c47385b111d231ec63a88d918da311c22691688c7b063430e816901c623a4135804701fe034c60c8c6f07060262269c18d0c3a064c0c283e3025605a489188e70b6223a413584ff0a020db426992df008e03fc0698c7b18ea22bc464844d17a5134e1b68391031a18740c98185025605a407184d306da13f40c6861d09ea0eec27b86b70b6223a427f850118f631d446c8c6d115e22d42268547009e21b49958be717a62a8c3e28417027220fc88387090c49134e27e818d0c3a064c0c2812b02d213d41dd85b1106e09ac06980ff001e4aa4269820f185a2fec65d8c1522d2306a269cc0d191a504c8b48c5c87c720dc1f184d3024a30fa269c4d307c616c441b863d114a231c6228c03089a0e1c4758c37185e01442ad88a3186a01049a2923a91470e24601463d824a20da269c837024a0f8c61f85b1118e300c23c8387186d0f8e47385b1114e228c1f1838709a611e413f8c9889a716c447388a7089e13fc2808bd30c7a105c03c8a3e87c7228c2d886e70de61a2426983e28c7b16c431e48a38b6209fc65f463d84fe32c2269c6e70b621bcc34488a3106e09ac2699265189d16c62d8818d0c3a1f0c63e45b18b6218f4469d301183518f60c6861d11ea30a407681e10a7a012c36987c3258223a413590ab0a9e0e1433286430afe181440f8c7518ee234c39088cc8b63063430e86d3106e23a413585b118ee3094104833f25aa31922d8c35b11ea03b4614853d0b6200f40c6861d0da64b04135929506c61efc3e087210e4a0f1c33288f70c7a146497788cf041e308c4668c1c91ef23a460c820f18f123d60c6861d290620da2d8c18d0c3a1b4c3e1883711d209ac60185b1186123ae02b92a891cf109496092c5118d238e9698c7a906f239c47588e711c6320c13f8c3311d231ac13581930de60bd48fe8ca1057614ac41b48ed81a65432475cc6104163202474c273048a239c0c6861d11d230cc6019483114923a613a818d0c3a1f0c616818d0c3a1f0c89543e389fe544c1f148e791ce09ec8b748e7857e238e0c9818511c604b2472c04301fd238e0c687c30c39238613b911c91bf0a6ca4a48dd89fe14042b0c5610701236e18a824291b3303c13a8c0091af4ba41dc48d58a4646c2469cc67186d1ca601f8728919f32dc64b88cd88f240f2463c4fd09fe229495d88a7187923162fc85de918713fc27e8c79257632da377d1792055134e0f08c28877f52f42a48d6706b906364638193030a0efc09586ef0712)) (q (ReplayFast.packedGroup 6 0x17c0e946d18dd60be415e46cb8d961b424c6d371087d26264a48196930f1bac17c82b8930b016c0ec4935926a38324c1c7130af1189631289e492ff0b64591497d87f207624bdc2ad032d03be82180ee92f31ab429a465d9006197429a497789c229ba4bac9d914424ddc5234973883a25c620b8ba292df069442286db24b11f5e3eb84c70996291a4b6c4d9228525ae438858092d3097c18189678d6214d24b2c1b10a81258e102892f8a4624ba4b0c4151469257e91b934092bb12ac971495b8c56256622b90cc8da31b440cb49559b1619ac6c7495389f654bc1f5495197f21384554494f89b22aca4a6c46f08da3daa4a5c46508ce11847ba49498cbe196c29a49478426005419981f705f61afc0c949458d56250e43484c0927741ec49d493d8b46065a49dc41d147124e61488322926f4024347493584e63b42499c213002a0bd40fc8633052d24c6a878f6e925f14ac331492d8cfa1a0c0cb475183521d42494c2751aed249e3e180e0924b121421f492385f60c62490c2fb0325247e04180b4807700ec489475b826e1d6a48ed0171ea5246e2b5898292330a8427a4917887213da1ccc39916e524560d487a0922714ec8ed4911824e047c0c9490f827a064a486c0d30055242e249885b23964faa484c54f2a6d241e39186d4920b1aac47049038d7e40ca0fec25d03fa00aa480c32326be0a5a47fc869097d23f62a3803d257123de47b90be91f71bd4374868c91f302240428538918f192c46348f7a4924b8a47acdbf11d3083c7dd48e789fa0992471c8e31b5a082475348e38416083c6b148e18b460ee225bc4b70eb9237e35584c091bb0cbc1aa819691b321a41d3808c91a70b9c38d868c919f37fc13f82731df112f61d384bc9197354c0ee8d86919305240a2802a918f071c165902091870cc4086819290bf0b7c32b87132a621a342c4858f10e20dcc2e9885e918303dc07e80ae916b0b6486848b3a1be0faa457c2f520b9061627381848d8b186c27386c486bb15241ae48a7815e08ba452c21d29e909c613888de80bf017c02d8192914707ac61c48998a924bd2421c6550d19201605990c08fd3021c0c942dd8cae0b723f2c1b10cae48a23eac54704e600f492f909918ae210a3e9c6550d2101765668abb042a0b2455e4007800e01722b2c0070ac91f1600388988923001c24847c3800e52423d4c0072a291e4600395268ea3001caa4473f800e53ca37dc0072445005e00380168def001c9de46f3800e41f2373c0070fc9175e00385d68d4b001c9fe469b800e522a322c007262904fe003813e8c57001ca46461d800e52122d8c0071fd915e600394968a83001c9924539800e40b228ac007262d1406003932089ff001c85644fd800e45b222bc007245510c600387a8885b001c5c44055800e0152211c0070d490fe600390d287c7001c7ad439b800e424a1b9c0070f210d96003902286bf001c824424f800e406a0ccc0072031033e00380ce832f001c37d4193800e06620c6d5131615061637f939881db04dc34c8644813306a498c812c80970b4c24c834e807f2164346403787ea013c3f48422801319bc8594007800e002401b820f188500de004820f197a00dc0c2800907aa00fc107803b0a920d943df87210e7e4b140cb8007001202641c388cf294e317201fc18d0c3a002410787c3258a504c01b4009800e00dc0048c1125923092004cc2b006e01042a4818d0c3a001c60892c5184606141ad83e309fa0f4c40287c5041620fc60b87c302d24b9461683eb18a2507a003c3e3006e00fc00380cb08b2115c940835e800f012c0cb8009070e00dc01f818506b60f8c22b80ed0a82426c3df900d0326001c9608c93193a0fd42cb839b001610b494a90e8800f064c01b803f030a03b484d87bf0096115c6528cb9000e238a0c9c0ed00960e5c0c980ed25822292076c04b06e63312003c0c9030a012c0cb8009070e32641fa83e30e421e248068627000e317c076824e86e74b0465b40078a2a144c00340ed85324542025c04b06e603b4461437389fe13f4107804b01da4af2003c39b000e0dca076c63d006d012e01b85450a0100261fc8c2903c200241cb80ed009633140c9cc2d041a2c12025cc2900124b940c9804b0cd616c465e404b830a00dc01f8c2908ae10c43e087250a76012c1f185792822178c2fc88c28a030f8c6854009830a00dc01f8c2908ae10c43e087250a76012c0048ca30bc615e428080ed19f23292280cc2903c20fe2004cc2907f200240f08c5a8013061401b803f1852115c21887c90ea21efc390804b07c646041fa800906e5115e01b818507aa0f4c615442d997e4b0465943f987c600dca5e876d0f8e152401f8185213654246154185830a32a20c9c03708ae14ec89687c90f8a1d4441f803708de00fc1f1818d0c3a13f48138539283d06160c9818508f2329c01b92c1258a4b4c6588c730c7a30ea0c9c1931852316c315803707c6078461c4193832e0e1c6484185830a064c64d92e518420824631418587c613fc2808b65030a13fc2808bdf09322f4a0c9c3f90326065c03c84ff0c5610b47fb462b806e0d6c451844b2582329a216c1a5032e019c0c684ff17d61c2489e4193806e0db41ad819707c613fc0c28079140e10b49c08b78830b063430e8193030a1bcc27e916105ca13dc07d812c8857) (q (ReplayFast.packedGroup 6 0x36747b78dd707aa3eea4ddc45d13752f9e5da84171455252e5f3894b1c412fee6f8846f1d792f9e7b58f7108da38625d4cba91c0a113c7804be19bce39c24e2c00d014e27123e2c0830f892f7616c90349377118c4dd4bd59ede3d641eb8f6a9753112c2328e08947328e470341bb83760faa566c60515992d2615c93ab022928de51b81b305690b3e5a48ba9059e0b3457b4ba995c20b445d44b49957e0b345a44bcfa19e130a5e6c65909112a3606d8192829300840a48bcc94fb2a341658a7c978303dc09642c9821e47e437a82c8976314ac2d28a4d032d045e08b848c95632ac485d49c58f3627125cbd227172d2e8e22b873e972f309c26c84db15352e26a6c810f070e04c25b7c6552a61197632e81968e571cac1cd4acd8c060382558c6eb0cb92a7e17c826294b7017c8334a498b1a14d24d7c61d23890b3616682d30429266e3538196930718c431a879b0be525fe67581eb1d11251637589ae922703f407b802a916b164426a45858b0a0c8a43bd4290be520ae79481eb1a11093609e824c87f3304c1fc48278c6a1e6a248c3310cae124498385d10d9218d43cd8982904b17cc84f8eec8e7b1c642f7867f11b91be61c9803702551bce35584fe86fb0df41bf8944811b061c04681148d6b110c1ac461f8296052435a43bd877a36da2a9c323063e09544bf43dfaa860f7a29bc53714be135c530453789b64efa253c70b28050d4e30e863a85931a6ca49853484a73adc1048dd2846f39740f08f06846b07a40ee8e9283fb173ca2341af95a20b2457140a3978e094c5d28a9112ae2f12039c85911b901be197819280bb2b3402e406194ca296c1648a5c809b131c558403780c2043c1c0400d80f2003401b87190be6427c33280a3046a0d4c8d085dd016e4fb40398d2d1d8a00bc28788250e7601bc026878280df00cc03740738b9206d49e08019279e0e5425394ac806f07f40d780a3001a08d41a991a10bba02dc762807920ea465c696802f211e001c039873d104e00dc1c0855324fd00de0068235046e0d4c8d08079035e465c83a834927da0e540958037008e0af40db86f283fb06bc006834906a608d40da94f529fa01e483a919727da07f41ca812b008e1bca1a4c6e3254507f68cb907510560312051c00d046a0d4c8d085dd016e07f403c8349282e332c2ce80a30cca143ca5588248147465c9f685cd0df21bc4006823506a6468411b81af018a001c05193cf072a42ec095803701aa011c4cd8598894f153c93d434980f208d40fe85c9271e40ea0fec00d046a0d4c8d082370bba02dc2f986e10dd21c5438c807927da465c0fe94171996167429b908f035e29240038553070241b44d58037025622d430f84a683fb01e48cb93ed001a17cc38c86e90dc608d41a991a1046e06d41ca887706920af40d788c30256001c37b911b008e07f21a4d3ed05d206bc0958349018921de03c94329057001c88d85230701208618f832304aa0c0a3ecc3c11b6d1ce60c68b7a86bf01042ac835e8b3b082c1078d6c86bf0784489435380f200341c9434981ee011c3ec424d91920c7a0e0c5190a4a18ea0ddc3b909660fc208cc08910d20ee2040c59d01010296191831f05062692040c08107ea2084313400d8b22003203fc6bf0056033c096400d801a01e48cb93ed0be208dc11a8b7b006e423c0d790c7018a04ac16c80a3014a161c2c6807f07020e34023818d01421ef43ec80d312d20c6203fc66110ee0d7c08c406b954a079c0174037a7da06bc8638b6f0255003611a94f529fa01e40d780c52236148c0528a9f0be24fb419886f706be19841c0852b0a36165494d82eb01060a640da85dd016e04c4095838d05b20aa43de8047238a03fc8a990cf0f96031c35b83bb00d600dc0dd81bd0382077c6ac8e771cf2396c74a8e8700fe17e4745844d0019070666c8d151a2e33c41a9807f069a0d2201bc18d11ea3bdc7f08275006d01ae03581b9037a083c2dc88290e421e241268d791aea353c4668d7a80d70634559806b00e61ce441581c10b7100de0358fa51a4e3e349a4803680d72acc73a806a970733440ef8d52953f01e483a858d0b0e06d42f885ef046e08d40d78a9f018a25e488d852b149a41b49288b6f851e0ba25b2d06528012c1e667820f1a192c161078f0895af361c55ec20f1e352aee9fa8ae09567083c669405d80ba08541699262955f2b5c57582c916392a96a1e820f0416357a54fc2010a4616940cb82010dee14ac528c10f0cc529362af8662949343240394a3f909a2e9251cc27904f638ca51bc949057127364a48b229397063c0c0812c9393407409549c7810e4d0a2d8c1b1065a413485885b08ddf11bc37749c58b5214d24d5c32313560c7a4e1c3a10b5110ee993843b172d270635886ad11151b46280906289071b4424149bd8e0e19e24b3c3030d5a259a4ddc94b1c9116c62b185b0937316cc917493392660c7a4dbc6f10dca1a324dad529206125e6197819706be25e24d8c6f50322123a4d7c5a910dd26b6356830293531bac4d4492192421bda4d5c283060526862d289a0935316a44a449a781ae239a4d2c6b326a1261e4c3857893471c6c3e949a185fa08024cfc62b219926761d19012933706dc01549999baa19b46ec4997811e29da16ec71b05b9265601080b49327187432085190cc506361e6818c9323) (ReplayFast.packedGroup 6 0x325a0c1c183032204c2164c5910337066c651819b28c206c4164855d0d3608c484685da8d37066c164823d2752153483781b10262042c622838c8593066c82681b10262042ca4482c9156208bc64e42c983365184164855d044208f48c685da8b630d0c4d0819685930d0c0cd81b104762ac4062823d209a0b8c8378a4d0496065c904808b031a309a0cdc23b033617bc55885b1047208bc2c6800d0be20b2434d824b0e711a6e37991fa8593158c3b180a7049652247fe800f00360e3439c8c630d360b2422286af0b520e943e545b1846616c4459419b833608742d88238956306048a248b38336196e5bd906f04960632312d50313dd066e64c8239043e08ec097824b2162066c7f8891501f60634297c05d1e55066e64c8239043e16342c3800d014e092c09790b10c4a043481a9253194a230c375865b12920194297819b21be07e41c18bcf116624745798ad915de27a49618af08c4b003464c82390b1a029c2f785f10476092c312805d06320c8c79581f90d5219740c64625825e08ec2f885ef001a029c2c3858d193208e464f821f049603f407b8bb10a6a18ac558818d1e5623d40308aaf217e0c7c20487dd206e510c3124aaf814e251c0fb830d02fe00ac557852f09c2438c3124bb19762326c087802b06fe019264fc21f0b1a161c00680a70bde17c464f861d021601941bf8bb10a6932662f785f1047604bc826906f04662ec464c8203271e0c14183801112c92b1656284970429310609790b11fe206a407d81310a2a31049ac4ca78512492a641d1330729319e6418cce8497092c6338239043a01aa379c563136a1bcc8124ca5847204bc086903521fa431c09886f10cb6034c12181810b1a08bc4a48c9b03f200ac07e8ca0994750cc1214c9f8a96161c2f885ef0c3a14d464d89130c81325e0c789b70d1a216464d93ed047900de0d881310e3616242c7810b031e41bc1c68c45006e08bc6308409192e1a3264ec0c50479326e0fd822e990707ac6c74c67990641346334c83836204c4085904d2912092e641824a87970f2c10a4c999762080264bc65121bd325620580b1234931fe63f8e0508ce3c2a272c6330c5e1392649c5e30a1d324690c8c16939f025c04989ce991b083c4cc4c27984e23d263bc5d9191920ae41581e918ed323e7dd820b1d513236059822e991308bc11c46f38bde17c400680a70e7e1214379424b8496083ca1f4663843a4cd22b2c1970aca198a643c019029e017a641cc83287d321627d8846990707740f3820f1991320690c823c98ff118c2328e0e98fb152c2c9462f8b4216941b24269951a09a21bec37d21b518a69ac848e8a2318bc288862897cb0e5c5f24c7b846646824aac9551b2531e678c81eb1a0d31de0f38d2498eb13645614c73a17a547434885790ca621649ac81f909c931c60fc823898df08849e04c6d99fa179a635c2751e3931a63d8823c98cf47446734c618d0219ec6304c6582c2017a631d0251ffa1224245856b26b131861b9861d111908ee196823a98bf023c97d4c5d8e361c641214c5b951a099a62cd34d2671315e3fa840498ab10844f7404d89b6136402640cb8192032c7774333a432090211dc333047308ec11c49bf9fd626fc2308d94937726ec4a54c4fa17e102260ccda1041e3dda079c0f3183109261248e82908f211c7e58c4e98a310742078a1e989f368c7b983db1b3d2ca65948fd3089e392a594c44d08ce38e24facb2913e929562c88242947b295420a8421147931366e1820f1f851de6a5085770ef2213c4de4c4b8a46435c27242fd85fa0c6a624d4ff0be5311e11c91a7048508ee006823a8f4b1e945c343bd87aa0ef2622c5d9279d310e94e840897cb04e4252416786f20e8429a416382ce058c0c9496990d2130a0a2c14512d126a637889a894ab295420b8be4951b035c54646e98dea1ba43484c418a321494a914c3f927a0ec261ed3290a5653c225bc4b71745036e9e5860500df036c06b806f04c5266e2cf85a307365182345c7130d151c5e38b899a98774eb430e493d8b3e24f261bcaa70842276261ac43929f130ce3548642986323847768578985f0f948044b4d869e2d325dcd07b145e105c5dc4c2d883a106c4f64c2ba6c2108420a8a0287933d741e48f988d131b243444c298af225f2613c409182d30965ae84211401306e0208c1a936326c432e498986622622611d21912390f261e48dc29843148c28d852b1165197e32f91b0983f197c330894907420e0260ecf6d1c8211bc7ef4c1b807200f469d46898dd61b843444c1992a60fc24aec3eb12ba0fc2497c92f032d0b8e29282e288a311447e64aa1945610845e149dd9542105c4ee4c17a6b654b4210935a979b18ec9358bcc982b1fd42054c1195ea10844f34c0f952e15dc54c4c0d85a6486a2d8ce9b0b61237638c88dc90bf0cc442f486d83d621b243ec4cd10f92a7e273939482e313440b8461585ca18520cfc703033d04fe0d4813e929b119c4a649a78322269a239c46f08e52176432885c8c1b183454f44bd834241ca143c605050d052e0a584bc91431c244504c0b808248ea564c4191591302600680a6980b12ac1f2851b076e008428e844487f307141fc401f833a007a3cac19d0f29300e383915a888303742204c01835251924b8c97114392ffe3b180170aa524761dd891c97fb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a5a228ccbb08a101ce2c58072828b2f8c9ee4027804e0512058c0b123a51c5e196871696ff02ac64d4113822630d2116c5a1045924360db890c9367029c00689b291df029c00688ee8877147421d4879833a2dfa195c34d10f1007e195801e928b1bc44a240738e3201ca629c46521d12596196896492bf0afc4af404d809a4aca4b0cc5308422582675c5d913bb26741bdc37b199125264a48cea93af277421089d713b9339e6738c1699e731bc0cb4cf18626090a675c08d0571310e6218c76974f2e9c9ec4ce5816608fa66fc09313a108b6116938e99b3089c11f48b780ee22da37ac6e30de9334e78b93df17c719bc3388fc493a706944e94bb99e663c9c3358f2e94230b4c1658a1096a31eb40984b4f951a098259fcd431bb2116c6e445d586f217542024a5389be274251dc40923422ee2209c7f520251046208841f08262f8a208ca53082228ea59ac03d007234fa0f9cb3f16a22cd40f98b4e999f38fc7ed845b1f9120de2a388369997196485d4c6598ca0ba2305c60b09113326440840a998b0cbc1304a2390d2325a4cec02b1102267250fca1f14452ce63258b3890df21bc8fc406580ca00aa661c9d1084229da4a8cb1d09c229924a7c95109b6253a4cad0570a82265407f4cc1978a125c5df4c65929218625dcc407080a02c4a14493b92762ee2609c1c503a6304c6329056997f34bc0ef8e92985b07ac0f08cf29107318c4414a1f882a108450f4c11985a3042440c0ad110132f654686e693af10544eb46198c320ba2650c66b28490f0e7a883c31b41045608a82bc867718ac8674325864a0cea228cb7709962dc2192c32508a211a46504451864a11447b84cbb898e13645c04b5b89ae131c5ad4cb9a9f640941744cb7821e1234657c6e3195d0ceeaab833b1eea112c7e845e78aee179a659d0fb15c932c668881df1ce132be37586f10cb91e065508780971b2e341328109025532a606e94448deb1bac37886f50cb901be0378264994b48647fe8c76994731dc7fe90149943114c7b14781965628ac5c88bc517861e045774c2588363092458c8b117d9106e20d9518993f45447fe838a993b146429185251942273264cc16121b9325e35584c2950b02bc11c4a7d8e3a08e2030c06114fa0b4c1638a8493c727bc4f182c513c132365708a5f221e2bba0d7c1af1601321e33786711bc531ce5c78417142505660d2815898d71c24339462d8b6e18b2032c6bf00c9314618f828913491fa604187e8988b3f941058ec29883034c3224c278e322f560068c4693071c6400680a713052f4e14d8d7695d743ec57549cf939e297c04789e6979f337c2378d2897632794a9c89f090e721cc97b4b7591264b8a1e8cbd507a20f4c7ec4af9869e2792046c18f01192bce3848c8a93032c3457289eb13022bea482c5a70116241432e4ad9810a02d256acb3b1e591cfe3e580130e7d2abe315843e922b24547fb497198a225c2314d1fb0c5124be48a86f3882e1bcc24c849317bd245624c849314951bce9108417092e2f4a32dc6ab09ed0f2e10a8499079518be2258f148acb006c6434515852a42aa014c2d70052070a243c487012e024c4ec44879522023c51542ed87f2296a125d3ff1b1d091e2438958830731ac76640c5808e150201bc62f1946091c0d48ab1018a091c18a812f01f62ac40c190b1122a18bc01b824b02d20c1c176868f2a3a42f438d8c410c3a08f41178643217e153c1e283ef15b22afc2ae8af915de30448a042ed8c7e063449786f31616136458e4247a86618bc121823d006e091ca8e8ab1030642c482690bd0e3606c428a822f0d1e04bc14a80cf0c5e092c17683090da642fc07f8047078a0fbc57a89e714be14dc5aa42ed814e00dc1238ab10e3606c4098812f0d1e0a541908c730a9e0e52123c2470c5e328a123c65b156206c4097824b030600dc317904d20de04c408080c503de0d0c071823d04422bcc5578313061242fc80a856516ea299456a89ef042a2b7c0d2808f026e091c176815496eb063449745658d9218742b24aaf955e06344978a65163227bc5ba8b1c95e7305c5798a6516322b544f78b010342023c5ba8329013e2c743b08309026e2b7a579c18d125e0a5455786c91327264c0cb4aaf852a18fa497cf2b191a257a459c71d213d208618c832303f221c2317c62f006e1352317c1831562092c858862f122a06345bd812f01f6092c5588183216224540c68ff10a5e08cc38e8307134208049da892e8c5f18bc11c85cf156222cc11780372162003490a8c4707261c544108ffc916718bc01b800d188e1c5411c821d069240d40538ab1049604bc1ca8393008e22cc191831f01ee063479588f5155e0182459c04721760dfc06a802b03ee0c7a3b1c54f24d51ce682283208de73f641078dd28c5f06c4098810b0e3a41bc01b862e8d37043c8fd949303b118be624839285933e0423c8fb2806f00dc1648ab10c5e40ec5588243047a06c42ec8131271608ba317d433006e0b241258c1714f11576578849315dd13961c183ea806f2ac481d8036833706d4317863318c100de1648243036204c4085819b047a088410e871b036a060c558812f0b1e1394346885919361ef401b44e58b1e16240da829518c100de38d81b1030604bc27280fd008e00da272c12f026216242c78ab10306033c40e80ff09ca) (ReplayFast.packedGroup 6 0x5e2290c1a91109030606087490a4112e625c8fc693371c64624498582860e7c46f837923bd257634e8cce924f39341078d4a87630ec44cd48fb80f210ba3a8c39b006d1cf62ee8c908dd3257480b468384da35fa1e7c3cf1f3118262ac8be287c706240c0816a8573063c15c8984856f149c15b4195848608e42e7822e832303bc221413f835201e4053807700ea047c0b188848217052402ac079014e06a4096812f00ee1afc08780550dd242f4347951d2a9a0094121823d0e3628dc348861d07c6194c946854f1b9101560858685025e01e405381a9025a01dc35f83890b1255349ac81910d0201542c78025048608f41888a371b92036c301861d044229e46158961175218245bd410b80f2042c0b6812e821701542c4858f035255348a8810b00f2029c47d81a900ea01dc03f92b511a619446e4823c821701e4053807700ea04f40d4811f24ba064a02ac07913960b9c67281a90312065467b805500f2029c03b80252a9a272c17282e7021600ac0c7838728ce1a1c2c4858f016a089c1cd86ab124d042e0558240804b06a409f810b004a04b41aac2e700e716446b94025821604fc03c80a7004a04bc39e813f004a052409740258616042c09f818f06aa06a4aa6814100f2047c8a891bf136e01cc181822f004a269a039c355023e0c1c4db810b00f2029c1218c7100e50d56085813f0d0a04bc18385912569042e085951d295e0d52304c27904da37dc2258dfc86ab0c1c6b9432f843e3452085c10b05ce047c37d8d15044e52bc95a410b861e04fca6a8109021633dc17382e5035255340a0832f050e0d5418186ed29ca0764644435582920cbc34182e7047208842f9432f85ce01e4952824282930b9c6b9413f81ea03e409f82e7023a2a1437d413f81f203d40a0832f035201e40538431003200dc09f814928ea195c74d80250d2105261978141006e14e40d480f501f210c41838079014e220400c813f0ea20c3c07d8dff029246fc1aa8c3a8293052499786050c1200943464dff8d1e42f485c81488ea306a4197814101ea03e4218816901061d4401b443180f2029c218881c9bf3101411684069beb087c0294df183d208da6f6c221289937ae0c3818b1241376619f80369baf17dc1954095812a50926e5c8690889328613a8ca084d30764292826882f316fc2d981789b9314d43d88b7e83ab1bac37183f903a936e637182a911cd36de34c87030996521c5c34db58e160b4c9a54db1a17a54746144caf8e32469a244ccaf091136b6215897105a627a26d3c021002207dc4534c91992208f2046c08d13520aea6d0c2d921ad35fe6d08d7e8b17162c3b648d5821a23526d1c079047936861078efa9b3f17bc66446cda39a19043c58603022d1b1e36686c70c6e14042c94d9d8e1619d26cdc5230a3647344834d95914e08f2493caaf124d364e3d8823e9b17010c0964d819b1a09ec6ef4d7b833a023c8a64d099cc607a4684413f823604fa6bcce0b1c8a3904347927291bb410c92492068e570034053867f0e56237418d4c5b9ffa310a5d1cc5b04ce008402944ad895a2e8a6bac5dd1ae701e412144158e1a10548af8c0287d30e7c1f491e70baa0d9c35545618ac20e52101c203032d2c165828d8099e748246794d71936e4ea26a4c315047134d669a820b1a9135be19a82389adb3fd47828f2108963c9a6b4d07f1f75359e04d840a87bb11ac1ee83be9acb065c15487c281b3433486780d90259358e14487da84ef09dc99b4d0580f23352029c05301690ab60c48d0483ab0ab40ea45a58dc654ca101c5a50405357e4d482bc96e313345b846db8db64e9a6aecfc7041e371a180cfbf041e3702153c2a70602064a0e7c559039d238644988e10da9353e0ee8d3b841e3a0a697c161033134a617191c4987744a44468681187501e603c8e6500f2345401b4bc182122f021b7c213002a0dbc5bf86329a4b1ad414b4ba997523c0a32fc2b50cbe2c8a690c2e70471346e34795310c8516662cc9245070125ee08e897a80c30184426475d87121a421dbc089076e1d72150c439054134362218296989f2a940f4859c946f313c65244b984163ac21dbc4b9076d134e28c84d292cf0a2c4b3497b80921eb24bbc22512f50c060438301254e316a26ec97709ba34324bbc97716c1235e0ee8e6e896b084c00a40dd81ba022425a88d691ab43f446a8a369a1334247314d198ce24eea68bd015253a31da68ac33f0471343626f8a7a8b3b16747624d0983ba3a3a682c18f01c222024bcc979188133f63ee9214987f082c6b743b3843e251a1d8c5f112790cc61988c3f07660ec41568b7e99f70d3c50e4cf9877613ea077d1fb01dd2eb61bb8c56943f287c2108bac998b371c13f8d3e91cf33144734ac193c2105c5604cf596c6105c5024b03882e2c0a66ac2e10485197611d865c8793376c0f58cd4877b0ef41e449b1947a186c4b0460b8dea182c4d84cbba362327492b4c9b80ea223a516c497145922a614886852251175e43888590bad076e1fc81da8dff03840be812c8d771bfc35d44c991524ee42648b80946b07049358c96881f103c20e8a3496ef2ddc5ac84d916c12dde26b84dd16ed247e20b8b56845308a448f45618ac20e3263cc181031e230409643c3882e125c5db43bd877a0f0a61acc7903ce07a468d4be3a07e14f4897458b8e76)) (q (ReplayFast.packedGroup 6 0x294226acda3057e1352597c07700ea1ef448148a9a7662d742db8b848da322a436786d0965b32ac112839a96570d94593ccf30c7d2c960d18db49643310c6d14b0da2d65352007c00f0032326a55bc1a326cd29ae172805492c7258c64a49f98b22184c95249dd821e06a44878d8b20d91d6e6d1875b0e3216441a48d210d211d6e03c89f90eb6107420b8b2b165a368c00a85cd1ade2c9c55b81b1161a00dc03b89dd178229aa3adcd6f164e1d6c5868abd0fd52c366b78b27156e0b84535c1b916411d6e5988b0d166201e44fc8ab705a22c841888a6b011e368c61d8b3100f227e400a841d082e2cac5968ad3156e2cbc168849716420c4c1828b330eb62c92586cb0d164d30ee598807913f235645938ab705a22c841898311060a2ccc5358b25011e30ea6accb0d1661352e47c80c29a8701e48174b0d85a62ada21cc02b087223fa572c5b322b10d5e5308ae506ae2c32697c9d9082e2a72679cd2919cb1c544204c8985ea3222667c61d0c81235e46b8455285a249a65ec20f1a69225e721820f1a8509d613a892704e635fa13ac275112d0bc609b82f091af1154667892708a638d23afccb728b50f8664e875e846f235c11b43d5997a0f541f08e82997b35641e98d5291af37c446b4cb783ba07a47404ca983ba07a47484c9d83ba07a46ab441993aa2a3c20c8a968e3f34cc0f08d46847708ec38f491184762442134c23b04d110c611d8430827f08ec09f43b184760ec247cc23b11f11fa611d87e8895b08ec25646c784761b1a244c23b0911326611d8db08e5708ec3954ba384762e8a64ac23b19e51cfe11d873e991308ec6b242a784760a9a638c23b1a5d264e11d8992818b08ec0624977847625da5a7c23b169d296e11d8a5a92f308ec4bc433b84760cea630c23b196d265611d899498a308ec65e4c4184763102557c23b155d236611d88d882ff08ec0bf48838476220a4cfc23b133d159611d8564833708ec0cd4a8d84762a320b1c23b02c5256611d8958927b08ec49e4c29847630a2490c23b12410d4e11d835280ff08ec03f46cb84761b2a4bec23b12f924b611d892c932308ec4c8405f8476017a003c23b000d1f1611d87c48f8708ec3e1479184761e4237bc23b0ded1b9e11d86e6900708ec40146a584761a92322c23b0c8918ae11d862a8c3b08ec30e4c49847647b22a0c23b0a811e8611d87a08a7308ec29c45018476140227fc23b09fd13f611d84fc88af08ec22b44238476108a1cdc23b07350dce11d837286cb08ec1b2424f8476093a0ccc23b0331033e11d80ce832f08ec0cb41938476064a5f9c21f27852bce112944692b7275454c8af3151d1f6e11d895a8f4f04e43d3428d851a1f6a026c04d099a136c2708bf2987b49c47b94c3b89c20684862907122c911a62358468980b09ec493416d80f205b4a984bdd8022402a4c3c7b11b451f9602187da85db1f94a3a8bdd0e36261c2bc83f905da08948d8812920ae50a24c3c1b10e36043488982df0dda261caa642ed847606c438d947505be15e41fc8225236232641764be3804a0c6a4c3c23b130e31023f2c7e517bb195c16f94711ae52ea65ee8ace8ea308ec3a8492384760cfc147832f1752048c9268d2f1246230a5d4c23b051e0cfc3958d7295672acc6934b7f99b6077c6ad46d184761b4436488a8943b01e450e4b1384761fa403f490f847606a448749af86da4faa209ca4508422fd20b3c1670825259e2318465124d25764b3831e929b486411c4875a43253d46fc486b8b9a486464a420380ce00da0eac23b2536087400c81d50405210611d89ae88d311a4493483d8a9a1f2a419c22523491fb611d821d134208e41a0834306f60bb23f5c33f1b0d1f6602383f08e6b1cd487847858cda249a2c5c54704fe162a081c3e5020514ee29d91dc8e3f140434847019102101a34ec49728ad18b6255929c8beb13dc1f6446d8e3e0d6222ac95d0d3a11b422a8fcc8b2f252c4a689bb08d63f6a195c3f50b2e0caa151c2a30f0914fe83b879310d510d69da832c86f34c342d9870110650966292825903b103361e783bb1b860f5c6ed80cd1b9a040e60287cb0022004c61e40cd819a351c1e783bb0206378c2a79009008a3754a59844f0b3a00f480b929d06f2127486f85f50c0a21d46be87ed04e61dbc3ec940e820703346a383cf0776040c24e929d0b3903366e183d71bb60eec1e791331bc6011c3169139180a373442081691afa03342fb8dd5089a14fc21a849d09e914fe2a187eb107a14fa420cdc307ae376c14488ec8fb313a4452859c8c5b09ac13a88ed1af9162e01e88fd0b161d3229fc5b7283d14ce06485f91081040e13f853f0bee116c08187eb107a18b225bc76d007a09fca8043cf879e0f6c3ec43cf879e370a0c5c18b096d008e0118532887714ac21d45a1804637221bdc1891bd5091e2d08dec803b00741bd417f82fe091a56dc6f11b71016e02d94a28453016c11449d38ba62dfa482c1a700f2274a46cc1b51209220e2a58c608de715ac44145b198a20c8a05bc0b70de50cb619685b0896f05f425b45338032236221dc53308750dee007837a8a5314a464e4247831e091a0cdc54b0335128e34b84cb09452b4ea6491e307421bd42c68348950b14d41d289c4934f125c5698b1301d62b6a442cca907dd1d2602390068263019c09841798e02) (ReplayFast.packedGroup 6 0x2a6422f833d151d117e2828203001a275420b845f034a2a64843874120ee297c27182ed14fd138e00684e313a9141622f82e71531138ea3d823314d1117e22f8a8f067a2a6222fc00d13aa105c5458a9914be0ce4549845f08aa43ea22fc2bf058e51c432b8a7e88ab124c5484445892e51b220cca9723ee2a4219cca8b00f2275419c80670832297c53f91fb0cc2512c1b68387151e111439982bf05a62a5c9558a9886732a2c19c8a9908aa52b42c88c8308bd0ce654584cf0cca138c8fc8647280a01e44ea81a30e160ce43da884b0cca19e42b884e30725106603c89d5021e019c2828a5f058e111454790911532012c548409b94be01d488687391532026c1198a6920ce1b64aa38a7f0596071ca028e6081371ce454c807500ee443403c80a7021e026c83388670d36318c46e82db136a512c1c380c3206202bc20c8cd325f209543c8409b952e1ce454c8a5f00ce551c53f809b059629a429f81c70eee528204dc1b101362a5c39c8a9914be01e44ea806705961c3c43d473983620b9c5c489a2813701e44ea807500ee029c04d809f0f422a3c43483771a2d1c3e54c81b114be01e44ea807500ee019c05381a50e1e2a5c607914f151e0ddca25869b14fe403c53480b3202a31dc3d0886925391c3e52f910d046646c453486d925fe29fc0e38e610a06397a36cca5f0c3f0b840dc8a6e8a0b297c28282bf05a62a643bf84548a0b01e44ea81a300ce043c2228a8f2122478c3888a990c8e0ce43da884b0a0a10842818a970cf215c41a44505a80a43ea22fc10f117e04bc0958cf7216a0afc0d88a8b0a0a43ec42684c515222e5c1ef845f08c21264353901f086e249c54c88271259141603c89d5021e105c2f68a8e89c72a64385807913aa068c19c87b910220ddc54794052761133e1698a5e88ab2a5ca6c836d00f22754087845521222a3a22ac70f2616138c3f344458346027c20b8505210e133c36c874115321f7c8c194d884a705f43fd4235998212642498bca80df08d403741d387c2074c10784ee83a7083c654406f9cd23cda00bc01700ae06c446e812d22a2435c084852500de0c4c9be81c10e363262037c1b1002e04b40c788dd20aa435c29289590ace15ac28c91510466019c0e2806f1a36074c0c681b90795074e28c85251a36134c46782151af22ce40e98455166e2dcc56182cb0ef1074e1a186cb0e7213da00bc057002e05a446a8986802f015c092811b00f2029c0e980fb002e0c1c65d41d3824a046c02b899304a6197c0e9425380ae010c09281b100f2029c129822300fd094e021802101fe06c408d81251326537402b825900f2029c055853910d211146318313009a04d43f4823301c6019c11283430c3e1bac614825329863114226891511a2023c6bd8d8d0cde104a30fc0ab1646065c625861e9327010c6b148d580ae010c092805b044614640e988d51ac614a607d83070a51261e0218079014e259429c831310d213da46ec1b1021a4b6a41dc66b007a09fc47e914b0ed6144c41f926c83a3156c0e847f592b20d623cdc00d014e26723c5c26d0ee5182e0908b128a6314ac3054491a26a13da1b2c27918090ace159819284cb339431f42638a8a50c212ec5a10471057e3fa805281af18141458d7d02be1f94131825d26f60d0406b812c84bb01e4121823904ca0a2c6be831904ba492c0af85cf16620ac403b88a684c7099419f82a9047235cc2e78b3082bf1814145815f04c647141ca4265851606dc36986cf04c6366c0af86c924ce0c3c184828b24ce0bd430282650036008446e90432676190403c83651326122c1bb913b299a0f9c1ef893b0a610d9603c8cd9284e0652131c6350d9218140db826306ca19ec27f898684c718d41458605036e01e4131926706122d24302828b0d9e057c03c826304ca499c00d83090da62374598838b2a16427c1f88c5b047d098e31a86cf0d9218140db8579092231a20afc07905161b4c30281b70a9e057c133826325c2004c0108641201220ec1f6415f8a9e181414581b702be1e6c2d4c54f2abe19020afc6050516057c3698d8b01be407c00d802100260c2417a854f0d9e1b240db8d93166219044dd90090f1619542d483a12a0e4ad41c94d938c0a0c242a781b71b25362e302828b04ca153c36786c9036e362c3cd85f30af221026c5c6050612153c0db8d930da6181414582650a9e1b3c36481b70af2366c4c44d6f87520fb2618c3f920cd20ee36786c90af220ec6184cd9844e35bc66c41ff843e07fa6bec30f25f2181418b86d304ce004c00d81b70a4135be2e680b49acb0ac42b581d900361b9a6adcc9b047933ce03c8cf0995718c431a8cab19e5356600680a70f353536804801324f933ce18a86c919e62cc2690c0072a1533ce389863713760d246b94cab9a92326e10980150f6130ee11093b496931ec43cd823e930716444c1416b83121b4c0b54b33823a046c01b4b318d9e1b240cb49c9808a40224ddc3651081252e4868b48902745444e44597821a243a234c9bb1296165c2348e3e84b7096c19145358dc21c5499744d58a96187429a42a38546204a0d6c1dd00f208f426a8239035a0c1c5988b330f052cc65988238966701e411e820f047206b4183820b1a9a2cc62c8820094a30bd487e44d584720afc18381a909aa313c100c201086a1bdc291852b021a))) (q (q (ReplayFast.packedGroup 6 0x55c0f88ae9034e2c74448893715ed08c66ba81f183e22bdc183831515be2c7434c88b9034a10748d541f191e608c403c89ef18aa105c58c8b010b9a0c54119830706222c7455c8adf042a07c426b83e9080d08c61188b1902ae0c541838adf062208541198ab903e2135c00689ef034a2c7434c8b0b0c7e13644b6820f1b01135e58e84ed080f2c5c9c88db6846308c418a8b1c8463135c55c823113de069458584d9080d135e42b830715bd069e18a8079048627bc0d38b1715d21c4401b806709ae1e548028af689af131c58541a780f20c5457481a713de45dc72887b909ae1d1c57b80371ca6019c8438b0089af135c5854157857e00344f7895915ee0cfc57481571615256619f82390b9e2ba45858937163a1c544ac84c7162e0c5c4498265234d25663ca831515d1250e1198ab89277136c5854937961613643cace510f2a438a498ca37100a307c2044795801a27bc20b8b0111e62b4c0c6470582721c4400689ef034a1c14871879508ce2c2a484c00d13de39448718417160217341cf840506ee0632463cb19163a2ba45328b6b117301e44f74419834213842d98ae50dba54fa140c037118e0a0420c88b907120d248fc823511ab3ee40f48f2a918f231c14088b915ee2bbc24c88d508a617ca46ac71d1575231e1408419117217bca59854f19a62bdc3af81fd18691ef604594ba8503106414042cf97520b3a140c00d08a602b61c98385014e22e44638af7182227a414090c1213e47245788181031e02b438e8497025a1ef464648c7870a22e4463834923f208d445c8045070a0d240538f2b0b822bcc2f9871d1b5a2b3c16792351991231e49d8385190122fe640893a9173114c45c8045126d22e63479133025d227e09783890d1d21de5168a3090ab0cfc052484d9e56119422248498d921b3c4be89771861209e6ee82091d811e963d283369033126450d45d78e261b2431a85d68ff7161c52447f998fe3caa3f3c9312a1e387c2338f7a8fbf17bc26a47cf87120faa0c1c4cf03051e0e02080391b311c7e47c8912881b2204015878320250e3e28c85250ca6346a002c0050e3d0dd6301898c800b0e3c01e84450072306c7f480010cca01e41c28389014e2cd469e868f1a8e155c2a781e90a7a15fc40f872106ea001423c83f31a82180c2068c168e3f00f49e8438f871e05222bdc0791936532a1c7cc1b1fd20e24172800d014e1f3c3ef85c90af60e3c43889088af73fa460d838505be1f3c86b85dd0712199401e80391a661c7c6a08d471a7a156429e857b103e1c8446693d08fbf3fa460d871911711f3e00680a70a321494206453b9d4616744718c4f0aae14ea3d8d0770f46026a1e8c3d11ad11e5e03c8c2a8f27469443b4791a49e1e0e04481928ef7065c85e819b0d19103e2078be68ef3173c2e693888e0b1c14a688d00880f16cc57286dd12d90ab662b84070c061814156477782362c4a3b9c3a118ad1cce16592f08e5b0a2c30280d70c851c3e13d866d26d11b667da8fb908f23e0a34ac10d26751a0e0d888dd1396036a33cc07500ee23221a3c3470485099e0108da704cd179604787608a131c3428491570bc919a611a80931229198666f80688c4b18fc9c689268c3f37ec14b821482bf029c3d8815e8b8f3b9c7bf8fb10ee639f22e2c3852432368a2e1c5630366220c593457582c205940c94573834a4daa2b4ccbd1a6a08246f9453f90aa23f2282c9f713e90be60cb82f90c89138e03c893a899f09ec341445f8c4a284422f44a1924e259c44c40c1834a0302239c1dd1cb239ac6f484731d0912462e2878288bf27bc51282c7142911561f58f5300d1114e1c48036888b34e41078e0c88330e1401b433980f23172177c6690f9d0b6e5f183228583124427d42b78bf2010491942a38cf624f426a424592ce2fea0f6d031070215a415b41e583ba39f205dcfb11f7a116c716409b826e07c416040698832117c222809b152600344ea806915160ce487d8417151e44dc3da87f7069e48b411c880506da4fac2298a9080d31064006844508be199438e80bb0ae201a484f895a80d3117c52f80bb0aea15cc2b88419046629a4006844513aa0ce404d8a930c9201a40f281ed14fe041c92082a30f2e1e4c2e385c30ff2212444f8b451bae32d20f6c06705b6319c05c8c34817710641198a6908be1c242228a5f01362a4c4638a7f0176019c82640bb8832117c384823314d2297c04d8a93088a231c53f82db0672192433c88530ef621243d1907710a21d1c00689d5013a069405d81ed041206e40e2821914de43f436e8305048a0bbc543444581361154549441981362a4c22f841908be199452f8c0f152e0ce404d8a930c9226f4428881100f211144ea4419892a2a4219cc4a106722a2c22f807913aa297c1688a6f0626106454d44a1801a275419c8a8b08be297c1688a6f06260c1454d8a870d3221145484339899e117a04dc33914be026c0d8861f20d9117e250845f02922a62250c4a108be35ca250c45f152e01e44ea8421034a1c3454c88bf0e722a4c2718a8f013e16f4176803714fe019c03b80750652041c326908710f61d0426287df0e5a2064564869509420e5c4a18a9489c72a6422f8079117e08f40d8871b01661764176803700ee01d403f84e30dd625f46d38a3689c71c6c34888d30a960e1c30e8c1488bf) (ReplayFast.packedGroup 6 0x30fa306c01f134e2b121f9c19308ae372a06ec3f31e723f1c06e860d1d290fce1f982bf0c7201d41b28927070e0e247f087e701ca3deca928c531132342c0ee80c71afe3f5474a860f0d3643321f9c2bf07e618e67f387b70d1e12860f4801e87e7048408d807500860afc03c83871bca029c1048ec90fd221d46fa8b1281bb047c092812700ea03740728f7b0fce0fcc2508fe687e7302c3e0872503c247542ee929281bb3f8403c838507123e4c7f382ff03c2037440f873d23a90376390877125ee40f431388cd039a0fcc23b8faf1faa084c06e8ad9032518366f282090fda3b22250c389070e3dec7c98fe10c1a3a5409288eb094235fa306cda51ef64ccc3df87211f8e379497b8627119a0fcc7d78fd50dd2226a2d4c7b709bf1a3c00f42ff8a8633ba0ffc36903fe439a066c0cd1bc10bc6276919082cf059c60a42a58e2618dc421409b89be107409b90611f52055c3d586d704da0bc204bc661012e026a13ac22504ea1fb42c2831904860bfc2f8872b12ee0ba213ac2a50c1a2cb4861423f868208fa137c27504f609ba29dc4091b4514a642c86908a47155c29e83b286a713840479164850b09ac13686430c0a3b9a134d0bb251e0e0c1a441b7850a034c56d81b6822b26a408a40fb862206fc0b083170616272c0d4800f00f2029c4ee890300ce131443f82390486084c2e78269045e022ca5d835318a21bf438c85f101f50d4e4e580790486058405389030472173c0d4800f062e06fc1858269045e022ca5d89d313ba019c43f82970a4607041a985f109a9148e03c80a728e218e442c435383820e041a9854f07150d4e12182390b9e084c26283530dfa03ee291845f0a5217048718c8b01f514a60c680b7196d148e79581d3031909a64e5887f22a2076413485190ad60a5c95581748863082c75241bf80f2029c0b081a9001e14820b0c07729ae04bc0d482e1298a004443f830b02c2204c8e8416199ee01e4121819512c630ec10290bf0be2404c29186f8801f01e4053800e81f72ad451b8ae281f3334c00f40f581ea03e459980fb0df602bc183823881f7215c3568b3301f603d407c81a900f205840c980af047a06fc21894710c7d10c60df8169166606a407a80f902c2064c05786f701f6209c42b831b00f208f40ac86ad0a52221c8fe84cf28e2085421882cb167a136459b443198ea2b2a0dfc0fb10ae0c6c59981a901ea03e40b08193015e1bdc0ac86ad0a52221c8fe81bf0c7e133c3758169166606a407a80f902c2064c05786f7104e215c3568430837f1bc43758169166606a407a80f902c2064c05786f701f6209c42b831b068601e411e81590d5a14a444391fd014e220439c8d2106764c7422886510cca1bc437581b9099e06fca9d8b2b0b5214ea413c8270416083c6b54887a40240d242bcb3301ea03e40d48315047202bc0b081928d5b0cfc07a80f9047202bc356452982c203ec0d48c130a52296a218c0f501f203ec0d484c508a22ddc0a191f10861200e2958a4d127913ce1d684f28f6f48dc4af8f2a8f631e84946430f8a3a0c3a0b5c18102d51e6e2e6879a8f4f1b8c6b2479581f629aa256c1e92a4908ee329823a88771b8425643b7927a0eda0c5c1890315008e008802283ff196421d4083810607fa1bdc54f273d091e0be837a803b17bc123401b803600723bcc00d0ef105fe303817e8f0f01e4053474198122a1239bc11f12f506de0db89788e0b13b44c2400988c60022150c14705410f0e20e83c28663514c19846b1a99e28d2277cca909dd12b637684ac8cbf043432f46ad824631c20fac1f519d5135e9d88bb688f7239c15882f8880f0a5c560939104df249c6bf826f04e90fa60d98525061e07621d9c1e9225e095a187c52b0c0a27320bac63f04b218ea0acc33f1549055e19f8d8c813b01e4053867900ee0ecc181409b811e280204bc0970cc1007e0ab809b163a007c57488c7061e003457b889113dd007e0ab809b12a22c7453283e9163200344f7801f02b243140ba88951015007e04d815714ca0fa458c800d13de023c4a882331572027400f8adf26e61ec43a9401f880e0fa458c809b163a055c532800d13de023c9058b010e3a007c43a909f070e376200fc3e91632026c58e815714ca00344f7808f24162c0438e841d15ee08cc55c85cd0e06254447989a5162e04e497d9239003e1d4c3ff84d727ca1ab4401847b1621101e1f48b1901362c740ab8a65001a27bc047920b16021c7420e8af70466173447984fd080e135e2e6909f0ff61ac44e14407a9ea21d4272909e87d3026c58e815714ca106403c8c54861f055c04d8951163a29943828909162d026e0ab8a651276026a118c08f159207c68aa91b68137026c58c815714ca01e45aa89ee834f1cdc8388888813700344f781a715ee10740ab8a6509be394457488870f0e1eac1198ab9013a026c11841a7801a27bc0ab8a65011e069c58091b70e8a1edc3a0809f22ee2ba41848adf0f62250a0d3c00d034e23cc67e94e703e22c5a118c30915bd07c61198ab9001a27bc0ab8a65011e0c249068ade834f27bc0ab8a65011e2ba411c87a7233a2c5a0abc8f303e208c458c800d13de055c20e841715ee2c048e485cd034e2c742968239061e33f427f858d1261069e1188b19001a27bc0ab841d15ee07c449b8ae882af08c458c800d13de)) (q (ReplayFast.packedGroup 6 0x263ca258235177e0d3c65a84c50c2633f436a4207978a081c3988bb5289608d21a9c33500f2100c5778353226e1ee43a380791456068c19a8381976a103c1c091b7147e019c262848708d703d46004403867a090a1c0ca2b176a103c8434353858e0bb45c8430f82120382180c5ef10810b2663785f285871fb45bd42bb83622d42152c71b0a5100fe38d803e853f1e1c3fd42859a62083c66d4241800e100c1c041e5928a26a452640ef81de01e41c48f53070e0794010828528c20902142c079071203bc7a98847070e079401094f7047a308c23f839b0155090664083b483cb03bc1c4829f00f23d4c053807700ea00ac0458a78833f308c53c40ef80f20794077838700f2090414282a5033e48643c042a598fa157c2a590f3021a1b4415d419f81de152c03c80a7070e0a14a30886f0c26019c2b882a505860b24368819e85934d4c43b830105961c1c3258675109e20d460181a505910c060608bba833f067c79542c9976e1ccc5dd42c395ea279c0608aec854b187c509428584820e1c03c80670ae22bbc5e18a2b01822ed490c8e9b0eb651d48078b90848303bc2a5838700f2029c120828528c221bc11a4285850a03bc31b879509f62e5c1804285848203bc1c38079014e0e242b88d290d0a536433d855d050a22341878603021601a427d8b9706a60b246b682c317250a162ae8cab0c6201a41a980e7050a111477f90cf0c5d0a160ee826d01ae2cc45798e58848303bc2a580790ae2090469486850cf63cac1528af513ce2afc2b982850b762cc2120c3891eb203bc2a58387048238b423584591f6e3ec4363926b0c0613ec34294d903520362120c26b07123d6407782931e560a9493840ef870e01e403385710a0e090407a806901de3cac1528af513ce0684577853726d6527443d85bb1ace2bb2077c50701de01dc1c380790ae2194c03a850701ea01a407780f700ee0e1c03c80a70ae21c7c38086b51452527451746b58a0e01e405380ef00ee0e1c07b871f0e020e24a2485710926126435a9305179253645e846b5976e53645dd465381ee029c0338bc31456030403a8bb50e3e1c0230fcb9501822e3a283c0ef1a0a01e412189cb01de0a5c1a18341151a2374182829726fa1b9c28e8d7084833414077c38700f2141c30f80ef24320cfc12040ef824a2d5c1c383891bf603bc35a8bb48c3f141c1c3838900f2019c2b881250c3e37ec07786b517860304515461f96ba2804060c09f0b7a0302283c077070e0e2403c857100ea141c010862314722d641a983592a8a01a40c8849900aa187a311c0f511c9141e0538b2f00d20d4c0c1890d14710d4e55f8b5d14022d64a4e90b716ae486458f42a5833e0a7e03c81e5870e22fa0cfc19f03ca4a6c647419f80ae07920aec6530f85053603c814d14c6057446d8b1a82bb057458a814d14c62c2403c89ed0d2e067c4228ae7003e01543ca82bf158e188c403415d829a298c03c88db1636067c0ae8ae6833f2c240a68a6300f227b41838add0d32211400f82e700a90576584814d14c601e446d8b1b09b227b487188911ca2124c57a8c1723ae2c3a0a6c15d161e2c24249819f029a2b1c18286fa829b067c584815d161e124c0a8807913da0a9458d870311e2188c14f8b1523ea10940a686b3097e2d7c36e84fb072e0e7c9028afe854b067c584815d161e124c26d83090df1067e584815d161e124c26d807913da067456e819f158e429c4008755162a202c2838c1122ea305a0cfcadd16120574587849300f227b40cf8b1b06261bea0cfc19d097a41c41a9415d80f227b40ce8b0909b6057458d819f158e0a9437e801f10b64ebc4058ae70eaa429c1848adc8dfb01e44f6819d1612136c0ae8b1b054a1ce437e42a5821e2c2403c89ed11de126400f90910e722174389865529b22bfc60b8ae7032e0db404f87110b76480a0cfc15d16362c240cf8499003e0b94152419f82ba2c6c18986fc82bb01e44f6815d033e067425e880b0eaa0d4c56e8ac7060a1bf658486fb89b61be68718ae6833f2c2426d810f00f2126400f90910e72305c7288ae682bb1c0c58484db021e01e44f6819d02ba007ca6c836d21222bfc60b809f2406431436e880b105e067a14fc4bd0fde2a7a0aecb090c46039c26d807913da067442d849910160a7c3aa820f02b9026607a809880ab03d402a46e995de0b4c5e246d795f60b4c5ec46ad948a288416989ea8ca31944308465384c21de45a7460181ea53522e9c079016f02dc48a436f8932124c556425fa4fa3432055c03700ee0dbc01b807500ee0bb48a8859118ee02ac4db88a7045e272c63c8021121a2a942678c2b14f102ae2c4803705da029c0558c79189618ca055c5910216163c2c4803705da4544053825f004202ac4e985a127960654438860103620274190425f8b22042c2c4803700ea01dc053802b0ba6222c438825f0641174e2e9888286df00dc1768c5d00ea1614053951d0d1e229c0108b2f06de175a2c2d15119310dbe03a807705da16443bf94710466173c64c8653067a0e041b785850302048411788210c6e24ca2c2c6bf00fe04b4a6e8189043e3fcc2c245d780ee029c62e90bd04761f4c03a8243036201fc10f9083189e324453c436f86de274c6d385d70641042e07a810a8cc3183c06e401584260054589822e8c73197c92b460f841e) (q (ReplayFast.packedGroup 6 0x244417d89c7217e10241948c470712056c48e8c2104ca03b2194c715027e0c7a180c20f1a390bb650f8c0d182d0b8e17183db07b23cc2171cd9107ae36320c2c6db03090b1e13c826d1c010a8e14b830522310a8603c80a701662c4c63b4265aa8a11fc7b084671c29097678f8967119d08ee32091cd0c0612220d5d26b0c7617fc246419d8d4e536a0ccccc7041e338a0a5cb99058e2eba09acd03041e3332088c6ad082e04d200ec01d052a052c36786c90a0204441808c7c8297044403c80a7029504460ad85890b221a0433d8079047a02ac110877a803b01e4053815b0a9604bc03a8389022216242c886810cf60154077801d0b0a20cc2bc82a306e6196c1f3401d82b604bc088859101de162403b838700ea272c03c80a714aa06c4096807f02124c8c0cc801d033702ac6d1419983363652088c15b025e01dc1c3838900ea272c03c80a70a96052c0cc819d035617c42f7858721821f7430e84d504ca437c27f831304ba2cbc0158111123a308452680ed159e0a841ef884d09ea3c120d5c079014e052c6788d28833b056c097807507120e1c0cc8079014e052c4e5854b033a4ea4694822f0d3d06760ad812f00ea0e241c3819900f2029c0a589cb0bde099411783130471066603c80a70296056c2a5856321e6522441985c3253621ac0d588dd061a108c3d3940d07e22a946d68a7882b71a140ad807905c633548e2418386de23420adc29102b505ce6ce928725090226a8f87e9033202246af415b8d0a161c03c80a7239a06aa0aac52b07422eb20a5c54b03824a0c0d58592826b1b5c5d5412b8b4617c427f82b1100503ae3f68a788137026c12140bf872e17a204dc2e700aa024404d81b10e36276461b823d14c202fc18981b914e502fe38682ed15060ca455585b322ba13145cb804d017e0c8454486150d322a8c32688310b7616f454e80b3073e1f6c651814b241212ea05fd18f23220e5c2f48a9c813708f404d8151012202fc5238b55098a2e5c026919d17b608c41cb83ec817f0bb418480bf06260544173871b006e005c075830906260bb4173871b0122131436989b70f86060c5aa8a0481d703ac875868c81d700dc36486310c6a08ec2d08c9b1656175a05fca3712c1026e048841902b62582048c09b012204aa04dc155154e01e45218bf7026a46a2048c155154e03ac05f809b012203b20aac0790abe400c5d9413581d604ae5d980792005041e0879090817f03ac04d80791486023c07581b106122e8403c8a43026a2f5c04f810717ea04dc193819d13661d8443c80bf020213343a1874517de1d5440786a702aa42a48f880e3092e04ac00783ff17d1041e09b8327062601e4521819d1366217c39c8b9b17d2041c2f2413580f204d40ad8bf4826b03ac3328709026a2fbc35391d7073e0dd425d8be923be1fdc2128497135d04d603c8a4329c6202c3aa8c5e81d704d455383fd026a2a9c07a807912c2056c5fa8307174203ac1888b7281d72fdc07588dd173504d603c896102b604d4262850309c213345fb83fb17dd04d603c896102b62fd41c880791486023c9b98ba1083a03b44b0819d242e317c0b9813517de1acc21b839f17d2130c324869d092e451a1c8c75510161d4c3ff80791486067420e896101da056c5fa869d17d20ddca608437299210945f28bee82b706c417382ed047a00dc65280b3146e01dc4a3409b813603b403c8a43011e13ac5f792fb0eaa202c3ab8745017a0e440338bf505ce00da04dc4c5013604dc1848ba0813701e4521841d011e06740ad8fa90eae1c243a28bf5017a0b9c101409186262dcc03c8a4301220c2404d8ba0886f01e48eb896087fb01e446d43fb80f2290c20e80ed12c22fd41ba91d7073e477c3fb8be927de4a821c8c70900f2538c46d8aa686eb2fd4384880d0fc601e452189b30d4e13ac8f88375072e0e7c1d28bd712c2027c9d883fb07fa125c1b685bb17d247e4087910d03fe1b8c47084d5072201d41ffc07708710dd627592a10d4e2fd4384880d00f2290c1ff93b117ae475c8f4837511250ffe360817d09d64a8435391f117ea1f8c3da8079148626cc24b8be923ae2f5c4b0809f086e0db41bf848507fe10e42dd80770e2e41b45d982bf226d10de27592a1086e1b040c3817d0d4e123c37186d529ba464c1f7455f829a0c440dc8b728abb37543048d548a6f048c062452981ea358a283c0f50e91121e4948dc688ff259caa243818cf224421a9c6b70c4906ae2f887de82af1914603802124120652076c079145606ac5d281a502ae2f141c08bc70e0622b45ac8311060a01a42438b97173a46a407689f91541055e1c081ab174a01e4577815706220d4a0abcbc70cca28ac034848709f62e5c8d481571ba6103c165823528962e421c0caef03562e94189835383722d620d5c35300f21ba419a8381081e06ac23f834e835701e41c0840f03560d4c5e28a2b03461ba494287b50fee0cd42818b97115606a40a1823920b248640598bbf06da4db40c9438183560d4c3748335147e13145cb88ab040f03d49cd41ab80f20cd4121820717220d4c5e280791456068c37492850f721d1c3da884b066a0e0419a81ab08ff08d4201d059047106ae2e6856f0355081e1a9807914561ba4577820717862f1403c8a2b03464a143dc8747066a0e0438a8bc51456068c94287b51096) (ReplayFast.packedGroup 6 0xe24347913302bf03641f640db81b6011c07a828d02be114c347415f81b6034c07a804705ca03fa06dc0792a9a073c2a7860503ae0b9414380db24ce2e34010815f186624b20ebc1cf0c0a04b41458694839f227caa680d905ca410c46b809b80f2026a06cc1cf03ae52bc06c41e18a8e0bfa06cc14901b1075e37281cf01b201e41738c46839f0d5406cc4530d1e153c06c81cf2a3a557c6b941cf8d1e01e405382a5052a1b4ca7740d98d1e153c85e951d04a604bc1c2804529b20daca5781cf0986180c06c81b12569073ea8e868f295e015496e406380c6062c71184671f15062e227844d124d018e7128f8f08b63e1a028c0a100a244c41c6818b03d60714234856d23423ff4155805b00c6003463d82d902c609d2031c1e30ada016c0eb806312360d64234819708760d146b9418b839e344466e84671a1d0286028835922622bcc02b891b014215b402d81e103c6062c48841e380f20d1a0f0c56d00b6368484094b500ae246c579835918f6244429a818a81430144050838a838b30744b3950483230d64135819104b9028603c80a112ce0e1c74685631d3623ac6d081e104ba0712050cbe111d609741c38be10142078623480570ac6246c8a88e9b0c5211b42f88976814301e40508de70ac63a6c6d081c5a43230ac13240a19ce23dc402b8563123645446d0862905be0f2a028c1c503be078c3fc81e500a23aec3f3835908d20e1c2208911065e10c2028c1c503be079405087e706b203940f080511c3a23ec2f785f10c56049c08f807500ee0fcc197820b1bdd01463f3835908ce09fc60e8079044e110c1c38ed71e8217e42ad8051085e0e1c7a0835908d217bc2f88aaf04ca12ac1958f4c844f089c1c38f40844f11dc1ac836d069a156c47d85ef0be218aca6c87fb207a16543e688170c2e17e410a82831dad07966878d2b1961078e4b381e10ff2307447d81df0bde17c41ac87e7039e18ac10582450f8a0d64234832f192a049c48887f5090a11020e7c967179d06ce31080ec806b00d41b141658b6a31b208ac20f005e1fb466b40af815e04f40c9403381aa0df486640018602092400080330585034602b8063072500ce0198665022a034414a91930a0e332a068d10d008e03d40b2850701fe4a3c068838319a6016c12741658cca06cc023828f19a615341c1883d251e21bc8fc852b21b60e943f681e4822b0f34019c04700660454147850701ea048c07f9057018a007c0b282df29120e4a0b2c56d2a42420c83341158066007c02381150a9e0a548998507003a0e4c14a81b301ea2ac4a7d89650a4e059c2e8949a822b1a3c4db91bf0ea103e635588fe8067015c09280330712007c3478c9901ea04842a7872d0dc603141c782b88067049414a838909bd0006124830111ea0004741820f1aa50006000811500660a3c07c4033839e078c3358001044e0cfc0928a79010605940198ca11dd6083c6bb416585f63342041c33f01a6329c17a816501060a9c1304227822a137a0f1c0011ab903e634780f8839f045462640398512011c4764001852a141c2a78727022a0a6c12082c9070a089c29e867103c6207c39087710002509413682f68003000401c8bd3039d089e1138f8285ef3b944668edc85930afc01b4241852a141c2a78115008e01e407a80a701fe415c01080d115ae0494091824f04820e4a14dc1150536397c08a82950a0e153c0238079024a03d409180a7072603fc82b80c500420344120c24105ce53ec4cd82428483072c26986410d9a1b3c120861c8537153c02387271cb23a0414a8507057e19c41368215217a01e407a80a701fe415c068829b06d625a496e429b9cf639fc25f8449093d089e7da878b1dd1045608a826b051e0a541448389044e0e0c1648d0719d233fc6898cd1053600e4878928b24e90b26019854703861db439d88370d2639ca113c3891e3a347c7428d7f00660a6c1c18f850e6a1a4a08ac453022a19fc044c079014e022208ac0790a0e15340538089022a089c07a82f684930c0412482c906521534147850707ae0284044867f022a03d403c822705ef0a3c044833f07362704432831c844f056c37685ef0c22356a08ac67f0d0e0a3c069807906de0be411e8227051e093c16f82f681130cfc147815b0a9a011c926807901ea02240698adb194e0dbc9d48d9481130a3c19f811d01ea048c023861918ca1bac3788089064643ac1b580c5065e04521ebc329059240742b1828f008e016c2ba81230a810dce02d854086530ca409282c88653471c19491a107250ca616491c704460a3c07a85368593114c61a875f01ea0484164818900b6088c4c8856b065248a43f242c988a630d4023875f00ae03d40908385014214e4067886911ca30d43af80570d36048414a82890d1e334c35288d505923c740f48fc485930dcc22682c917d611e476e43739e2a07a47da42c9889a2fac21986d903d23c32124c2c9060209241b943918a5a35ca124c98b0712092410781c887032cbc015807f0682096a1b9c2c913160dca0abc4fd05060bd40ab8c8886e750ec1078b8285930c04164837286eb1fb41ba42c987120b241bacd150ebd0b26164925686e73454097436f8bde17c417c43298c721d7a164c8dd0471081638e82c8836b06d488d838104090c067af820f1b310bee53c83011ae608e4092832f001a))))) (q (q (q (ReplayFast.packedGroup 6 0xee021860a806b083c001401194fa427a005c571057e19c4955801e8003004401b80110006016455e800107120c040058e9b0b22000c01d866f04f6007c01a81dd07a9016600083890602002c74d800315ae00ec13d8bfd006900ee000801d1ab900d66a7927080030004008c00b1a29000601a800b000629e46268abd29ea1fb47cd8d3b000215640084035801617740018a79189a2af41ba87ed1a76156401d80010023177429e820f076638c2005c011006a0184018835b04920e242c6823300060164474818d021e18040088035070647ec2f8921906b609242c685870062173c119800d000629e446c83ed098a002a02cc35b0492003489c8ae100b24fd2030c03506b6092400883890b1a00c40068003077644e44748059939e535c334403594f2004401a8715001a00742e7821f00b224740308301014e03b423f8923006e010c03a81210eed01865ba83ea80b31c5410f821d0b1a161c01885cf04660034053921920260e1c86f90bf0b4e00dc27e830d18c900d601a8011003a00c42e78233000629e410e8037057e248c132805919660634a6b835680b3083ca1d4035802217c42c68587003a173c119800d014e000c033803514f20bec10e821f157a01d403b824d0a720e0423984fd0b4100d60088387033e00c4008801f070e019c00e81330f060c04119821300060d843df877114f20bec6ae821d157a19bc73e81cd1efd00461198003006a019c17d8003157a00c41198003189a004400f867111d100d601b85cf0a5a00c41198a79043a471c00f8c4d006a19ac0e58d5c806b007c15f8aeb1966072c30d8d5c80631644657400b8016023c0308a5c8023000c53c87ed0ebe506417d400b9ca22792001c00b1b8e016400e8dc314f21fb46a98559039237142ee80030a920d6c1a5835f23aa0eec7cd88470b5a207c85f862d0eca0bd46de85fd1aed002e309800b198a004453c400b8062334400185490192002c3b687c70069002e001854906b61e0c00581c28193000c2318dbe8063184c00180c91b0e049466280eb1aee0a0c01886b707ee36f44578a78806303240188dc481d7000c0648d87024a18f469f40c99b7e000c13d80eb0192370a075c0eb1a7e36fc337827b0006118c02c8591042a0a2415b8d7681d736fc337827b057e000c2318059095a03ac3ea8dc31aee164400f821511963a6c8a881fd056208cc11182af04aa1b2c071c163063d03260f492ae8107010c14640599b46000c02c80e306b6020c6c3815b0715020e07180c91a7e36fc001952503d2020a071c0031b7e032469f846518161f243b78dc711fa23ec4c588ca81930164001835b019200741c540c9800601641ad838d000636fc02c8da91b8e118c60587c90e5e084c064835b024a361c03c8c9f0cde09ec14c900305a903266df8d530192077c465812519a1032600181cd0fa21dd423b84790f8e36f460591a308c6371a02cc8fb006e23ec6c38dbf000601641c38dc303d212b43388d3f002b010c00f80792a3a317464c8121023602ac10f8014801729e40ef87ed1aa5000e6df80011a7e038c6e3846704923664001866b1b860e242c58cd0800737140008d3f01c6371c12488fd0eda42bc6628dbf08ce49a40648d7700060544005876b107e1d9c80684b71b7a366428886b70d7237040818daf27ae127467c839c81c700746e28dc30a7a36642a780011a7e00f46df82490e5a35dc064827301c640fc22784610ece1da46de8dc10f121c9430186d324d6190c33282910afe143c6c385130bc200a4128940301d1038e124874d0a7a020e00e8dc28023371c0418d8704f6000407894bd0eda1f1c3b3878906b61e0c071816f00220a246bb81d707763d4c31688a51b7a09c46a9416f86b637044238262810700041ad878301c6371c14780831b8a00446bb8487118a3702008cdc71a7e00040b48dbf08c6078c6de88af01aa23946bb848701fe33442fc88a3002205bc6e18c6f1245078e6e380010bee05bc22380830d6e121c1fb416f88c615146c380f10cde09ec0b741d784d649c2078c7ed119500c60eb87eb047224fc6c387ed1aa6150c078826b051e0a0c69f8b351aee0324018846f0a6616dc37740318192084c6cc824911fa1d9c3b68771215e07346d4838519a200c46df40f186360c8c96a82eb02a205a46bb8d3f04ee1e3c3c690af0ed603c412488fc83af24fc3f582390442361c3f68dc103ca371c35c81d7044e4b5424381e315960d6c12441d79b8e09ac14782831a7e2cd46bb81d70bf2092429f4227a1d6371c6e082270d521a9c3519209217e099c28f83ed1aee121c30c8b5b0bf22afc33288bb0491089e81b8d7283cb08e4110801d07220a4411c822105fa24b40e541e39b820fc46e288470d722d82075cdc11b8a0f7407588ca83af371c1358d770bf2177c6e241cf939627720cdc03700b215b48d08bff21ad052657d841713d5036e4cb8a0a818b003c0908123006d003e0a480db222601e405380c5001e04bc4e58045071201fc347854f014e090c38d82a5047a16144e940c581b201e40538047039e031434790bd0a9e00dc03a83851a9623fc0cd80a70b4e4b8c1528332818b01e402a81cf008e036c053854d0b120e24558906d103a031441e83a707521a9442c888b0c66169434641cf88a6073c02380550d1e0a542a041cf9562) (ReplayFast.packedGroup 6 0x63402888b104ea060c16082a71ff60b8c62f8a0d23290b8e9638bf0854f211c11a4275961a18040b081bf05f60e8c27942618be213f20aec97f0aba10bc05c820f1a4d03f61718280804f009c38e87150dc2173400d80f506460c7c07b84f501fa0a24288843b0f7a0c0a013c5cd0be6009c021803701ea0982013c5cd0be600742c68587003603d41308037070e14a4aa888752432137c2af8027047205741904261851e248c19f8d1504ea31da12ec5cd0be6097431584fd00360cfc68a880508120e0c1c383a300921e6c12090b501c109762c6829f0ab20e8427241bb87d61e440dd42558c0e13fa127c56306e5039e12a82a7049e0954385857910a6205412e82610c960d3c33b8f2b01ce0ca417540e7898a0a3c0df857501cd15e612e82610f7615e489b824e8af3097413082550af20a9e24c82a68af30cfc795426184aa0b2c130457591420a9a2b9c715234e1e4a2b7c787116d00ce3c3803280f301e463941af80f206ba064c0790191036e03c80da8adb01e4673414980f2052201dc7870075066e3c3819a81f31e1c07c40af8f0e02ba0abc07902ad08ee3c3823a82ab1e1c0aa411180f20442176c07905d90a963c382a4807f1e1c01f42bb8f0e0aea0ffc78703fd09d603c8274847f01e411f440780f2101a032c78700c902ae03c80aa8ad701e440c455f8f0e1c7a156c7870559156e03c8876815b01e405645598f0e1dca206c7870819152e03c86688a8b1e1c33c409780f2025a2a1c7871a9514c63c3853088731e1c21c453f80f2488229bc0791a5d14d603c8bf2882701e420945338f0e2572290c079139d147e3c3890e82cf1e1c0b3451380f236b2288c7871191143e03c8cfa8a0b1e1c290419580f20652280c7870e0913d63c3891289c31e1c366408d8f0e023226fc7871b3d135603c8c9080a701e402944b78f0e241a25ac7870e6d12b603c89b0881f01e4207449f80f228b224bc0791581123603c8cf4891301e44c0448780f22be223bc787129111ce3c388fe845301e4114446d80f22e9a208c0790821119603c8cc288bf01e4529445b80f21f5a227c78710dd11263c3899c88831e1c511443b8f0e220221bc0791849106e03c841a886b1e1c630443380f22652218c7870de910be03c8bb0885701e44f1441d80f2117a1ffc079125d0fee3c38c9682331e1c08c43f780f214121f9c07908550f7e03c89e887bb01e445e43d980f228f21ebc78713110f5603c89d687671e1c4a2439d80f2258208bc787022d0e6e03c8c10873301e44b843918f0e1972126c787049901fe3c3807e870301e41cc437d8f0e237a1bac079182d0dbe03c897486d71e1c42f43638f0e222a1b0c787111d0d7e03c953481871e1c06143578f0e439a1aac7870d550d2e3c38868868f1e1c43243338f0e2162195c7870f590ca603c93d4863b1e1c3f042ff80f2486a17ec7870e450bee3c386be816b01e405a42f980f2281217bc07913f90bae03c8a0e85a701e44ff42c980f227ea163c079140d00ae3c3802a857301e44f342b780f22782158c07913c90abe03c89f2855701e452542a780f2291a14dc07914890a2e03c8a40850f01e450c427b80f2245213bc079140509ce03c8a0a84e301e44ed426780f22802131c07913a1098603c89f084bb01e450b425580f2295a128c0791449093e03c8a26848b01e4504424380f2293a120c6bf096a08e211ec1df1a65089e02684f7104d088614891b484031a340f2c01d0d21078e8f280ec83af0eec2a7913303961f2c022812e839f13a41ed8d2c839b0b1c49a41c99c8e083c6a241c381aa188a053c01d0691003600680a719f9065e119815d067e035c0cb865f1bb1065e0ae801d06920cfc18a871504660574364830906261b4c00e800d014e108c0cb84350b9a172c4b58001001a2a94627882713c6007c0a48ac1082e136c1628a8082bb05742f78233061206c418981c3040205640d681cd0ad209f40e441cd835a1c5462084cf039308543378b7a838716440aec33f02ba0cfc0d88233061208040ac859d189e007c33681ad8c1e22720aec3490d15052e09c8b9e827b04343f68a510ded03ae02684f719d900ce301803281cf01e44ef405d81ce03b2008c0770352017400880f513960c1c55289470471017600881a900ba08cc45a820102b1017602e81fd00ea00340538077027a06a407a80eb139604b44618b4f271617cc331853480bb22d403a800d014e01dc09e814b002202dc075815d00ba1c54795860d000251641c484ef02830f6c1f0405d802202dca2c838917a9004645a80eb002205040ae830700b905760d480f51396230a008c1a901d600340ae81ad0c7246c474d852500222e8a0aec1ad1a9205720d6c1a901ea03ac11991cf00b9057605b81a901ea03ac03381ad239e54ec00f800d13c61c2480240b7835203ac00680a7016e052c0e1815d116a01741198315060e080407a8b7b0c7e09bc1e5415d8352072402e8719004a05720e4c71d060e05720e1c07700ea03d400680a71396165a05bc1c3001a029c03a8077029600045978f2b116a00843cd80b683870a0407a8b05109a03b20d7cbbd276228ca0cfc8b3129905be0d291bd210d052e07a8075039d04ce0d780fb82960b2c1698b8a81e343041c28bfc81d703d407d40c98fd2014c49040618e2a224a02cc9bf01d9)) (q (ReplayFast.packedGroup 6 0x47ec43380ad021e0e14245848f0cb21bc48fd886700ea0d5c2a185a7139603ca0a0c6650b8a174a056c39b028202b211dcf2b04960aac156854f070a1994171823b19e62f32171c6650a76174a156c3850cca0e241a4801123f20f3413d825903050aae51d8057070a1a6c33285d284970e2410780e083af040c58381d70496083c6c2424b8496009c1c4834925560e14795853f23f20ffa12cc08f07c1092e2e2824b07ca0364208825884973cac17f80c5073a1114230820f1b19075e12581d684b30a0423a424b841e0e2455287ed07c1075e1c4820f04962a9464987ed103e35443908627070a360a081cb071e360e2479a83851e22155c79581d71e2614f403a82ad04ba1a3c3db85a909de1a6c12c83e502063c8c226847909362f2c15587fd083e208a156c045185e09667958f1b0a063cc20ebcb071e360e247958397070a3c441fa82ad09de015c34d8a3b04b21114171815f1e4611e43cc415f80ae075c2a78253070a1a6c6a6843f0d82057c0ba42e39e562c1c1c4825d0d1e1edc2338bd884b30e1402b869b1e223cac1c482e30d1e1edc5ef84791e46141c12c90ce85c703d41c48f35070a3c442ab913323460eec0418f230c7211e410e837105de3a7a156cf1b070a3c441fa83891e6a0e5c15682fb05c6399a17dc3890b520e147888f2b00ae1a6c51d91a315fa11e479142ad871216a42a78f1b070a3c441fa8f351e560e5c0228445055a00f41718e6700ae1a6c57e84791e46110c57d81cd09324da2171c3f50aae14f431388730e42084c40f8d430af90b5607c868e859f0e540ad8358854f287416782a685a7021448842cf92e6009c236421ba0b60d1c34441f383e6000204cc0f501320f8c0f2846a83e70b4c20b84211696009c5a941f183e24c2a0b6c5bb043504265a6834f03e503e600e8983021200dc07c82d501f218c431a8d590af503e600e80f90d9224b2084c67d02d903e629686350c621b4c31b8d1b217a2dbc1c782cf01ae0ccc07c8045201203146b781090add03e636983f10c6e0e3c5b7928d0c6a18c436986371a3642f45b7838f059e0ccc32b90d701ae0ebc2b78075021203e4590410982121bfa167c333131a49f49a78013059e0eac804928c85ab0074a8e40f9897e03e402190b0859f1954a74833285830e2495542a7800235ca0abc51b02ad09d637887a684bb0374698425b8a660c8a126c3550e810796092813e83af14741f441bf83d21c3a0b0c2831911055e295855881d3147429840e788d6028403980f5161a03641ca40a19ae60c5c07a94d705ca0b6403982bf07263ff4073818d0141039e696820f09d10286013801f0912000405080e709b2121a050c96f160501ce6b9823902ae00042f885ef0b1a009c2c380f50142535c16c826b00e6056c0d48283037e05844098361098a168431580e90ba6438c1ee40e981ea05441ff8b3f01d2083c2a38fe081d32cfc44b820f019650e407441c99d4615a423781ac8143055c135815b057e03d40a8807500ee047c1c480090a3e03946b9802702ce0eec9278053043e067c3f380a124e235820cfcea30e5215a20abc15b01ea055c1c38389001235cc0cdc0270336053c0dc814883370afc0c880a1092d059e15f840f01420f7a0abc0f500e62c320a7c48d004e0e0208bc0f5161903ce1178da281e313345aa4097812e000a070c955190e2662064cbb91a323f8c3378fd68187132c8ae4055916a0152059c71b03c902a60a784af1109026e1bf8117122e00aa020d21906e9002600e8009000223ea004cad707120c0451c800101de0eec23f83bf03ba368c0048e85043a12e2004c00114720e24180847f01de0eec1df8d73066a2b5c0ee8da301520d743e4872f008219bc00482d50bee0a6404d9151042a0a8c73d40a99cfa0874647409b8002026a053c7850889028e0a48499003d0166013800107be03cc85d40498092163401b8075070e004434d928f23f2113c053823913a615bc061825a8093043c2c68027046606c4837812d019201d41c3928f23f2150c1d94027804e012402c810f080617b419f89ca8093009c2e6801b032e14b438a800d09fe08e400e90eb100a10240598387070600dc85a825d123601246218c77075a12ac0ab82fb01c200aa02cc02700b202a409780a3116601640548027067a0e4c7f483490002177411c80f119ee42d40d48b0d11860c2c51b40f1857e0c8c2a9826b1ffa0572051c0590152009c19e8037057e0cfc0ad8cf7218252ec1c1827505820f442349109014502a601380a901e20e1c4e590c081e302a44598239100a3cac05980f1070a0d24008833d0336442416740a980ee173400d833f047202cc126891080b3173400d816700ee0164224810903920cfc0cf80a90a3d067e0b3805903920cfc4a68167033e01620e4c02713960044860819f870a442202cc167067a067c02c82350022321202cc167033e173403b802700360cfc093811f081a02a4624851f08ae13e44238058833f0e141c4819e82cf009c67b94bb218204bc19f833d054e0e0c0b3854b046a075c066827505822e5c1e481c91076377a0b3c02719ee52ec153833d21820e0c13d90b50b9a006c1b383691ff6059c1d183e500560bec56685050306013404781c91bbe376c1e4883a854f0cf413d802719ee52ec1cb812f067e0afc2e6839502b6) (ReplayFast.packedGroup 6 0x86030801107e213b41f58027069201e438c893d104a54f401081db072901e61ca801107e203d403c806107d6009c27692e302a206a403a811f0f220e2c2b7939d2a0e0394a95924d04d607240cf4079802201841f58027072a015c0d481e5023e1e4411180b480c30044029c3bb016e00da028c4ed040d012e0308010808b014c4884031985a32fa009cd2301723742008c01100a2011416c801323a20044028804b00620b941af8045067e028403481030026017604784e8808b0044018805105ca012c0098045070a0d248fc8234808b0044028829103b100c6013801100a20b9401883f3000100c6081801100a20b64009800100620e4c7fe81ce806300c47a9800113920112028c011067e08e402e8011067e014419182db21560262028c5cf00ba01442a7871501f2333a028c011067e08e4028807500ee004408f8127024a017419f807903ca02bc0b5832f04460b6c18d8483249901e60088051024e0cfc02e893906321b2406b809c80a3014402e8011067e004c018823900f234b410e84b50c0224e488a884880f3004419f823900f2014400981eb03be083c2ce821d1aad01e60288013005e04543f68d2c80a3014415c8011067e0a9c15f802707be2bb4a1b809f0e2205bc2628ab700ce11ac290405d8002017401383de80bb004c1a48011067e01e40468117249a01740e780d10ae6154a046c01325490176000807900220cfc00992a5022e009c034808d01ba01740258013072a0044952924d0a0e409411a405d80ba249a06ec08d00264a940d983f2811b247c13340798022012c0098125023e009c03c838500020d24952848f07e601141e1849e808b012c0098031008a19ac06e83db078236ea03cc0270022059c000405180623d4a025c0311f2a004402587190119012e008833f00260afc025850f098a01441038bd50e2a116a028c011067e0a9c15f80ec8097004415f833f054e009c03c804b021e068c94287b3105e1ee440887b510961c2c07481af00a202640b1832f16f50146028806881db078c034407987e643ea025c011067e0a9c0d18027057e1c2c94287b91022135c008833f054e068c15f92850f722044385802700f206bc38a804a81d31c54008808d867e012a03cc011067e0a9c15f922d0c3603b2028c18501d9012e5ea80138b22004c0088051023a03d4092924d009649bc2f885ef004e16342c3838d09f60bf40db905709fe246c2cc405180220a3c009404b802649bc0258013000217c42f7801102b6009c20783250c560a7c86d86af09fe1214092838c8097004c00085f10bde00440ad8027081e0cec192401380f217c42f780110062014441e8013011a012c4cf833f216a01cc48c404b80a209a4008859100a20e0c2f785f101d20a7c41e808d098a009c000840f07e60f7c2c3854d00621cfc35784af09fe27140bf853503260d140258398811b01440138001081e153403c85f10bde00440ad803111ae18ac39f829f0d5e42d4260406583aa08e42d0806480a30004008815b057e009c1ef8051081d01e6000801102b60e240138166809303649ce40118062000401380111b2e2d9445a83f308a601143388f948023009c000801107be08cc38e8031009222d41f982cb00f206c409e8037021a01dc03a93a50f2617cc2c6808c809322d4013800107e601240f98f2a80930004008802704660fdc1ef81970e3a1dfc02483f3006e17cc0fe925300f20b2c0e38e67041e3542008c0370022241401881ed050211541538027000222d428983f3250a1ee440888a1081d07ce1e1855a83db009c000803116ca22d428941db85a615ba0c4ccb90ac100c60ed8027006200040c4806b07bd06260c4833f1a2a2f5465787150396000468a8caf07e603242ce41898312009c0ed81ed067e056c0d680010b220ba4147856916f6119c2074189804e076c0f68d15067e17bc2f88031066216342c3835509fe25dc154822f031201cc2cd8cf683db00c401b41db804e405a018c001004e405c0188591071200745bd81ad03b22a9433783f283b3009c000812502cd00c60139017000216740ec8127067e345408f8bd500621ea438a83f3076a088406441d9804e000462783de83af213405641ab893203b20a0c53f029214dc1ee836f164a19244ab8bec8207009c1ef800081fb0b340f94085810a02d2079c0f904350336114805f0566076a064c1ad0cd62dea062d21f04a1020e29e8aa5035a00bc471866d219501161de83cf1f5a0332019c01d01ea0314041854f242203240338125008a00cc1ba82ed0b82005c31c40c98106011c2a780c501ea00741c980c90526048c5ee843309a61504270908281930074041803310560dd2041c01d072a0074892839d018a03d403a808306ea0e2c0f68ffd0b8208dc22e85151a11031607a80c501f200741ca9125071601d4a8580b3293500ce00e80470a9e138c06285d3021e06ac064860324b603541ab84eb033a0e94019856f07250326886804701ea0a34818928f06fe0e140ec856c815b0114582403b843e00ea022cb07020600d40eb8045071208ec05680c9050203f41ed8c2f01c103261c2866504760e24056834923f2004490a8f2b008a0f9403a8367079a060c079857302ea03840648153009a11142a1847281e700440c1827b07120962056c23b070a3cac1c48141021e))) (q (q (ReplayFast.packedGroup 6 0x382011c00706920afc81a80488027004c0188011001a0fc41f5800706920084000802712a613dc0a48023074e0e541ac807700ea449427a894b0a5d008e00883eb00420fc427b83a7074a001c1a480590319004e008800d07e20fac0038021004e13dc25980132abe172c45a8395251a044c0ed4013804e0044010800d07e2254c0038349038242ec946400d80220d9c01c8021001a13dc1f280130d62061c0be81cb0a2a04b2009c0390042004400684f706d2001c1918013004608e418f80a503f207dc3f681b5048207fc13d818d00ba060a011c28f04d6008400684f704720afc00380210002177418f80a503f207dc3f681b51fd20572009c02100260c8c14b80110042003419184f706d216c40108239063e00dc4608121128d004e00880070042003427b83e506d248541a4852900260a0c480832b025a05f40c084c30046110c04d91f88073001c613400d8472003400883ed06ce001c0138caf24d623dc008800d000e32bc31f81c106ce00840e5829504b60c7c2a290dc801b00e4006801107da008419180f70096022c2b780368097003401085b100c101260008027083a105c07d4039801a00842234031800e4a92006c007184e001c1a480210002009c00682bf022200c41c288d723f2110c14b83228063003400cc2bf025d003600680310032009c00383930a4e48541a480210002043485a82bd0886235c25f80eb029100c61ad802100ce02b416c83228033003400c838523f5006601b800d05b2004e0108322801b00340098fe9025e004c0088369000e48541a480210002177492691f904d63ff41bf815d003247c421c4019800e0084000802701d6028a009c00706920e148fc400d86b6003403380ad00320044010804d0025006603a801106d2001c90a8021004e47c41a580451222087c42a400d801a4934097400d84d60032009c3ed004e4b8c413400d800e008400085dd07263ff47f4815d04f606340c184e919da00c405c894f02a619ac67040078092056c000800d070e04941c4800704d6066a003c00d0712012408f801107d6049c3c8856f018e056c003829f184204941dd86611d461bbc2b4400d801a001c2c680110b0e008400984f7009a0fb486f88268027004c02480391fd242d467b838300220da400c86eb0c8e17c42c680071ab20a7c19f815b0b22161c0108001004e1adc25b84c507ca27140f781610fda345403281f9061e10940258053009e04d40cc806308ce1d2c1ee85370a7e023c25340638092056c14240538032191c006802100920cfc48282bf0b2215c4029856b00da0cdc03187b908ce1ebc0b993a1048501b6024833f0b22000401384990189018e19b87b90eb21ebc88593a104e1014e006802100920cfc48282bf0002009c1ee82870f4a0a2a027c5870092056c2f8858d096e1314003829f00321bac008803907ca271468a81f90c8e0e0c0098fe90d6e1fb419f80210096013c00685910002009c05c8b7f047a119c1ee85370a7e1c2c253814b2511013e2c88001004e028a025c02100920cfc48282bf0b2215c400080271566012c027801f278a2b8c20b82b0809f001c14f859500220eec2ee9439037a16e2025ce75000220a441687210e7601b405c8db31aaa189c6d5403980320034003838d124a01240088007053e30840098019067e164467b86f30329004e00c800d000e012419f8021004e436c009828f20ae062200cc00d000e0a7c008804900420ec421185f48027001c024800d21b616443798088801b161c024858d000e3564006801112460932006c011000e0a7c1d283eb071216342c3835509fe09341f6804902b6012c19f8cf7216a004c0bf823903f2038a003c0490022009c2958007024a0e2403a811f00ee049c1f581190f2224440ed83b9087a1de4130830e800f14ac02485910b0e16340068355000e17c42f783d7051e4932003c00d0b1a001c2c38355002242d412a801386aa12fc1f283fa800f01240ad800d009614ac19f8011057e16442c685710042000401383eb07e20e344a984b3086a15840038123059e174c0a0400d8a560044024815b0b221634010801907da0fac26284f707061c54006844f00e6004c0298039051e0c741eb924c802714ac2c6844f0092056c00687150b22008400085ef0c5613f41eb8063249a0c34027827b0306062c009808f08ce3502027c04902b60d347f4859116f6225c5598b3f0fda258c065804f041e01eca1c807080e7012419f82bf0002009c1ee834f004e00042c885d2803314ac024801102b6161c2c68027077200640398715001a12dc1f285610bde0e42039c02725c600841134061809a209a024c4530091014e95f949f21b50126029801107e20fac2c885870b1a17c42f78037070e01d403b804909fa10a414f90df251e04ac1d48195121a272a024c061002200dc03b807500a60fac01080730242046c47c855f049e0ad403f8049043e2a92039c01d00a616440008027052e09bc24b80fd0ff2053a030c23900a700441f883eb0b0e1634010871d032e08cc0d894f509ee17bc1d3824d096613f44d68321006e2f042b740498b220004013841d082e04ca010c01100a60cfc03980210002009c07a80610132036402480e703ca0cbc33085690b3a119c064853e80c308e407a8b7b01ce087c09f402180420184039c33f00e5) (ReplayFast.packedGroup 6 0x20d436f80730c8e0802008c143000e0c1c18a81a500c200c400986992356004427680b28103069403080070102021c18a808d0062009c00680130d3204ec04f87032486132c917880912560834909408d811a2db40618b66811b01842de8095107202349868b80812b1c340d2881108a2142a046c09f0b7a1c340d280610f5620e498694770bd625045a385af0b560c9c09d86a1170e412c40d820d0bf6155405781f10ec2145c333847d053a193a043c00700c206940408341067e0c8401c8a7114ea29b438685bd02761a841938a59010e20e440d85eb1806191c2b895310429021e04f81a50e8e05ec8438101026102061838309007229d44dc8a7a80e706ac10a406d814200e497d800c806700ec583402588420be40198215004a0bac07c871301e601c4030889309e21c34122807300da041c163406d892643d440687f7020a0dac1644025804a0914019821500e201841cf806d2122063c8c5406d80e200941228061233a0abc2df84d9073e00cc163849300da0bdc1788b5f00e6110c0d084bd134a202440581ef0b6641dc3be821704220254284406d804a09140388061233a13640bc82ae804b00cc10a849d09a2018408382c7092623c40398055004a0afc17382df021100ce21080710cca0be424c8087048a131c036835b06ce00cc1758697271a02041638649084e05c423886bb0fe6178c4288c6a81030184038837702aa10c48fc4033811a018417c8073114220243ff80a7072e00ca036c42100da020404682ea81030204036842105f2199407a8352810302041cb806d0842021c12282f900e2199498f863f05d64e342d98697098e3dec35d845910c61ebc251408180660182036c42105f2021c12284c7093201b403080731142068440688090fee41dc3ff80a7072e102415785bf29920b1c3248427121612041b68177080a05b40408218814f04e4263806121c21294163842506ee4a3a043c42105f2018403887070cca0e7c05383e709da13ac03982eb11422034405884b105e532404382c6814f0184038839f0162175424c866506b60da41b3834b0a020df422086c100e6131421282eb11424e3440687f108e1021e32486c5271a12542f18672808b0894022406f8076021c3db80a700de051405c8385017619b42f185231f1d02ee1078dd4817300ec04387b7041e321a037c365017219bc33881c51ef230e4105806f0fda3b1a05cc365017207a43368f71187249c41e9826481730d940e280bb1ed9021e01d83650d1e02e404384a1038a3db47ee80bb9872082ca2e87ed1d71021e05c803b0d1e0e1405d80871f7a3ee47bf8e2d007a06fa05dc0b900760d943478215070a031405d804910ea2dea062c29701be097c8fd82a3000d02e601d83650d1e085405c801f052e07a40038b29060a237488c40b98d1e02e4250803a817302e434780871c5d02e601d868f0172019c233825d0942083c6f140b980761a3c05c838506b6007c124800b2432012205cc68f03c202e42508c1881730d9410a872902a202e4003403b818a019c0568c0b0f821c9401d8445018e032c79a80d104d6073413f825d0192035c73383c70cca18fa068c0cb018e031403380ad1872032427740cb818e031403380ad18161efc3b88549007611141c38009003a3c4479c827f1a160324003800b1e46399c109921900c2074414c82a2818f031c062803b0016032c1c3800924320162065c20f1b1d032601d8067015a0d6c00388dd193d031e06280910bc600d201dc0750236002c01d8aa4818b019c056835b1e56075c23180c51676035403a86230242046c27a87e906a1031603381d7052a019c0eb80ad1e56112c0e18f23041e3622060c4210e0e03043388c8a8173021c14d8aa923520c4c5fc40a7888a249c053866f1c8102de34789b7070e00242058058816b2a9413c8568816703d4a69405d86260c4402e8058815f004c17593f116d90296170800680cb195c05988d280bb01742738064806710240054001800200ca051c0010b8901060008040801f000400740a18002036a048c0010121026e00080ee813300040a6408d80020ff2045c001047d022600088a8810f000420940858002042a03ec00109a901ee0008c5880f30004256407380021192038c001086d01b6000841a80cb00041ec40638002138a030c0010f2d017600083d480b300041ce405380020dd2027c0010455013600088fa8097000495a404980020bfa022c0010bb500e60008a76806300045a1402780022da2011c00104e500860008b78802700045c2401180022d72006c00116f9002e0008da2800f35cc000c00700021c540cb8bd48003003419f80370026003400880070e3a17cc11983490042000401381fd00460d9c16083850016081411694f5276a021c1f691f90a7213dc17a83050d6209bc20383cb0b81002e003834916f6313c005859c80470044003800d0e3a17cc2e48027004605f40c381ba8047003400883eb000e1c742f985cb0466009c0d88075010a1ec2009c2030022001c006871d0be617242e58233004e2c1c056835b07d606c403b8075010a04643d8400d8042004400683f112a6001c1a490bb07d613dc25983a700264854013839507164a3403a807d0a3214944cd863b004600c40228911043e26aa018c007004200040138ad51e5614dc29f827b011e)) (q (ReplayFast.packedGroup 6 0x30e412f8e3a80333dbc3388f768027012c000800b00ee09ac1dd927103622f040fa805306010026055855103f60a92002c00100120e1c03e4001800e06e4000800305c2074c0018305000a026c1f590bf02b207742484005800a001c009800305c200040e94013800e06c4007833f06b6092403380ad05a2028c0244011806e00742c78005070e026c009801100060064004819100b10066001803b00ea0fac02188f9121a133a008c09b000a0fac00880750abd004e0ab9219007e08e2008c01d070e0014a6c89cb1a4a02da002c04d08a500063f6801300022dec338866f00210006003833f006e0014003833f0036000400c815f071201ba00cc01900020faa008c1ad003a1672002c0050fda004c00c800103d2079c2ce87cf005d001600887ed003615a40098007066a0084135800505ae1e7c3ce876b0e9e503c75a82091b9d001600d8005003d00463f68011035a008c00e859d003615a40098021000e0cd413582d70f3a1dac12b40238fda00742ce81e9002500463f6801b0ad2004c0108007060a0d0c19f833504d600043098011039200f42a38a790052079c13a8a3b005e1d740244021800e0cfc001801b0fda02d200dc007067e006c02180368037001c19f801b0fda00640008023004e134c0128020804f1fb400d8013000614a42674025a39a1454294936508ed008e1a1833f001a0fe40328021867e435c15d401b800e0c44147800b002e00da00cc019296a000400d40198002006400dca791476018a00cc21d10ea268412382390116013c1a180cd0659004614b826f000500064528013057e00040088a79000e002c0948ffd00d60102008c8a500260afc000800700160d041a18a7916f6015c09688dd021e161465285d2800300644528001000e0d041a18011003a158c005805b044a48640678021070603d41899108802303d400c80010746001c1a08011019e15bc1cf801b060a0c4c2b2802b008e442200dc8a50002006400982bf00d6001c1a08011019e16741cf80ff005a1f6496e80830802009a000c007003600040128019114a0fc453c8023004f0d0c00980030042034c26740258b3e159c0224023914a0cfc1a1834102d206b400c8289062654bc27b8079096612c41d2804900be19441b185811851006e0008019114a0da41f28827002629e429484cf000601740034001914a000453c40198036006400e88a50586004c2ce86710941006e0038019003a0ce419f803700ae326200cc007114a006c00c8343068206b4009859d0cda0afc00582250446033c010826b09420b7488b859d1ffa435c471802f0aae21b2010c013000611ec267401b914a004c15f809b006d00664528013057e06b42b4827d00060a5c00c8563000e002c02d834106860c141128a8d0dce09d41db842c8033229400982bf00de229400c801382b2001a008c2230015003685e801d237d000e0088151001a009420c800305d60c845aa84c509ba13345c09191231e2db41cb8230800700440a8800706860c24009801b00060084133839f00e6466c0ce889309d64a840a3837b01510086003830900060bdc00680250022054422f81a680070044006808f004a000a00dc013000e0c24006870d004a004401082f7048a04dc35094e310fa20241cb87a31d5e10241574013800e00340128011067e004c00d85bd0042091415b84cd25a215c42bb82d5042900865aa84db16e1006e13b80f116cd004e0088013011e006a009c013003709dc0038343002200342de858304ce01cc10a82b70aee527417c4013802200345aa84db16c6009401a91b2801b00440d08151000e008c050800d00c2009c8d48013236d003600881510142008c0d08007067e002c01b8067001a006c8d480bd0027004c3a183090eaa00c48b284db0121006e8ce8070801b001c19f80370016176404c801102a202840d08343001a01b426687551016486482c801b00760e1c0108c9d19321a7410a401180a2001c01c800b060e004407a88dd146d0146003806900a2098c18a82ea80a301a40038087062a2b2c0438089000e0cfc18a80690022002c8ce8b61004a014402a8081042a15dc0b24089800e01440348087062a0c1c5a3800b0e1a00940088b8102761a8404a8b610112132404982f3200a12a40f78067072e328c07a8128810f001c028808700d229ec1848a6d14ea1b0c5338a59011a1a8409d870d004a004404ac40904920e5c1d183a106b612a4262913a811b009404b408780d229ec01280970d4e001c0088343073e224c275807309760dec1f34069804a014400886b70b6648bc034915d098a021c53a832123221372043c06922ba1adc2288081898a081a034c02500a216cc0038263060e0bdc34c896d05f10146003833f034a008c1318025062a0c1c17582f70b660adc028850d10c220d42f3805504290146262820708b5004600380610022008c13b82630b7a0c5418382eb05ee1a641bc84d905f1004603081a50102004401c8a710e1a16f404f86bd00d2014426284eb15ca29ea028c0390b7a0694386809f0d7a01a4003834300a201cc53d83210b6602fc8c7407381f2224a028c039042a014420a8a5880a3085424c8a728023001c18a801100a22db48fb8b6280a300443868007060e0cfc18a81a500c20d0c2de809f0d7a01445b0808916824c349fb8cad0d32) (q (ReplayFast.packedGroup 3 0x484005804b001a005c001801f058a026415090fd15a20304215400d808614a2004c0050006019c019827904da0d9402586831a6d001e00086650022001c03a80150015001e008868f05aa00340028085000e002c19081b10d060272002c009000a048407b811b000215bc1c287e900fa29e2004c00501ea010c135800100ea002c025855f11820c4c29c834b09ee0fbc1e28b9700f630f2002c0a5000a0004033806f006600241c2807504a6272c2a7826b000e01f40d88313001e1e843b18175261206342e3400980ce00cc0028001002601dc03a804b0016272c129826b03620c4c3d08bc100fe01ec004801f0032) (ReplayFast.packedGroup 0 0x9a00dc026800500ce00cc00080070012010c03a811b01ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30917 : (runProg 6 (evenMask 217) (s30917,get4 s30917 0) p30917).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1.H1 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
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
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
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
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h48 h70 h76 h82 h84 h86 h88 h94 h100 h104 h106 h108 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s30917 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3735,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1071 u86 86),Z4817,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2015,Z5980,Z2015,Z2015⟩,⟨(R u113 Z2943 113),(R Z7105 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3996,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1311 u30 30),Z5119,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2212 u47 47),(R Z6488 u118 118),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3108,(R Z7380 u104 104),Z3108,Z3108⟩⟩,⟨⟨Z512,Z4326,Z512,Z512⟩,⟨Z1490,(R Z5290 u84 84),Z1490,Z1490⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6812,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3266 63),Z7646,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4528 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1817,Z5580,Z1817,Z1817⟩,⟨(R Z2672 u36 36),(R Z6972 u70 70),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3536,(R Z7778 u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3794,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1159 88),(R Z4852 u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u48 Z2050 48),(R (R Z6076 u70 70) u104 104),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2981,Z7136,Z2981,Z2981⟩⟩,⟨⟨(R u15 Z320 15),Z4040,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1364,Z5169,Z1364,Z1364⟩,⟨Z2305,Z6616,Z2305,Z2305⟩,⟨(R u63 Z3140 63),Z7433,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u76 Z602 76),Z4368,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u94 (R Z1551 u86 86) 94),(R Z5424 u106 106),(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R u113 Z2529 113),Z6870,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3318,Z7674,Z3318,Z3318⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z4628,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1900,(R Z5690 u106 106),Z1900,Z1900⟩,⟨(R u113 Z2739 113),(R Z6998 u70 70),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3587,(R Z7806 u118 118),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3848,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z4884 u106 106),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2131 u106 106),Z6156,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3015 u106 106),(R Z7164 u108 108),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R Z378 u24 24),Z4156,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1395,(R Z5227 u84 84),Z1395,Z1395⟩,⟨Z2345,(R Z6696 u118 118),Z2345,Z2345⟩,⟨(R Z3201 u30 30),(R Z7484 u118 118),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z647 79),Z4419,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u94 (R u88 Z1646 88) 94),Z5523,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u49 Z2547 49),(R Z6895 u70 70),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3392,(R Z7736 u108 108),Z3392,Z3392⟩⟩,⟨⟨(R u22 (R u18 Z882 18) 22),Z4692,(R u22 (R u18 Z882 18) 22),(R u22 (R u18 Z882 18) 22)⟩,⟨Z1927,(R Z5797 u106 106),Z1927,Z1927⟩,⟨(R u63 Z2820 63),(R (R Z7018 u70 70) u104 104),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3633,(R Z7829 u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3877,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1282,(R (R Z5066 u84 84) u106 106),Z1282,Z1282⟩,⟨Z2149,Z6304,Z2149,Z2149⟩,⟨(R u127 Z3063 127),(R Z7338 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z455,(R Z4220 u84 84),Z455,Z455⟩,⟨(R u76 Z1432 76),(R Z5259 u84 84),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u48 Z2364 48),Z6745,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u127 Z3248 127),Z7601,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u94 Z703 94),Z4470,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R Z1735 u36 36),Z5558,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2623 113),(R Z6936 u70 70),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3464,(R Z7753 u104 104),Z3464,Z3464⟩⟩,⟨⟨(R u18 Z974 18),(R Z4770 u84 84),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1943,Z5829,Z1943,Z1943⟩,⟨Z2870,(R (R Z7034 u70 70) u118 118),Z2870,Z2870⟩,⟨Z3682,(R (R Z7848 u108 108) u118 118),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3758,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u22 (R u18 Z1082 18) 22),Z4821,(R u22 (R u18 Z1082 18) 22),(R u22 (R u18 Z1082 18) 22)⟩,⟨(R Z2027 u104 104),Z6008,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2953 113),Z7112,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z238 65),Z4004,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u94 Z1320 94),(R Z5131 u106 106),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R Z2236 u108 108),Z6548,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3118 u108 108),(R Z7389 u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4340,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u94 Z1530 94),(R (R Z5295 u84 84) u106 106),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z6824 u108 108),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z7650 u118 118),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4548,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1860 100),Z5599,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u100 Z2681 100),(R Z6976 u70 70),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3553,Z7783,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3810,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1167,Z4868,Z1167,Z1167⟩,⟨Z2087,(R Z6092 u70 70),Z2087,Z2087⟩,⟨Z2988,Z7144,Z2988,Z2988⟩⟩,⟨⟨(R u79 Z335 79),Z4048,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1371,(R Z5176 u106 106),Z1371,Z1371⟩,⟨(R Z2319 u47 47),(R (R Z6636 u104 104) u108 108),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3154 127),(R (R Z7469 u104 104) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u76 Z612 76),Z4378,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5473,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2533 113),(R Z6877 u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3325,(R Z7679 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4642,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1907,Z5723,Z1907,Z1907⟩,⟨(R Z2750 u118 118),(R (R Z7002 u70 70) u104 104),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3594,(R Z7813 u118 118),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3858,(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z1247,Z4891,Z1247,Z1247⟩,⟨Z2137,Z6248,Z2137,Z2137⟩,⟨(R u63 Z3024 63),Z7169,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4172,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1401,(R Z5233 u84 84),Z1401,Z1401⟩,⟨(R u48 Z2350 48),(R Z6715 u70 70),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u94 Z3210 94),(R Z7488 u118 118),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u79 Z658 79),Z4428,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1659,Z5533,Z1659,Z1659⟩,⟨(R u49 (R u18 Z2551 18) 49),(R (R Z6899 u70 70) u118 118),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3399,(R Z7741 u104 104),Z3399,Z3399⟩⟩,⟨⟨Z925,Z4724,Z925,Z925⟩,⟨Z1931,Z5804,Z1931,Z1931⟩,⟨(R u127 Z2834 127),(R (R Z7022 u70 70) u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3641,(R Z7833 u108 108),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z147,Z3881,Z147,Z147⟩,⟨Z1287,Z5093,Z1287,Z1287⟩,⟨Z2153,Z6348,Z2153,Z2153⟩,⟨Z3080,Z7342,Z3080,Z3080⟩⟩,⟨⟨(R Z480 u12 12),(R Z4232 u84 84),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R Z1442 u84 84),(R Z5266 u84 84),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2368,(R Z6772 u104 104),Z2368,Z2368⟩,⟨(R u127 Z3252 127),(R Z7615 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u94 Z716 94),Z4482,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u100 Z1751 100),Z5563,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2634 113),(R (R Z6941 u70 70) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3489,Z7758,Z3489,Z3489⟩⟩,⟨⟨(R u18 Z985 18),(R Z4776 u84 84),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z5840 u106 106),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R Z2883 u24 24),(R Z7061 u104 104),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3762,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R u22 Z1100 22) u24 24) u30 30),Z4827,(R (R (R u22 Z1100 22) u24 24) u30 30),(R (R (R u22 Z1100 22) u24 24) u30 30)⟩,⟨Z2033,(R Z6032 u70 70),Z2033,Z2033⟩,⟨Z2961,Z7128,Z2961,Z2961⟩⟩,⟨⟨Z262,Z4016,Z262,Z262⟩,⟨(R u94 Z1327 94),(R Z5158 u106 106),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2241,(R Z6576 u104 104),Z2241,Z2241⟩,⟨(R Z3122 u108 108),(R Z7395 u118 118),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z550 79),Z4348,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u94 Z1538 94),(R Z5301 u84 84),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u49 Z2511 49),Z6847,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z7658 u118 118),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4596 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R u100 Z1868 100) u108 108),(R Z5618 u106 106),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u100 Z2690 100),(R (R Z6980 u70 70) u118 118),(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3563,Z7793,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3826,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1216 88),Z4874,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2102,Z6120,Z2102,Z2102⟩,⟨Z2992,(R (R Z7156 u104 104) u118 118),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z344 79),Z4132,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1382,Z5186,Z1382,Z1382⟩,⟨Z2329,(R Z6652 u104 104),Z2329,Z2329⟩,⟨(R u127 Z3165 127),(R Z7473 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4392,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5492 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2537 113),(R Z6883 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3335,(R Z7683 u118 118),Z3335,Z3335⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4656 u106 106),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1918,(R Z5732 u106 106),Z1918,Z1918⟩,⟨Z2767,(R Z7010 u70 70),Z2767,Z2767⟩,⟨Z3614,(R (R Z7818 u104 104) u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3863,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1260 u17 17),Z4897,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2141,(R Z6268 u104 104),Z2141,Z2141⟩,⟨(R u127 Z3045 127),(R Z7300 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4194 u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1409,(R Z5239 u84 84),Z1409,Z1409⟩,⟨Z2354,(R (R Z6724 u70 70) u104 104),Z2354,Z2354⟩,⟨(R u94 Z3219 94),(R Z7576 u118 118),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨Z671,(R Z4444 u106 106),Z671,Z671⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5537,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6920 u70 70),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3420,Z7745,Z3420,Z3420⟩⟩,⟨⟨(R Z943 u17 17),Z4754,(R Z943 u17 17),(R Z943 u17 17)⟩,⟨Z1935,Z5814,Z1935,Z1935⟩,⟨(R u127 Z2846 127),(R Z7026 u70 70),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3649,Z7839,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3915,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1292,Z5107,Z1292,Z1292⟩,⟨Z2157,Z6420,Z2157,Z2157⟩,⟨Z3091,Z7361,Z3091,Z3091⟩⟩,⟨⟨Z484,(R Z4244 u84 84),Z484,Z484⟩,⟨(R Z1470 u30 30),(R Z5279 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2394,(R Z6777 u118 118),Z2394,Z2394⟩,⟨(R u127 Z3257 127),Z7619,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4492,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1786 u36 36),(R Z5567 u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2647,(R Z6959 u70 70),Z2647,Z2647⟩,⟨Z3498,(R Z7762 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u22 Z1025 22),(R Z4783 u84 84),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),(R Z5845 u106 106),(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨(R u88 Z2903 88),(R Z7077 u108 108),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3767,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1153 u24 24),(R Z4842 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2040,(R Z6052 u70 70),Z2040,Z2040⟩,⟨Z2976,(R Z7132 u108 108),Z2976,Z2976⟩⟩,⟨⟨Z269,(R Z4024 u106 106),Z269,Z269⟩,⟨Z1341,Z5163,Z1341,Z1341⟩,⟨(R u48 Z2254 48),Z6600,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u63 Z3128 63),(R Z7427 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4360,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u94 (R Z1547 u86 86) 94),(R Z5310 u84 84),(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨(R u113 Z2525 113),(R Z6863 u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3295 127),(R Z7670 u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4616,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1873,Z5630,Z1873,Z1873⟩,⟨(R u49 Z2707 49),(R (R Z6994 u70 70) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3579,(R Z7800 u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3831,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z4880,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2122,Z6140,Z2122,Z2122⟩,⟨Z3006,Z7160,Z3006,Z3006⟩⟩,⟨⟨Z366,Z4140,Z366,Z366⟩,⟨Z1390,(R Z5220 u84 84),Z1390,Z1390⟩,⟨Z2341,Z6672,Z2341,Z2341⟩,⟨Z3194,(R Z7480 u108 108),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z622 15),Z4404,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1629 u30 30),Z5515,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2543 49),(R Z6889 u70 70),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3353,(R Z7687 u118 118),Z3353,Z3353⟩⟩,⟨⟨(R u22 (R u18 Z875 18) 22),(R Z4672 u106 106),(R u22 (R u18 Z875 18) 22),(R u22 (R u18 Z875 18) 22)⟩,⟨Z1923,Z5793,Z1923,Z1923⟩,⟨Z2774,(R (R Z7014 u70 70) u118 118),Z2774,Z2774⟩,⟨Z3618,(R (R Z7824 u104 104) u108 108),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3873,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1265,(R Z5059 u84 84),Z1265,Z1265⟩,⟨Z2145,Z6284,Z2145,Z2145⟩,⟨(R u127 Z3056 127),(R Z7325 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4206 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u76 Z1423 76),(R Z5249 u84 84),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u48 Z2360 48),(R (R Z6729 u70 70) u118 118),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u63 Z3234 63),(R Z7595 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z694 u30 30),Z4460,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5552 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2598 49),(R (R Z6930 u70 70) u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3456,(R (R Z7749 u104 104) u108 108),Z3456,Z3456⟩⟩,⟨⟨(R Z967 u84 84),(R Z4761 u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1939,(R Z5821 u106 106),Z1939,Z1939⟩,⟨(R u127 Z2852 127),(R (R Z7030 u70 70) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3665,(R (R Z7844 u108 108) u118 118),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R Z3984 u84 84),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R u18 Z1302 18),Z5113,(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2191,(R Z6444 u118 118),Z2191,Z2191⟩,⟨Z3096,(R Z7375 u118 118),Z3096,Z3096⟩⟩,⟨⟨(R u76 Z496 76),Z4314,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u94 Z1480 94),(R Z5284 u84 84),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R Z2398 u112 112),Z6789,(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u127 Z3261 127),(R Z7626 u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z738 15),Z4508,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u100 Z1797 100),Z5574,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2668 u36 36),(R Z6965 u70 70),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3512,Z7767,Z3512,Z3512⟩⟩,⟨⟨Z1064,(R Z4806 u106 106),Z1064,Z1064⟩,⟨Z1990,(R Z5852 u106 106),Z1990,Z1990⟩,⟨(R u49 Z2921 49),Z7098,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3738,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1072 u86 86),Z4818,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2022,Z5984,Z2022,Z2022⟩,⟨(R u113 Z2946 113),Z7106,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3998,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u94 Z1315 94),(R Z5120 u106 106),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R Z2214 u47 47),Z6492,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3110,(R (R Z7381 u104 104) u118 118),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z524 15),Z4334,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1499,(R Z5291 u84 84),Z1499,Z1499⟩,⟨(R u48 Z2465 48),(R Z6816 u118 118),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7647 u108 108),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4532,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u100 Z1847 100),Z5584,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R Z2673 u36 36),(R Z6973 u70 70),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3538,(R Z7779 u104 104),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3797,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1161 88),Z4856,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2053 u36 36),(R Z6080 u70 70),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2984,Z7139,Z2984,Z2984⟩⟩,⟨⟨(R u79 Z328 79),Z4042,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1366,(R Z5172 u106 106),Z1366,Z1366⟩,⟨(R Z2316 u47 47),(R Z6624 u118 118),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u127 Z3151 127),(R Z7451 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u76 Z603 76),Z4370,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u94 (R Z1552 u86 86) 94),Z5429,(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨(R u113 Z2530 113),Z6873,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3319,(R Z7676 u118 118),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z766 15),Z4632,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1901,Z5717,Z1901,Z1901⟩,⟨(R u113 Z2743 113),(R (R Z6999 u70 70) u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3589,Z7807,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3849,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z4886 u106 106),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R Z2133 u106 106),(R Z6164 u118 118),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3016 u106 106),(R (R Z7165 u108 108) u118 118),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R Z379 u24 24),Z4160,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1396,(R (R Z5228 u84 84) u106 106),Z1396,Z1396⟩,⟨Z2347,(R Z6704 u118 118),Z2347,Z2347⟩,⟨(R Z3202 u30 30),Z7485,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u79 Z648 79),Z4420,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u94 (R u88 Z1647 88) 94),Z5529,(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R (R Z6896 u70 70) u108 108),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3393,Z7737,Z3393,Z3393⟩⟩,⟨⟨(R u18 (R Z888 u17 17) 18),Z4700,(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z1928,(R Z5799 u106 106),Z1928,Z1928⟩,⟨(R u63 Z2821 63),(R (R Z7019 u70 70) u104 104),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3635,(R (R Z7830 u104 104) u118 118),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3878,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1283,(R Z5070 u84 84),Z1283,Z1283⟩,⟨Z2150,(R Z6324 u104 104),Z2150,Z2150⟩,⟨Z3068,Z7339,Z3068,Z3068⟩⟩,⟨⟨Z459,(R Z4222 u84 84),Z459,Z459⟩,⟨Z1433,(R Z5260 u84 84),Z1433,Z1433⟩,⟨Z2365,(R Z6746 u118 118),Z2365,Z2365⟩,⟨(R u127 Z3249 127),Z7604,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u94 Z707 94),Z4472,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R Z1736 u36 36),(R Z5559 u106 106),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2624 113),(R Z6937 u70 70),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3465,(R Z7754 u108 108),Z3465,Z3465⟩⟩,⟨⟨Z979,(R Z4771 u84 84),Z979,Z979⟩,⟨Z1944,Z5835,Z1944,Z1944⟩,⟨Z2871,(R Z7035 u70 70),Z2871,Z2871⟩,⟨Z3683,Z7850,Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3759,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u22 (R u18 Z1083 18) 22),Z4823,(R u22 (R u18 Z1083 18) 22),(R u22 (R u18 Z1083 18) 22)⟩,⟨(R Z2028 u104 104),(R Z6012 u108 108),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2955 113),(R Z7113 u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4006,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u94 Z1321 94),Z5139,(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨(R Z2237 u108 108),(R Z6552 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3119,(R (R Z7390 u108 108) u118 118),Z3119,Z3119⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4342 u106 106),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u94 Z1532 94),(R (R Z5296 u84 84) u106 106),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u48 (R Z2478 u47 47) 48),Z6826,(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨(R u63 Z3271 63),Z7651,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4552,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),Z5600,(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨Z2684,(R (R Z6977 u70 70) u108 108),Z2684,Z2684⟩,⟨Z3555,Z7786,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3813,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1168,(R Z4869 u106 106),Z1168,Z1168⟩,⟨Z2089,(R (R Z6096 u70 70) u118 118),Z2089,Z2089⟩,⟨Z2989,Z7146,Z2989,Z2989⟩⟩,⟨⟨(R u79 Z340 79),(R Z4122 u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1375,(R Z5177 u106 106),Z1375,Z1375⟩,⟨Z2326,(R Z6640 u104 104),Z2326,Z2326⟩,⟨(R u127 Z3162 127),(R Z7470 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4380,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5474 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2534 113),Z6878,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3326,(R (R Z7680 u108 108) u118 118),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z786 79),Z4644,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1911,(R Z5725 u106 106),Z1911,Z1911⟩,⟨(R u22 Z2757 22),(R (R Z7004 u70 70) u108 108),(R u22 Z2757 22),(R u22 Z2757 22)⟩,⟨Z3595,Z7814,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z88,Z3860,Z88,Z88⟩,⟨Z1248,Z4892,Z1248,Z1248⟩,⟨Z2138,Z6256,Z2138,Z2138⟩,⟨(R u63 Z3025 63),Z7171,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4180,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1403,(R Z5234 u84 84),Z1403,Z1403⟩,⟨(R u48 Z2351 48),(R Z6716 u70 70),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u94 Z3213 94),Z7569,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u79 Z659 79),Z4436,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5534,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2569 113),(R Z6900 u70 70),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3412,Z7742,Z3412,Z3412⟩⟩,⟨⟨Z926,Z4728,Z926,Z926⟩,⟨Z1932,Z5805,Z1932,Z1932⟩,⟨(R u127 Z2837 127),(R Z7023 u70 70),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3642,(R (R Z7835 u108 108) u118 118),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3884,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1288,(R Z5095 u106 106),Z1288,Z1288⟩,⟨Z2154,Z6404,Z2154,Z2154⟩,⟨Z3085,(R Z7355 u104 104),Z3085,Z3085⟩⟩,⟨⟨(R Z481 u12 12),(R Z4234 u84 84),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1447,(R Z5267 u84 84),Z1447,Z1447⟩,⟨Z2382,(R Z6774 u108 108),Z2382,Z2382⟩,⟨(R u127 Z3253 127),(R (R Z7616 u104 104) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z719 u70 70),Z4484,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R Z1763 u106 106),Z5564,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2635 113),(R Z6942 u70 70),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3493,(R Z7759 u108 108),Z3493,Z3493⟩⟩,⟨⟨(R u18 Z986 18),(R (R Z4777 u84 84) u106 106),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),(R Z5841 u106 106),(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨(R Z2884 u24 24),(R Z7063 u108 108),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1129,Z4829,Z1129,Z1129⟩,⟨Z2034,(R Z6038 u70 70),Z2034,Z2034⟩,⟨Z2965,Z7129,Z2965,Z2965⟩⟩,⟨⟨(R u22 Z263 22),Z4018,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1330,Z5159,Z1330,Z1330⟩,⟨(R u48 Z2243 48),Z6580,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3123 u108 108),Z7396,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z551 79),Z4350,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u94 Z1539 94),(R Z5302 u84 84),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u49 Z2515 49),(R Z6849 u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3291 127),(R Z7665 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4600,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),Z5619,(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨(R Z2695 u84 84),(R Z6981 u70 70),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3572,(R Z7796 u118 118),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3827,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u88 Z1217 88),Z4875,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2107,Z6124,Z2107,Z2107⟩,⟨Z2995,(R Z7157 u104 104),Z2995,Z2995⟩⟩,⟨⟨(R u79 Z346 79),Z4134,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1387,Z5192,Z1387,Z1387⟩,⟨Z2330,(R Z6656 u108 108),Z2330,Z2330⟩,⟨(R u127 Z3166 127),Z7475,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),(R Z4396 u106 106),(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5493 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2538 113),(R Z6885 u70 70),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3341,Z7684,Z3341,Z3341⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4662 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1919,(R Z5735 u106 106),Z1919,Z1919⟩,⟨(R u22 Z2768 22),(R (R Z7011 u70 70) u108 108),(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3615,(R Z7819 u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3864,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1261 u17 17),Z4901,(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨Z2142,Z6272,Z2142,Z2142⟩,⟨(R u127 Z3049 127),Z7303,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4198 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1412,(R Z5241 u84 84),Z1412,Z1412⟩,⟨Z2355,(R (R Z6726 u70 70) u108 108),Z2355,Z2355⟩,⟨(R u94 Z3222 94),Z7588,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨Z689,Z4448,Z689,Z689⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5539,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2594,(R (R Z6925 u70 70) u104 104),Z2594,Z2594⟩,⟨Z3451,(R Z7746 u118 118),Z3451,Z3451⟩⟩,⟨⟨(R Z964 u84 84),Z4757,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1936,(R Z5817 u106 106),Z1936,Z1936⟩,⟨(R u127 Z2847 127),(R (R Z7027 u70 70) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3651,Z7841,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3978,(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨(R u18 Z1296 18),(R Z5108 u106 106),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2158,(R Z6424 u104 104),Z2158,Z2158⟩,⟨Z3092,(R Z7363 u104 104),Z3092,Z3092⟩⟩,⟨⟨(R Z485 u12 12),(R Z4246 u84 84),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R Z1471 u30 30),(R Z5280 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2395 u106 106) u112 112),Z6778,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u127 Z3258 127),(R Z7621 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4496,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1788 u36 36),(R Z5569 u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2656,(R Z6961 u70 70),Z2656,Z2656⟩,⟨Z3500,(R Z7764 u118 118),Z3500,Z3500⟩⟩,⟨⟨(R u22 Z1031 22),Z4799,(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z1977,(R Z5846 u106 106),Z1977,Z1977⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z7080 u118 118),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3771,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1154 u24 24),Z4847,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u48 Z2044 48),(R Z6064 u70 70),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2977,Z7133,Z2977,Z2977⟩⟩,⟨⟨Z300,Z4028,Z300,Z300⟩,⟨Z1343,Z5164,Z1343,Z1343⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z6604 u104 104),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u63 Z3136 63),Z7430,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u76 Z593 76),Z4362,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u94 (R Z1548 u86 86) 94),(R Z5311 u84 84),(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨(R u113 Z2526 113),(R Z6866 u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3297 127),(R (R Z7671 u104 104) u118 118),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z758,Z4620,Z758,Z758⟩,⟨Z1894,(R Z5635 u106 106),Z1894,Z1894⟩,⟨(R u49 Z2717 49),(R Z6995 u70 70),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3582,(R (R Z7801 u104 104) u118 118),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3832,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z4881,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2125,(R Z6144 u104 104),Z2125,Z2125⟩,⟨(R Z3012 u106 106),(R Z7161 u118 118),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R Z374 u24 24),Z4144,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1392,(R Z5222 u84 84),Z1392,Z1392⟩,⟨Z2342,(R Z6676 u108 108),Z2342,Z2342⟩,⟨Z3198,(R (R Z7481 u108 108) u118 118),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z634 15),Z4412,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5519,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2544 49),(R Z6891 u70 70),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3357,Z7733,Z3357,Z3357⟩⟩,⟨⟨(R u22 (R u18 Z876 18) 22),Z4676,(R u22 (R u18 Z876 18) 22),(R u22 (R u18 Z876 18) 22)⟩,⟨Z1924,Z5794,Z1924,Z1924⟩,⟨Z2806,(R Z7015 u70 70),Z2806,Z2806⟩,⟨Z3619,(R (R (R Z7825 u104 104) u108 108) u118 118),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3874,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1267,(R Z5060 u84 84),Z1267,Z1267⟩,⟨Z2146,(R Z6286 u118 118),Z2146,Z2146⟩,⟨(R u127 Z3057 127),(R Z7330 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4208 u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u76 Z1426 76),(R Z5252 u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u48 Z2361 48),(R Z6730 u70 70),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u63 Z3237 63),Z7596,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z695 u30 30),Z4462,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1712,Z5554,Z1712,Z1712⟩,⟨(R u49 Z2610 49),(R Z6931 u70 70),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3458,(R Z7750 u104 104),Z3458,Z3458⟩⟩,⟨⟨Z969,Z4763,Z969,Z969⟩,⟨Z1940,(R Z5822 u106 106),Z1940,Z1940⟩,⟨Z2855,(R Z7031 u70 70),Z2855,Z2855⟩,⟨Z3668,(R Z7845 u108 108),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z194,Z3990,Z194,Z194⟩,⟨(R u18 Z1303 18),Z5114,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2193,Z6448,Z2193,Z2193⟩,⟨Z3099,(R Z7377 u104 104),Z3099,Z3099⟩⟩,⟨⟨(R u76 Z497 76),Z4318,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u94 Z1481 94),(R (R Z5285 u84 84) u106 106),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R (R Z2400 u106 106) u112 112),(R Z6791 u118 118),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨(R u127 Z3263 127),(R Z7632 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4512,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u100 Z1798 100),Z5575,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2669,(R (R Z6966 u70 70) u108 108),Z2669,Z2669⟩,⟨Z3515,(R Z7768 u118 118),Z3515,Z3515⟩⟩,⟨⟨Z1065,Z4813,Z1065,Z1065⟩,⟨(R Z1999 u47 47),(R Z5956 u70 70),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u49 Z2927 49),(R Z7100 u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3739,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1074 u86 86),(R Z4819 u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2024 u104 104),Z5996,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2947 113),Z7108,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4000,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1317,Z5125,Z1317,Z1317⟩,⟨Z2229,Z6536,Z2229,Z2229⟩,⟨Z3112,(R Z7382 u104 104),Z3112,Z3112⟩⟩,⟨⟨(R u15 Z530 15),Z4336,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u94 Z1527 94),(R (R Z5292 u84 84) u106 106),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u48 (R Z2475 u47 47) 48),Z6817,(R u48 (R Z2475 u47 47) 48),(R u48 (R Z2475 u47 47) 48)⟩,⟨(R u63 Z3268 63),Z7648,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4536,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1848 100),Z5585,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2678,(R Z6974 u70 70),Z2678,Z2678⟩,⟨Z3539,(R Z7781 u104 104),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3799,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1162 88),Z4857,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2083,(R (R Z6084 u70 70) u108 108),Z2083,Z2083⟩,⟨Z2986,(R Z7140 u108 108),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z331 79),Z4044,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1369,(R Z5173 u106 106),Z1369,Z1369⟩,⟨(R Z2317 u47 47),Z6628,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u127 Z3152 127),Z7452,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u76 Z605 76),Z4374,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5447 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2531 113),(R Z6875 u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3320,Z7677,Z3320,Z3320⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z4638,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1905,(R Z5718 u106 106),Z1905,Z1905⟩,⟨(R u113 Z2744 113),(R Z7000 u70 70),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3591,(R (R Z7810 u108 108) u118 118),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1235,(R Z4887 u106 106),Z1235,Z1235⟩,⟨(R Z2134 u106 106),Z6168,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3017 u106 106),(R Z7166 u108 108),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z4164 u106 106),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1398,(R Z5229 u84 84),Z1398,Z1398⟩,⟨Z2348,(R Z6712 u118 118),Z2348,Z2348⟩,⟨(R Z3203 u30 30),(R Z7486 u118 118),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u79 Z656 79),Z4422,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u88 Z1649 88),Z5530,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2549 49),(R Z6897 u70 70),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3395,(R Z7739 u118 118),Z3395,Z3395⟩⟩,⟨⟨Z917,Z4704,Z917,Z917⟩,⟨Z1929,(R Z5800 u106 106),Z1929,Z1929⟩,⟨(R u63 Z2823 63),(R (R (R Z7020 u70 70) u104 104) u118 118),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3637,(R Z7831 u104 104),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z139,Z3879,Z139,Z139⟩,⟨Z1285,(R Z5071 u84 84),Z1285,Z1285⟩,⟨Z2151,(R Z6332 u108 108),Z2151,Z2151⟩,⟨Z3071,Z7340,Z3071,Z3071⟩⟩,⟨⟨Z466,(R Z4224 u84 84),Z466,Z466⟩,⟨(R u76 Z1436 76),(R (R Z5261 u84 84) u106 106),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2366,Z6764,Z2366,Z2366⟩,⟨(R u127 Z3250 127),(R Z7612 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u94 Z709 94),Z4478,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1737,Z5560,Z1737,Z1737⟩,⟨(R u113 Z2632 113),(R Z6938 u70 70),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3467,Z7755,Z3467,Z3467⟩⟩,⟨⟨Z980,(R Z4773 u84 84),Z980,Z980⟩,⟨Z1955,Z5836,Z1955,Z1955⟩,⟨(R Z2881 u24 24),(R (R Z7036 u70 70) u118 118),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3684,(R Z7851 u118 118),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3760,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u22 Z1086 22),Z4824,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2029,(R Z6024 u118 118),Z2029,Z2029⟩,⟨(R u113 Z2956 113),(R Z7116 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z244 u70 70),Z4008,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1324,Z5146,Z1324,Z1324⟩,⟨(R Z2238 u108 108),(R Z6564 u118 118),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3120 u108 108),(R Z7391 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4344 u106 106),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u94 Z1533 94),(R (R Z5297 u84 84) u106 106),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u48 (R Z2479 u47 47) 48),(R Z6827 u118 118),(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7653 u104 104),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4592,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z5606,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R u100 Z2685 100),(R Z6978 u70 70),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3559,(R (R Z7789 u108 108) u118 118),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z35,Z3816,Z35,Z35⟩,⟨Z1171,Z4870,Z1171,Z1171⟩,⟨Z2093,(R Z6100 u70 70),Z2093,Z2093⟩,⟨Z2990,(R (R Z7153 u104 104) u108 108),Z2990,Z2990⟩⟩,⟨⟨(R u79 Z341 79),(R Z4124 u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1376,Z5181,Z1376,Z1376⟩,⟨Z2327,(R (R Z6645 u104 104) u118 118),Z2327,Z2327⟩,⟨(R u127 Z3163 127),(R Z7471 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4388,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5481 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2535 113),(R Z6881 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3327,(R Z7681 u108 108),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z787 79),Z4648,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1912,Z5729,Z1912,Z1912⟩,⟨(R u22 Z2763 22),(R (R Z7007 u70 70) u118 118),(R u22 Z2763 22),(R u22 Z2763 22)⟩,⟨Z3596,(R Z7815 u118 118),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3861,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1256 u17 17),Z4895,(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z2139,Z6260,Z2139,Z2139⟩,⟨(R u63 Z3037 63),(R Z7172 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4184,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1405,(R Z5236 u84 84),Z1405,Z1405⟩,⟨(R u48 Z2352 48),(R Z6718 u70 70),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3215,(R Z7571 u104 104),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z660 79),Z4438,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5535 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2570 113),(R Z6917 u70 70),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3417,(R Z7743 u108 108),Z3417,Z3417⟩⟩,⟨⟨(R Z940 u17 17),Z4732,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1933,Z5808,Z1933,Z1933⟩,⟨(R u127 Z2840 127),(R Z7024 u70 70),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3644,(R Z7836 u108 108),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3885,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u18 Z1290 18),Z5103,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2155,Z6412,Z2155,Z2155⟩,⟨Z3086,(R Z7357 u108 108),Z3086,Z3086⟩⟩,⟨⟨(R Z482 u12 12),(R Z4236 u84 84),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R Z1468 u30 30),(R Z5277 u84 84),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨Z2383,Z6775,Z2383,Z2383⟩,⟨(R u127 Z3254 127),(R Z7617 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4488 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1765,Z5565,Z1765,Z1765⟩,⟨(R u113 Z2636 113),(R Z6943 u70 70),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3495,(R Z7760 u108 108),Z3495,Z3495⟩⟩,⟨⟨(R Z995 u24 24),(R Z4781 u84 84),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),(R Z5842 u106 106),(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R Z2885 u24 24),Z7067,(R Z2885 u24 24),(R Z2885 u24 24)⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3764,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1150 u24 24),Z4836,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u48 Z2038 48),(R Z6040 u70 70),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2966,(R Z7130 u104 104),Z2966,Z2966⟩⟩,⟨⟨(R u22 Z264 22),Z4020,(R u22 Z264 22),(R u22 Z264 22)⟩,⟨(R u94 Z1333 94),Z5160,(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2245,(R Z6584 u108 108),Z2245,Z2245⟩,⟨Z3124,(R Z7397 u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z555 79),Z4352,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u94 Z1542 94),(R Z5304 u84 84),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 Z2518 49),(R Z6854 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3292 127),(R Z7667 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4604,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),Z5622,(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨Z2700,(R Z6992 u70 70),Z2700,Z2700⟩,⟨Z3575,(R (R Z7798 u104 104) u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3829,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1218 88),(R Z4876 u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2108,Z6132,Z2108,Z2108⟩,⟨Z3002,(R Z7158 u108 108),Z3002,Z3002⟩⟩,⟨⟨Z349,Z4136,Z349,Z349⟩,⟨Z1388,(R Z5211 u84 84),Z1388,Z1388⟩,⟨Z2339,Z6660,Z2339,Z2339⟩,⟨Z3175,(R Z7477 u118 118),Z3175,Z3175⟩⟩,⟨⟨Z618,Z4400,Z618,Z618⟩,⟨Z1606,Z5510,Z1606,Z1606⟩,⟨(R u113 Z2540 113),(R Z6886 u70 70),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3351,(R Z7685 u118 118),Z3351,Z3351⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4664 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1920,(R Z5789 u106 106),Z1920,Z1920⟩,⟨(R u22 Z2769 22),(R Z7012 u70 70),(R u22 Z2769 22),(R u22 Z2769 22)⟩,⟨Z3616,(R Z7820 u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3866,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1262,Z4902,Z1262,Z1262⟩,⟨Z2143,(R Z6276 u108 108),Z2143,Z2143⟩,⟨(R u127 Z3050 127),Z7304,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4202 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1417 u12 12),(R Z5245 u84 84),(R Z1417 u12 12),(R Z1417 u12 12)⟩,⟨Z2358,(R Z6727 u70 70),Z2358,Z2358⟩,⟨(R Z3224 u118 118),Z7591,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R Z692 u30 30),Z4450,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5540,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2596 49),(R (R Z6927 u70 70) u108 108),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3452,Z7747,Z3452,Z3452⟩⟩,⟨⟨(R Z965 u84 84),Z4759,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1937,(R Z5818 u106 106),Z1937,Z1937⟩,⟨(R u127 Z2849 127),(R (R Z7028 u70 70) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3661,(R Z7842 u118 118),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3980,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨(R u18 Z1297 18),Z5110,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2159,Z6428,Z2159,Z2159⟩,⟨Z3093,(R Z7365 u108 108),Z3093,Z3093⟩⟩,⟨⟨(R u76 Z486 76),(R Z4250 u84 84),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u94 Z1478 94),(R Z5282 u84 84),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R (R Z2396 u106 106) u112 112),Z6781,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u127 Z3259 127),Z7622,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4504,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1789 u36 36),(R Z5570 u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2662,(R Z6962 u70 70),Z2662,Z2662⟩,⟨Z3505,Z7765,Z3505,Z3505⟩⟩,⟨⟨(R u22 Z1032 22),Z4804,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z1978,(R Z5850 u106 106),Z1978,Z1978⟩,⟨Z2912,Z7095,Z2912,Z2912⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3773,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1156 88),Z4850,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u48 Z2045 48),(R Z6068 u70 70),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2978,Z7134,Z2978,Z2978⟩⟩,⟨⟨(R u15 Z308 15),Z4032,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1357,(R Z5165 u106 106),Z1357,Z1357⟩,⟨Z2295,Z6608,Z2295,Z2295⟩,⟨(R u63 Z3137 63),Z7431,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u76 Z594 76),Z4364,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u94 Z1549 94),(R Z5312 u84 84),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u113 Z2527 113),(R (R Z6867 u104 104) u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3299 127),(R Z7672 u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4622 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1896,(R Z5673 u106 106),Z1896,Z1896⟩,⟨(R u49 Z2719 49),(R (R Z6996 u70 70) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3585,(R Z7802 u104 104),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3842,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z4882,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2128,Z6148,Z2128,Z2128⟩,⟨Z3013,Z7162,Z3013,Z3013⟩⟩,⟨⟨(R Z376 u24 24),Z4148,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1393,(R Z5224 u84 84),Z1393,Z1393⟩,⟨Z2343,(R (R Z6684 u108 108) u118 118),Z2343,Z2343⟩,⟨(R Z3199 u30 30),(R Z7482 u108 108),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z645 79),Z4414,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1631 u24 24),Z5520,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z6892 u70 70),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3359,(R Z7734 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u22 (R u18 Z877 18) 22),Z4684,(R u22 (R u18 Z877 18) 22),(R u22 (R u18 Z877 18) 22)⟩,⟨Z1925,Z5795,Z1925,Z1925⟩,⟨(R u63 Z2814 63),(R (R Z7016 u70 70) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3620,(R (R Z7826 u104 104) u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3875,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1273,(R Z5062 u84 84),Z1273,Z1273⟩,⟨Z2147,(R Z6288 u118 118),Z2147,Z2147⟩,⟨(R u127 Z3061 127),Z7333,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4210 u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1427,(R Z5255 u84 84),Z1427,Z1427⟩,⟨(R u48 Z2362 48),Z6738,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u63 Z3238 63),(R Z7598 u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z696 u30 30),Z4466,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z1733 u36 36),Z5556,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2621 113),(R Z6933 u70 70),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3460,(R Z7751 u104 104),Z3460,Z3460⟩⟩,⟨⟨(R u18 Z972 18),Z4765,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1941,Z5825,Z1941,Z1941⟩,⟨Z2859,(R (R Z7032 u70 70) u118 118),Z2859,Z2859⟩,⟨Z3670,(R (R Z7846 u108 108) u118 118),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3992,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1304,Z5116,Z1304,Z1304⟩,⟨Z2197,Z6460,Z2197,Z2197⟩,⟨Z3101,(R (R Z7378 u104 104) u108 108),Z3101,Z3101⟩⟩,⟨⟨(R u76 Z499 76),Z4320,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u94 Z1482 94),(R Z5286 u84 84),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6809,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3264,Z7644,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z742 79),Z4520,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1799 100),Z5578,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2670 u36 36),(R Z6968 u70 70),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3528,(R Z7774 u118 118),Z3528,Z3528⟩⟩,⟨⟨Z1069,Z4814,Z1069,Z1069⟩,⟨(R Z2001 u47 47),Z5960,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u49 Z2932 49),Z7101,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3756,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1075,Z4820,Z1075,Z1075⟩,⟨(R Z2025 u104 104),(R Z6004 u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2952 113),(R Z7111 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4002,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1318,Z5129,Z1318,Z1318⟩,⟨Z2231,Z6540,Z2231,Z2231⟩,⟨Z3115,(R Z7386 u118 118),Z3115,Z3115⟩⟩,⟨⟨(R u15 Z531 15),Z4338,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 Z1529 94),(R (R Z5293 u84 84) u106 106),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u48 (R Z2476 u47 47) 48),(R Z6822 u104 104),(R u48 (R Z2476 u47 47) 48),(R u48 (R Z2476 u47 47) 48)⟩,⟨(R u63 Z3269 63),Z7649,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4544,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1854 100),Z5586,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u100 Z2679 100),(R (R Z6975 u70 70) u104 104),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3542,(R Z7782 u108 108),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3800,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1165 88),Z4858,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2084,(R Z6088 u70 70),Z2084,Z2084⟩,⟨Z2987,Z7141,Z2987,Z2987⟩⟩,⟨⟨(R u79 Z334 79),Z4046,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1370,(R Z5175 u106 106),Z1370,Z1370⟩,⟨(R Z2318 u47 47),(R Z6632 u104 104),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3153 127),(R Z7459 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u76 Z608 76),Z4376,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5457 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2532 113),(R (R Z6876 u108 108) u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3324,(R Z7678 u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z4640,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1906,Z5722,Z1906,Z1906⟩,⟨(R u113 Z2745 113),(R Z7001 u70 70),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3593,(R Z7811 u108 108),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3855,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1236,(R Z4888 u106 106),Z1236,Z1236⟩,⟨Z2135,Z6244,Z2135,Z2135⟩,⟨Z3018,(R Z7168 u118 118),Z3018,Z3018⟩⟩,⟨⟨Z406,Z4168,Z406,Z406⟩,⟨Z1399,(R Z5232 u84 84),Z1399,Z1399⟩,⟨(R u48 Z2349 48),(R Z6713 u70 70),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3209,Z7487,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z657 79),Z4426,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u88 Z1650 88),Z5531,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6898 u70 70),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3397,Z7740,Z3397,Z3397⟩⟩,⟨⟨Z922,Z4708,Z922,Z922⟩,⟨Z1930,(R Z5801 u106 106),Z1930,Z1930⟩,⟨(R u63 Z2826 63),(R (R Z7021 u70 70) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3639,(R (R Z7832 u104 104) u118 118),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z141,Z3880,Z141,Z141⟩,⟨Z1286,Z5088,Z1286,Z1286⟩,⟨Z2152,(R Z6344 u118 118),Z2152,Z2152⟩,⟨Z3079,(R Z7341 u118 118),Z3079,Z3079⟩⟩,⟨⟨Z478,(R (R Z4228 u84 84) u106 106),Z478,Z478⟩,⟨(R u76 Z1439 76),(R Z5265 u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2367,Z6767,Z2367,Z2367⟩,⟨(R u127 Z3251 127),(R (R Z7613 u104 104) u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u94 Z713 94),Z4480,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u100 Z1750 100),Z5561,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2633 113),(R (R Z6939 u70 70) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3488,(R Z7757 u118 118),Z3488,Z3488⟩⟩,⟨⟨(R u18 Z984 18),(R Z4775 u84 84),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5838 u106 106),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R Z2882 u24 24),Z7058,(R Z2882 u24 24),(R Z2882 u24 24)⟩,⟨Z3688,(R Z7852 u118 118),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3761,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u22 (R u18 Z1095 18) 22),Z4825,(R u22 (R u18 Z1095 18) 22),(R u22 (R u18 Z1095 18) 22)⟩,⟨(R u48 Z2032 48),Z6028,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2958 113),Z7117,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u22 Z261 22),Z4014,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u94 Z1326 94),Z5157,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R Z2240 u108 108),Z6568,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3121 u108 108),Z7392,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4346,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u94 Z1536 94),(R Z5300 u84 84),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2509 49),(R Z6843 u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3273 63),Z7656,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4594 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R u100 Z1867 100) u104 104),Z5617,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u100 Z2687 100),(R Z6979 u70 70),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3560,(R Z7790 u108 108),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3823,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1181,Z4873,Z1181,Z1181⟩,⟨Z2095,Z6108,Z2095,Z2095⟩,⟨Z2991,(R Z7155 u104 104),Z2991,Z2991⟩⟩,⟨⟨(R u79 Z343 79),Z4130,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1381,Z5184,Z1381,Z1381⟩,⟨Z2328,(R (R Z6648 u104 104) u118 118),Z2328,Z2328⟩,⟨(R u127 Z3164 127),(R (R Z7472 u104 104) u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4390,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5488 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2536 113),Z6882,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3328,Z7682,Z3328,Z3328⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4652 u106 106),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1913,Z5730,Z1913,Z1913⟩,⟨(R u22 Z2766 22),(R (R Z7009 u70 70) u104 104),(R u22 Z2766 22),(R u22 Z2766 22)⟩,⟨Z3613,(R Z7817 u118 118),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3862,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1259 u17 17),Z4896,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2140,Z6264,Z2140,Z2140⟩,⟨Z3042,Z7295,Z3042,Z3042⟩⟩,⟨⟨(R u65 Z434 65),Z4188,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1407,(R Z5238 u84 84),Z1407,Z1407⟩,⟨Z2353,(R Z6719 u70 70),Z2353,Z2353⟩,⟨(R u94 Z3216 94),Z7572,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨Z669,Z4440,Z669,Z669⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5536,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2575 113),(R Z6919 u70 70),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3418,Z7744,Z3418,Z3418⟩⟩,⟨⟨(R Z941 u17 17),(R Z4751 u84 84),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1934,Z5810,Z1934,Z1934⟩,⟨(R u127 Z2841 127),(R (R Z7025 u70 70) u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3645,(R Z7838 u118 118),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3886,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1291,Z5106,Z1291,Z1291⟩,⟨Z2156,Z6416,Z2156,Z2156⟩,⟨Z3087,Z7359,Z3087,Z3087⟩⟩,⟨⟨(R Z483 u12 12),(R Z4242 u84 84),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R Z1469 u30 30),(R (R Z5278 u84 84) u106 106),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2384,Z6776,Z2384,Z2384⟩,⟨(R u127 Z3255 127),(R Z7618 u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4490,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1783,(R Z5566 u106 106),Z1783,Z1783⟩,⟨Z2645,(R Z6945 u70 70),Z2645,Z2645⟩,⟨Z3496,(R (R Z7761 u108 108) u118 118),Z3496,Z3496⟩⟩,⟨⟨Z1023,(R Z4782 u84 84),Z1023,Z1023⟩,⟨(R (R Z1975 u70 70) u118 118),(R Z5844 u106 106),(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R u88 Z2892 88),Z7072,(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3765,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1151 u24 24),Z4837,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u48 Z2039 48),(R Z6044 u70 70),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2968,Z7131,Z2968,Z2968⟩⟩,⟨⟨(R u22 Z267 22),(R Z4022 u106 106),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R Z1338 u82 82),Z5162,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u48 Z2248 48),(R Z6596 u118 118),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u63 Z3127 63),Z7411,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4358,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u94 Z1545 94),(R Z5305 u84 84),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6861 u118 118),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u127 Z3294 127),(R (R Z7668 u104 104) u108 108),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4612,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1871,Z5623,Z1871,Z1871⟩,⟨(R u49 Z2706 49),(R Z6993 u70 70),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3578,(R Z7799 u104 104),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1228 88),Z4877,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2121,Z6136,Z2121,Z2121⟩,⟨Z3004,Z7159,Z3004,Z3004⟩⟩,⟨⟨Z353,Z4138,Z353,Z353⟩,⟨Z1389,(R (R Z5215 u84 84) u106 106),Z1389,Z1389⟩,⟨Z2340,(R Z6668 u118 118),Z2340,Z2340⟩,⟨Z3177,(R Z7479 u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z621 15),Z4402,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5514 u106 106),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u49 Z2542 49),(R Z6888 u70 70),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3352,Z7686,Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4668 u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1922,Z5790,Z1922,Z1922⟩,⟨(R u22 Z2773 22),(R Z7013 u70 70),(R u22 Z2773 22),(R u22 Z2773 22)⟩,⟨Z3617,(R (R Z7823 u104 104) u108 108),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3868,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1264,Z4903,Z1264,Z1264⟩,⟨Z2144,Z6280,Z2144,Z2144⟩,⟨(R u127 Z3051 127),(R Z7305 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4204 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1420 u12 12),(R Z5246 u84 84),(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨(R u48 Z2359 48),(R Z6728 u70 70),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u63 Z3232 63),(R Z7592 u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z693,Z4452,Z693,Z693⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5551,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2597 49),(R Z6929 u70 70),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3455,(R Z7748 u104 104),Z3455,Z3455⟩⟩,⟨⟨(R Z966 u84 84),Z4760,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1938,(R Z5820 u106 106),Z1938,Z1938⟩,⟨(R u127 Z2850 127),(R (R (R Z7029 u70 70) u108 108) u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3663,(R Z7843 u108 108),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R Z3982 u84 84),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1298,Z5112,Z1298,Z1298⟩,⟨Z2189,(R Z6432 u108 108),Z2189,Z2189⟩,⟨Z3094,(R Z7368 u118 118),Z3094,Z3094⟩⟩,⟨⟨(R u76 Z488 76),(R Z4252 u84 84),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u94 Z1479 94),(R Z5283 u84 84),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6786 u104 104),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3260 127),(R (R Z7625 u108 108) u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4506,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u100 Z1796 100),(R Z5571 u106 106),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2665,(R (R Z6964 u70 70) u104 104),Z2665,Z2665⟩,⟨Z3508,(R Z7766 u118 118),Z3508,Z3508⟩⟩,⟨⟨Z1063,Z4805,Z1063,Z1063⟩,⟨Z1989,(R Z5851 u106 106),Z1989,Z1989⟩,⟨(R u49 Z2920 49),Z7097,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3793,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1158 88),Z4851,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2046,(R Z6072 u70 70),Z2046,Z2046⟩,⟨Z2979,(R Z7135 u118 118),Z2979,Z2979⟩⟩,⟨⟨(R u15 Z309 15),Z4038,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1363,Z5167,Z1363,Z1363⟩,⟨Z2300,(R Z6612 u108 108),Z2300,Z2300⟩,⟨(R u63 Z3138 63),(R Z7432 u118 118),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u76 Z599 76),Z4366,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z5422,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u113 Z2528 113),(R Z6868 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3317,(R Z7673 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z761 15),(R Z4624 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1899,(R Z5688 u106 106),Z1899,Z1899⟩,⟨(R u113 Z2738 113),(R Z6997 u70 70),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3586,Z7804,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3847,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z4883 u106 106),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z2130 u106 106),(R Z6152 u108 108),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3014 u106 106),(R Z7163 u108 108),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R Z377 u24 24),Z4154,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1394,(R Z5226 u84 84),Z1394,Z1394⟩,⟨Z2344,(R Z6688 u108 108),Z2344,Z2344⟩,⟨(R Z3200 u30 30),Z7483,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z646 79),Z4416,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u94 (R u88 Z1643 88) 94),Z5521,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u49 Z2546 49),(R (R Z6894 u70 70) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3380,Z7735,Z3380,Z3380⟩⟩,⟨⟨(R u22 (R u18 Z881 18) 22),Z4688,(R u22 (R u18 Z881 18) 22),(R u22 (R u18 Z881 18) 22)⟩,⟨Z1926,(R Z5796 u106 106),Z1926,Z1926⟩,⟨(R u63 Z2815 63),(R (R (R Z7017 u70 70) u104 104) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3632,(R (R Z7828 u104 104) u118 118),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3876,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1280,(R Z5064 u84 84),Z1280,Z1280⟩,⟨Z2148,Z6292,Z2148,Z2148⟩,⟨(R u127 Z3062 127),(R Z7336 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4212 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u76 Z1430 76),(R Z5256 u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u48 Z2363 48),(R Z6743 u108 108),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u63 (R Z3247 u47 47) 63),Z7599,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R Z697 u30 30),Z4468,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R Z1734 u36 36),Z5557,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2622 113),(R Z6934 u70 70),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3462,(R (R Z7752 u104 104) u118 118),Z3462,Z3462⟩⟩,⟨⟨(R u18 Z973 18),Z4767,(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z1942,Z5826,Z1942,Z1942⟩,⟨Z2860,(R Z7033 u70 70),Z2860,Z2860⟩,⟨Z3680,(R Z7847 u108 108),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3994,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u18 Z1308 18),Z5118,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R Z2210 u47 47),(R Z6476 u108 108),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3106,(R Z7379 u104 104),Z3106,Z3106⟩⟩,⟨⟨(R Z510 u106 106),Z4322,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u94 Z1483 94),(R Z5289 u84 84),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6811 u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3265 63),(R Z7645 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4524,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1800 100),Z5579,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R Z2671 u36 36),(R Z6970 u70 70),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3531,(R (R Z7777 u104 104) u108 108),Z3531,Z3531⟩⟩,⟨⟨(R Z1070 u86 86),Z4815,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2002 u47 47),Z5968,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u113 Z2940 113),(R Z7102 u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3733⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30917 ok30917)
