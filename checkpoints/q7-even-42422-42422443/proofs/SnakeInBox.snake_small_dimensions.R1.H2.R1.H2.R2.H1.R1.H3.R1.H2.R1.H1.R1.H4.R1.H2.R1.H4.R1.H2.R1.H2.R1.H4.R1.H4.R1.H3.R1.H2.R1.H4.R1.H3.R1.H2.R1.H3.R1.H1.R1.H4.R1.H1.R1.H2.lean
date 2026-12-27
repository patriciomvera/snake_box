import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s35720 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440993) (lf 9002839861568947552294) (lf 57349)) (node (lf 1400875) (lf 9150566924451595370512) (lf 1400875) (lf 1400875)) (node (lf 12322920488879339945998) (lf 9150485886046581620800) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139104664576181) (lf 1098989372571549770) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9740205152082650513412) (lf 1116999919636250640) (lf 8707755013380910923826) (lf 9740205152082650513412)) (node (lf 64324987412501) (lf 1008919572671741980) (lf 64324987412501) (lf 64324987412501)) (node (lf 66526963769417) (lf 9150666047623862812768) (lf 66526963769417) (lf 66526963769417)) (node (lf 9298289549712696230074) (lf 7231889363602151653384) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1187977) (lf 837768497676632116) (lf 990907372917112892) (lf 1187977)) (node (lf 67623924949035) (lf 1080973869248479272) (lf 67623924949035) (lf 67623924949035)) (node (lf 942147) (lf 101161445556244) (lf 942147) (lf 942147)) (node (lf 17249018081) (lf 1062926485121302540) (lf 17249018081) (lf 17249018081))) (node (node (lf 221207) (lf 864770297587531792) (lf 221207) (lf 221207)) (node (lf 98531217821735768226848834) (lf 7896071253637961613364) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16175177963) (lf 1098983324385181746) (lf 16175177963) (lf 16175177963)) (node (lf 3309875) (lf 93462515236884) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1597575) (lf 3244397) (lf 909818390100131878) (lf 1597575)) (node (lf 15906201741) (lf 138546786926620) (lf 15906201741) (lf 15906201741)) (node (lf 15101141137) (lf 9150593972437638709312) (lf 15101141137) (lf 15101141137)) (node (lf 8121147479) (lf 129749620613208) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403029131) (lf 123156241842204) (lf 101160975827000) (lf 10403029131)) (node (lf 1499191) (lf 1135043453861691420) (lf 1499191) (lf 1499191)) (node (lf 138003542139083) (lf 1004410478170505224) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067245789) (lf 7231952413996934955016) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1243008891726479364) (lf 1116992774085738550) (lf 9002920942854914785348) (lf 1243008891726479364)) (node (lf 33539064504349) (lf 1117012562409111592) (lf 33539064504349) (lf 33539064504349)) (node (lf 16443613413) (lf 14965997588) (lf 16443613413) (lf 16443613413)) (node (lf 3482023) (lf 7231952416195958210572) (lf 3482023) (lf 3482023))) (node (node (lf 1826967) (lf 1008885487810969616) (lf 1826967) (lf 1826967)) (node (lf 1646665) (lf 9298086853637220974644) (lf 1646665) (lf 1646665)) (node (lf 16175194319) (lf 111057050353724) (lf 16175194319) (lf 16175194319)) (node (lf 3473729) (lf 909828284765110292) (lf 3473729) (lf 3473729)))) (node (node (node (lf 565253) (lf 3424633) (lf 7453367404769078444074) (lf 565253)) (node (lf 96218744414351) (lf 1080962874132037660) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430134419) (lf 9150566955237920948296) (lf 14430134419) (lf 14430134419)) (node (lf 2039929) (lf 630578718649188360) (lf 2039929) (lf 2039929))) (node (node (lf 79174300680324) (lf 109964249595944) (lf 909828285704781880) (lf 79174300680324)) (node (lf 7010591510958326464662) (lf 963869282075574312) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389402717) (lf 1004393985764278284) (lf 8389402717) (lf 8389402717)) (node (lf 2105595) (lf 8117450172732132589576) (lf 2105595) (lf 2105595))) (node (node (lf 14429642887) (lf 1116998271643877440) (lf 9003074066341757288518) (lf 14429642887)) (node (lf 1564859) (lf 8855256906177794457646) (lf 1564859) (lf 1564859)) (node (lf 7584145449) (lf 1004413778718703654) (lf 7584145449) (lf 7584145449)) (node (lf 3277077) (lf 7305793435686459179020) (lf 3277077) (lf 3277077))) (node (node (lf 1400995) (lf 7084369458605781860368) (lf 1400995) (lf 1400995)) (node (lf 1663051) (lf 9150449851752004452406) (lf 1663051) (lf 1663051)) (node (lf 1974509) (lf 107758045659199) (lf 1974509) (lf 1974509)) (node (lf 3375437) (lf 945863679390810132) (lf 3375437) (lf 3375437)))) (node (node (node (lf 10134560903) (lf 3506559) (lf 891810587452342322) (lf 10134560903)) (node (lf 102816485367955) (lf 927847081589604380) (lf 102816485367955) (lf 102816485367955)) (node (lf 65426915254343) (lf 9298239990318203011150) (lf 65426915254343) (lf 65426915254343)) (node (lf 2056315) (lf 945830694041583624) (lf 2056315) (lf 2056315))) (node (node (lf 13892706439) (lf 810743601377476654) (lf 945863679390810172) (lf 13892706439)) (node (lf 11511308765289750364200) (lf 1008908577555300392) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1827035) (lf 105012756414476) (lf 1827035) (lf 1827035)) (node (lf 2105473) (lf 990866690986934280) (lf 2105473) (lf 2105473))) (node (node (lf 12550627467) (lf 1117010368419266646) (lf 12550627467) (lf 12550627467)) (node (lf 581699) (lf 9298276001523035996206) (lf 581699) (lf 581699)) (node (lf 7181262891) (lf 860288695843356722) (lf 7181262891) (lf 7181262891)) (node (lf 3309861) (lf 9002920912068589207564) (lf 3309861) (lf 3309861))) (node (node (lf 127005875298439) (lf 9298023783451228373008) (lf 127005875298439) (lf 127005875298439)) (node (lf 5033730061) (lf 9150449853951027707962) (lf 5033730061) (lf 5033730061)) (node (lf 16443662515) (lf 122608834773062) (lf 16443662515) (lf 16443662515)) (node (lf 3490135) (lf 1098999263142838292) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 90119) (lf 3539297) (lf 91265371176998) (lf 90119)) (node (lf 1342130966965346314) (lf 95660598951964) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 13893197967) (lf 8855365002464456196160) (lf 13893197967) (lf 13893197967)) (node (lf 139104933028021) (lf 122609640079442) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 13490004103) (lf 95668450738204) (lf 8117477217419641045042) (lf 13490004103)) (node (lf 7852204085) (lf 1008923970718318620) (lf 7852204085) (lf 7852204085)) (node (lf 1549304248486510664) (lf 122606687084582) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 70926889558077) (lf 8707628889501600137224) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 1812111379) (lf 1008905283517022260) (lf 1062970465587003452) (lf 1812111379)) (node (lf 102816351084699) (lf 981897974504865832) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990885) (lf 107758515421204) (lf 1990885) (lf 1990885)) (node (lf 17248821441) (lf 747674507984289804) (lf 17248821441) (lf 17248821441))) (node (node (lf 86441664369572614215221262) (lf 1080943082922541072) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 98531217821735768159698950) (lf 9150449850652492824628) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16980517101) (lf 882810542673657912) (lf 16980517101) (lf 16980517101)) (node (lf 3506487) (lf 97860561813524) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1597587) (lf 3408241) (lf 1098969576328855590) (lf 1597587)) (node (lf 25841409253391) (lf 927837185984806940) (lf 25841409253391) (lf 25841409253391)) (node (lf 131955221397648) (lf 9298276011418640646208) (lf 131955221397648) (lf 131955221397648)) (node (lf 7986798679) (lf 134155384815704) (lf 7986798679) (lf 7986798679))) (node (node (lf 13624270987) (lf 136350381572124) (lf 7305793459875714990136) (lf 13624270987)) (node (lf 65424633258023) (lf 864786790262095912) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956933029675210) (lf 1004413776705437704) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224653533) (lf 9002839845076273135624) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1243022086335799300) (lf 963877535123947578) (lf 1062957271447437380) (lf 1243022086335799300)) (node (lf 68723839311925) (lf 1135030259721961512) (lf 68723839311925) (lf 68723839311925)) (node (lf 1892455) (lf 129749620613140) (lf 1892455) (lf 1892455)) (node (lf 3211529) (lf 828739303156154380) (lf 3211529) (lf 3211529))) (node (node (lf 2214830097) (lf 6641611572038928285712) (lf 2214830097) (lf 2214830097)) (node (lf 5973286983) (lf 8855419039062914973748) (lf 5973286983) (lf 5973286983)) (node (lf 16040911055) (lf 14965997628) (lf 16040911055) (lf 16040911055)) (node (lf 3178821) (lf 1062950674377408532) (lf 3178821) (lf 3178821)))) (node (node (node (lf 107761535877253) (lf 3187075) (lf 9002893906963499352106) (lf 107761535877253)) (node (lf 1974447) (lf 864791188308672540) (lf 1974447) (lf 1974447)) (node (lf 14832787653) (lf 9298167929425630068808) (lf 14832787653) (lf 14832787653)) (node (lf 8121131065) (lf 630578720528236552) (lf 8121131065) (lf 8121131065))) (node (node (lf 3154255887) (lf 119859854393384) (lf 945857082723811384) (lf 3154255887)) (node (lf 9076653868811560468630) (lf 1116991671687872552) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12839492374438441861148) (lf 105012756185100) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2105535) (lf 7748524298456525225992) (lf 2105535) (lf 2105535))) (node (node (lf 101165808402568) (lf 1008916280780783688) (lf 1098989367538155594) (lf 101165808402568)) (node (lf 70922862567481) (lf 7896071250339426730030) (lf 70922862567481) (lf 70922862567481)) (node (lf 7583899689) (lf 1004423674323501094) (lf 7583899689) (lf 7583899689)) (node (lf 3473693) (lf 8117450174931155845132) (lf 3473693) (lf 3473693))) (node (node (lf 19596115972) (lf 9150404794865009737744) (lf 19596115972) (lf 19596115972)) (node (lf 6107521035) (lf 8855364996966898057270) (lf 6107521035) (lf 6107521035)) (node (lf 8255348851) (lf 1004423676336767044) (lf 8255348851) (lf 8255348851)) (node (lf 3539277) (lf 1098986069003108372) (lf 3539277) (lf 3539277)))) (node (node (node (lf 13355835527) (lf 89619861667856) (lf 1062947375842558002) (lf 13355835527)) (node (lf 6863008549520194945170) (lf 1080969471201902620) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 103367511432038939215052822) (lf 9298140915524447191126) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8255332411) (lf 1098953083653881864) (lf 8255332411) (lf 8255332411))) (node (node (lf 10035172900632860393480) (lf 878307492130979886) (lf 1098986069003108412) (lf 10035172900632860393480)) (node (lf 12953526455) (lf 900825483422728232) (lf 12953526455) (lf 12953526455)) (node (lf 70925010313305) (lf 1062926485121916940) (lf 70925010313305) (lf 70925010313305)) (node (lf 8658067521) (lf 9003001974662858768392) (lf 8658067521) (lf 8658067521))) (node (node (lf 15944730714125) (lf 1135026965952036954) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630403) (lf 8855256909476329340980) (lf 1630403) (lf 1630403)) (node (lf 15906726059) (lf 882810542271004722) (lf 15906726059) (lf 15906726059)) (node (lf 3309863) (lf 1098955282677694476) (lf 3309863) (lf 3309863))) (node (node (lf 1035927981061849222) (lf 8855337954478412857360) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7315628101) (lf 9150485882748046737466) (lf 7315628101) (lf 7315628101)) (node (lf 16846315699) (lf 1062972120894373958) (lf 16846315699) (lf 16846315699)) (node (lf 3293529) (lf 6789203551122010554406) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 1106053) (lf 3260771) (lf 7305793449980110340134) (lf 1106053)) (node (lf 12550758539) (lf 105557411561500) (lf 12550758539) (lf 12550758539)) (node (lf 8781650092016033906830) (lf 8265105220901695832128) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980549861) (lf 1062972121699680338) (lf 16980549861) (lf 16980549861))) (node (node (lf 900799099506311300) (lf 102265520603164) (lf 9002956961756329164850) (lf 900799099506311300)) (node (lf 64325524299797) (lf 1080983764853276700) (lf 64325524299797) (lf 64325524299797)) (node (lf 67626206978123) (lf 74771018711048) (lf 67626206978123) (lf 67626206978123)) (node (lf 68726792364093) (lf 7305712368694143107080) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 5570453523) (lf 1135006070465912884) (lf 891820484265033796) (lf 5570453523)) (node (lf 855786745484361882) (lf 1135020364117164072) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1990887) (lf 111063492804628) (lf 1990887) (lf 1990887)) (node (lf 3195139) (lf 747674509863337996) (lf 3195139) (lf 3195139))) (node (node (lf 1564833) (lf 810727101253877776) (lf 1564833) (lf 1564833)) (node (lf 127008023060679) (lf 8043681235024925491252) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584211051) (lf 105015709204536) (lf 7584211051) (lf 7584211051)) (node (lf 3391803) (lf 945853783786012692) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409359877) (lf 3539313) (lf 801734198066298922) (lf 1409359877)) (node (lf 11142328850567594852390) (lf 819754091852234780) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 63227757748243) (lf 9150512912042392404040) (lf 63227757748243) (lf 63227757748243)) (node (lf 16712130775) (lf 1099000919389798492) (lf 16712130775) (lf 16712130775))) (node (node (lf 7453250302387237781643) (lf 107214061027368) (lf 8117450199120411656248) (lf 7453250302387237781643)) (node (lf 93696104730989123407757334) (lf 1008901980485435432) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956382669815962) (lf 1004423672310235144) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609606975708) (lf 945830694041911304) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 5838921751) (lf 900827140743299136) (lf 909835982286176326) (lf 5838921751)) (node (lf 11658900736126696767540) (lf 6862999539014284247086) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 16040911047) (lf 1004396186532397094) (lf 16040911047) (lf 16040911047)) (node (lf 3293453) (lf 882782497342455820) (lf 3293453) (lf 3293453))) (node (node (lf 6509830161) (lf 9150368766067990708240) (lf 6509830161) (lf 6509830161)) (node (lf 48933166948361) (lf 9298167918430513791028) (lf 48933166948361) (lf 48933166948361)) (node (lf 1974385) (lf 891820484734795844) (lf 1974385) (lf 1974385)) (node (lf 3342661) (lf 111055640952852) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2617319431) (lf 3416479) (lf 1098971775352111146) (lf 2617319431)) (node (lf 131954281660560) (lf 1135007169977434140) (lf 131954281660560) (lf 131954281660560)) (node (lf 134155184259268) (lf 8043744299713359953998) (lf 134155184259268) (lf 134155184259268)) (node (lf 113643749955258445950812216) (lf 747672307484491784) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5301723143) (lf 131952334995496) (lf 990893079266000952) (lf 5301723143)) (node (lf 66524279136309) (lf 900819985864507432) (lf 66524279136309) (lf 66524279136309)) (node (lf 16980386013) (lf 882782499154460684) (lf 16980386013) (lf 16980386013)) (node (lf 2056383) (lf 9002902895471056437256) (lf 2056383) (lf 2056383))) (node (node (lf 101165808402568) (lf 963883583041880142) (lf 1062970465587003480) (lf 101165808402568)) (node (lf 96718788228421268288241696) (lf 8855337970971087274030) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1621357445350228008) (lf 1099000915765919782) (lf 1621357445350228008) (lf 1621357445350228008)) (node (lf 3408159) (lf 891789697939456012) (lf 3408159) (lf 3408159))) (node (node (lf 30239724216359) (lf 9297996761853464100880) (lf 30239724216359) (lf 30239724216359)) (node (lf 129207314768011) (lf 9150666024534118629430) (lf 129207314768011) (lf 129207314768011)) (node (lf 7986896947) (lf 1098986074036666436) (lf 7986896947) (lf 7986896947)) (node (lf 3490127) (lf 1098987168514752532) (lf 3490127) (lf 3490127)))) (node (node (node (lf 7305658333200028598407) (lf 864780748316999696) (lf 7748515314347014651954) (lf 7305658333200028598407)) (node (lf 8929061901273685835922) (lf 963880277192015900) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1108007568553951430) (lf 9150666042126304673878) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980599019) (lf 7231871349203642138632) (lf 16980599019) (lf 16980599019))) (node (node (lf 1224996691971768328) (lf 1008901984982138926) (lf 990900775847247932) (lf 1224996691971768328)) (node (lf 136902151184565) (lf 1008911876090232872) (lf 136902151184565) (lf 136902151184565)) (node (lf 106390194929471084095537184) (lf 105014500835348) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8657969249) (lf 828739301008375820) (lf 8657969249) (lf 8657969249))) (node (node (lf 51129237020685) (lf 1117015865977405536) (lf 51129237020685) (lf 51129237020685)) (node (lf 1459205866317692932) (lf 7379535397975390371892) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 15772246187) (lf 1004413779524010034) (lf 15772246187) (lf 15772246187)) (node (lf 3244331) (lf 91263491948564) (lf 3244331) (lf 3244331))) (node (node (lf 335911) (lf 8043708236831480463376) (lf 335911) (lf 335911)) (node (lf 1495254456089526340) (lf 9298167921729048674362) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 68727597867061) (lf 945866978798223434) (lf 68727597867061) (lf 68727597867061)) (node (lf 3473755) (lf 8117369124431514189862) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1597573) (lf 3211625) (lf 9002893904764476096550) (lf 1597573)) (node (lf 129204361715851) (lf 119852807553052) (lf 129204361715851) (lf 129204361715851)) (node (lf 16175079631) (lf 8855419045659984740416) (lf 16175079631) (lf 16175079631)) (node (lf 9298276040563618513076) (lf 120952655151192) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5033271307) (lf 109964249595932) (lf 9003001997752602951730) (lf 5033271307)) (node (lf 134152768102578) (lf 1117015860944044060) (lf 134152768102578) (lf 134152768102578)) (node (lf 104576584825608357357895706) (lf 1004393985495842824) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672121417788) (lf 8117369107938839773192) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14161240211) (lf 878307492667850806) (lf 7748542345840383574084) (lf 14161240211)) (node (lf 9224227823600260169882) (lf 1117010363385823272) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925283) (lf 115455096930324) (lf 1925283) (lf 1925283)) (node (lf 3293443) (lf 7231925394598193938444) (lf 3293443) (lf 3293443))) (node (node (lf 1564827) (lf 900799095143464976) (lf 1564827) (lf 1564827)) (node (lf 7896134315035445444742) (lf 9298059832039456702516) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449927727) (lf 107764957872188) (lf 7449927727) (lf 7449927727)) (node (lf 3350935) (lf 1098976173398310932) (lf 3350935) (lf 3350935)))) (node (node (node (lf 106501) (lf 3277173) (lf 828755795830571050) (lf 106501)) (node (lf 11745452175) (lf 927840484519739420) (lf 11745452175) (lf 11745452175)) (node (lf 12470512451469747699730) (lf 9150548940839411433544) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577781975) (lf 630578715964833800) (lf 16577781975) (lf 16577781975))) (node (node (lf 1946296333) (lf 105564055535656) (lf 8117459206319666413624) (lf 1946296333)) (node (lf 101717107859607) (lf 819754091852234792) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555816989) (lf 1098953083654496264) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056891) (lf 1098953083654209544) (lf 1056891) (lf 1056891))) (node (node (lf 1761431) (lf 1008911880586788928) (lf 1062958370959065158) (lf 1761431)) (node (lf 516155) (lf 8264952088618760306734) (lf 516155) (lf 516155)) (node (lf 15503777959) (lf 122606687060006) (lf 15503777959) (lf 15503777959)) (node (lf 3457297) (lf 76971720015884) (lf 3457297) (lf 3457297))) (node (node (lf 1843361) (lf 8264952072126085890064) (lf 1843361) (lf 1843361)) (node (lf 110514274869385) (lf 8264979114614571089974) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175194349) (lf 1004413780731969604) (lf 16175194349) (lf 16175194349)) (node (lf 3293511) (lf 129749620326420) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4764917767) (lf 3383707) (lf 828760193877082162) (lf 4764917767)) (node (lf 11289920813158069854226) (lf 1080966172666970140) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 16376365252) (lf 9298122896727891165262) (lf 16376365252) (lf 16376365252)) (node (lf 1153058410315284664) (lf 74770817384456) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 13892722831) (lf 136352529055784) (lf 9003002001051137835064) (lf 13892722831)) (node (lf 35737953542185) (lf 1116992771199516712) (lf 35737953542185) (lf 35737953542185)) (node (lf 778331) (lf 1004411577950584844) (lf 778331) (lf 778331)) (node (lf 1958111) (lf 8707773004689676255240) (lf 1958111) (lf 1958111))) (node (node (lf 6107144219) (lf 1135020368882270286) (lf 6107144219) (lf 6107144219)) (node (lf 17248559289) (lf 8855446057362144362542) (lf 17248559289) (lf 17248559289)) (node (lf 7315742795) (lf 105014769680426) (lf 7315742795) (lf 7315742795)) (node (lf 3178789) (lf 7748542315054057996300) (lf 3178789) (lf 3178789))) (node (node (lf 10847144907794660253702) (lf 8043645186436697161744) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1053962173196812426) (lf 7600923351756606799930) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 111830139851395719213236274) (lf 1004413780866187334) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (node (lf 3277139) (lf 1098993765584617492) (lf 3277139) (lf 3277139)))) (node (node (node (lf 40134926016521) (lf 981891930814890000) (lf 9002893911361545863218) (lf 40134926016521)) (node (lf 33538661834773) (lf 1117002666804314140) (lf 33538661834773) (lf 33538661834773)) (node (lf 9076798001593970114710) (lf 9298167939321234718810) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846315707) (lf 8117315064743311228936) (lf 16846315707) (lf 16846315707))) (node (node (lf 9731940489) (lf 1116999921649516590) (lf 990902974870536252) (lf 9731940489)) (node (lf 1531963) (lf 927851479636181032) (lf 1531963) (lf 1531963)) (node (lf 15101304993) (lf 122606955347988) (lf 15101304993) (lf 15101304993)) (node (lf 17249050865) (lf 909804095509004300) (lf 17249050865) (lf 17249050865))) (node (node (lf 85837127537679366701088780) (lf 1135043458626453624) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1026930679425286276) (lf 9150422829054728552500) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8389501035) (lf 122607492595762) (lf 8389501035) (lf 8389501035)) (node (lf 3457327) (lf 91265370996756) (lf 3457327) (lf 3457327))) (node (node (lf 3825541129) (lf 8855401004873196158992) (lf 3825541129) (lf 3825541129)) (node (lf 1695823) (lf 7896107289032050409536) (lf 1695823) (lf 1695823)) (node (lf 1675407239156768820) (lf 1004423676739420234) (lf 1675407239156768820) (lf 1675407239156768820)) (node (lf 3342685) (lf 7231952430489609371686) (lf 3342685) (lf 3342685)))))) (node (node (node (node (node (lf 90117) (lf 3473761) (lf 882796790993616934) (lf 90117)) (node (lf 1342104577880973322) (lf 9150593946049359642640) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 12322920488879339913230) (lf 9298059838636526469184) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16443662517) (lf 1098989367538212938) (lf 16443662517) (lf 16443662517))) (node (node (lf 9740205152083120300038) (lf 1135014318145765392) (lf 9002902918560800620594) (lf 9740205152083120300038)) (node (lf 4094107701) (lf 1080977167783411740) (lf 4094107701) (lf 4094107701)) (node (lf 12691900407449987498056) (lf 9298240000213807661152) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 2072701) (lf 7305676339897124077576) (lf 2072701) (lf 2072701))) (node (node (lf 1319057) (lf 864790095440904244) (lf 120952453791804) (lf 1319057)) (node (lf 94905178124558541550665754) (lf 1117002666804314152) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1594336947366314050) (lf 12818284564) (lf 1594336947366314050) (lf 1594336947366314050)) (node (lf 17249018049) (lf 1098955282677137420) (lf 17249018049) (lf 17249018049))) (node (node (lf 221199) (lf 900799095143366672) (lf 221199) (lf 221199)) (node (lf 98530627489893313900199942) (lf 8043645206227906461748) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16980484331) (lf 1098976173398679602) (lf 16980484331) (lf 16980484331)) (node (lf 3359031) (lf 945849385739436052) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1204363) (lf 3342701) (lf 8707773021182350671910) (lf 1204363)) (node (lf 1941645) (lf 810743593928343580) (lf 1941645) (lf 1941645)) (node (lf 16175079569) (lf 9298167925027583557696) (lf 16175079569) (lf 16175079569)) (node (lf 8121147447) (lf 129757338239064) (lf 8121147447) (lf 8121147447))) (node (node (lf 11476770955) (lf 123158389325852) (lf 990893079265771576) (lf 11476770955)) (node (lf 31339772796951) (lf 810743593928343592) (lf 31339772796951) (lf 31339772796951)) (node (lf 121510733373595) (lf 891787499385962504) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067180253) (lf 7305739390291907379208) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1243022086335799314) (lf 1116999922186387510) (lf 945863679793578052) (lf 1243022086335799314)) (node (lf 68723570860085) (lf 1135026961187029032) (lf 68723570860085) (lf 68723570860085)) (node (lf 15906676933) (lf 120952655151124) (lf 15906676933) (lf 15906676933)) (node (lf 3383707) (lf 7305739392490930634764) (lf 3383707) (lf 3383707))) (node (node (lf 1564815) (lf 1080943082922639376) (lf 1564815) (lf 1564815)) (node (lf 48933166964805) (lf 8265105214304626065460) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175194287) (lf 115455096930364) (lf 16175194287) (lf 16175194287)) (node (lf 3506497) (lf 945857082320945172) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9463472261) (lf 3449251) (lf 882798991359115306) (lf 9463472261)) (node (lf 8781505959233624260750) (lf 1116991671687872540) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309248211) (lf 9298140907827865796680) (lf 16309248211) (lf 16309248211)) (node (lf 8121147509) (lf 7231754255613330292744) (lf 8121147509) (lf 8121147509))) (node (node (lf 1171471) (lf 113262784528424) (lf 8117477220718175928376) (lf 1171471)) (node (lf 9076653869361651925158) (lf 981883680853491752) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321693) (lf 765688908842614796) (lf 6510321693) (lf 6510321693)) (node (lf 2105591) (lf 8707745983091911983112) (lf 2105591) (lf 2105591))) (node (node (lf 14429905047) (lf 1116999922857476160) (lf 8707809069770579001418) (lf 14429905047)) (node (lf 1564855) (lf 9150404811357684154414) (lf 1564855) (lf 1564855)) (node (lf 8121016393) (lf 945860936248999974) (lf 8121016393) (lf 8121016393)) (node (lf 3293461) (lf 7453367388276404027404) (lf 3293461) (lf 3293461))) (node (node (lf 1466531) (lf 7896026197850478526480) (lf 1466531) (lf 1466531)) (node (lf 6107553867) (lf 9298023804341949300790) (lf 6107553867) (lf 6107553867)) (node (lf 2105585) (lf 107758515585092) (lf 2105585) (lf 2105585)) (node (lf 3391821) (lf 107758045659156) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11208302727) (lf 3539327) (lf 909824986230259762) (lf 11208302727)) (node (lf 133603213615283) (lf 963875879145439260) (lf 133603213615283) (lf 133603213615283)) (node (lf 48934106488855) (lf 9298276019115222040654) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389615707) (lf 74772696432648) (lf 8389615707) (lf 8389615707))) (node (node (lf 13892968591) (lf 819750800632234030) (lf 107758045659196) (lf 13892968591)) (node (lf 106115288719541) (lf 1080966172666970152) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827031) (lf 76972190007308) (lf 1827031) (lf 1827031)) (node (lf 8658067577) (lf 1062924286098604040) (lf 8658067577) (lf 8658067577))) (node (node (lf 14698111115) (lf 1135024766928781398) (lf 14698111115) (lf 14698111115)) (node (lf 614467) (lf 6863008549512073887796) (lf 614467) (lf 614467)) (node (lf 16040960235) (lf 105015306321970) (lf 16040960235) (lf 16040960235)) (node (lf 3326245) (lf 8707809035685718540300) (lf 3326245) (lf 3326245))) (node (node (lf 819750800901554310) (lf 7600959357463881646096) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7315628107) (lf 9298023806540972556346) (lf 7315628107) (lf 7315628107)) (node (lf 16577880275) (lf 990900776048754758) (lf 16577880275) (lf 16577880275)) (node (lf 3178841) (lf 1099008059235991572) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 155655) (lf 3162467) (lf 990883183661121574) (lf 155655)) (node (lf 12550791339) (lf 98959536488476) (lf 12550791339) (lf 12550791339)) (node (lf 16040714439) (lf 9150512907644345892928) (lf 16040714439) (lf 16040714439)) (node (lf 16712114405) (lf 990907373118521426) (lf 16712114405) (lf 16712114405))) (node (node (lf 9731907717) (lf 98966985670684) (lf 9002920932959310135346) (lf 9731907717)) (node (lf 64325255864341) (lf 1080981565829988380) (lf 64325255864341) (lf 64325255864341)) (node (lf 1549304248956297288) (lf 107764958093380) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 68727329366109) (lf 9002776794681489833992) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3422724115) (lf 1080962877555081268) (lf 1098999263142838332) (lf 3422724115)) (node (lf 138001260109995) (lf 1008919572671741992) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876163) (lf 122608700391444) (lf 1876163) (lf 1876163)) (node (lf 9482761497348356702400) (lf 7231871351402665394188) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1319067) (lf 1116971880478375952) (lf 1319067) (lf 1319067)) (node (lf 118211393167559) (lf 9298023803242437673012) (lf 118211393167559) (lf 118211393167559)) (node (lf 16980484325) (lf 882806688410271800) (lf 16980484325) (lf 16980484325)) (node (lf 3522871) (lf 882803388063301652) (lf 3522871) (lf 3522871)))) (node (node (node (lf 7158066364012550996100) (lf 3457393) (lf 9003001991155533185062) (lf 7158066364012550996100)) (node (lf 61026049810471) (lf 1008901980485435420) (lf 61026049810471) (lf 61026049810471)) (node (lf 131956429406352) (lf 7896134315027861192776) (lf 131956429406352) (lf 131956429406352)) (node (lf 7986667575) (lf 1062970465587028060) (lf 7986667575) (lf 7986667575))) (node (node (lf 11476885643) (lf 136352529055772) (lf 7453367412465659838520) (lf 11476885643)) (node (lf 65424633258007) (lf 900815587817930792) (lf 65424633258007) (lf 65424633258007)) (node (lf 8191345281055680184474) (lf 945830694914506760) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139104664527069) (lf 882780298319200264) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1237015) (lf 1008908582051905594) (lf 1098986069003272260) (lf 1237015)) (node (lf 68723839311901) (lf 1117024657037197352) (lf 68723839311901) (lf 68723839311901)) (node (lf 843847) (lf 129757338238996) (lf 843847) (lf 843847)) (node (lf 3293449) (lf 8117396131735627300876) (lf 3293449) (lf 3293449))) (node (node (lf 4362346525) (lf 7084333429808762830864) (lf 4362346525) (lf 4362346525)) (node (lf 48933166964745) (lf 9150566944242804670516) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911023) (lf 120952655151164) (lf 16040911023) (lf 16040911023)) (node (lf 3195205) (lf 1098979471933243412) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1105927) (lf 3219847) (lf 9002920928561263624234) (lf 1105927)) (node (lf 1581201) (lf 900819985864507420) (lf 1581201) (lf 1581201)) (node (lf 16443482323) (lf 9150666034429723279432) (lf 16443482323) (lf 16443482323)) (node (lf 66528305946681) (lf 8117197971152999383048) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5301739535) (lf 123156241842216) (lf 8117513249515194957880) (lf 5301739535)) (node (lf 1515577) (lf 1135006070465789992) (lf 1515577) (lf 1515577)) (node (lf 15101305051) (lf 76972189777932) (lf 15101305051) (lf 15101305051)) (node (lf 2056439) (lf 891787498916200456) (lf 2056439) (lf 2056439))) (node (node (lf 10738647176) (lf 1080973872671359048) (lf 8707854105766852788298) (lf 10738647176)) (node (lf 70922862567457) (lf 9150449847353957941294) (lf 70922862567457) (lf 70922862567457)) (node (lf 8120770601) (lf 1062972118746890278) (lf 8120770601) (lf 8120770601)) (node (lf 3490077) (lf 8707745985290935238668) (lf 3490077) (lf 3490077))) (node (node (lf 160532187643908) (lf 7084387473004291375120) (lf 160532187643908) (lf 160532187643908)) (node (lf 99740291233317385788735498) (lf 8855401025763917086774) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7852679251) (lf 1062957277017636932) (lf 7852679251) (lf 7852679251)) (node (lf 3359055) (lf 108857557303316) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11208417415) (lf 107212047712272) (lf 1098976173398392882) (lf 11208417415)) (node (lf 8929061901273753084066) (lf 1116998268757737500) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 135804116164807) (lf 8855446079352376918102) (lf 135804116164807) (lf 135804116164807)) (node (lf 8255266907) (lf 6272640657369000624136) (lf 8255266907) (lf 8255266907))) (node (node (lf 1224988445433233416) (lf 963865988708352046) (lf 909835981346619452) (lf 1224988445433233416)) (node (lf 136902151184567) (lf 927847081589604392) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332555800609) (lf 1062972117002059788) (lf 53332555800609) (lf 53332555800609)) (node (lf 8658034801) (lf 9003074032256896827400) (lf 8658034801) (lf 8658034801))) (node (node (lf 18143888187405) (lf 1080987066810892384) (lf 18143888187405) (lf 18143888187405)) (node (lf 1663171) (lf 9150404814656219037748) (lf 1663171) (lf 1663171)) (node (lf 16040943819) (lf 882803389875388466) (lf 16040943819) (lf 16040943819)) (node (lf 3326247) (lf 8707854071681992327180) (lf 3326247) (lf 3326247))) (node (node (lf 8486322024707295297670) (lf 9150485859658302554128) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6241689613) (lf 9298059835337991585850) (lf 6241689613) (lf 6241689613)) (node (lf 16309182643) (lf 1098987173548294214) (lf 16309182643) (lf 16309182643)) (node (lf 3342681) (lf 801731997163995174) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1138821) (lf 3309923) (lf 7453367402570055188518) (lf 1138821)) (node (lf 15772115115) (lf 109955994943516) (lf 15772115115) (lf 15772115115)) (node (lf 15101190345) (lf 8855401031261475225664) (lf 15101190345) (lf 15101190345)) (node (lf 139104664461493) (lf 1098993770618060882) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1138699) (lf 105564055535644) (lf 990889780731117618) (lf 1138699)) (node (lf 7852171285) (lf 1117012562409111580) (lf 7852171285) (lf 7852171285)) (node (lf 51133398212635) (lf 105012487421960) (lf 51133398212635) (lf 51133398212635)) (node (lf 114852675792889672658419804) (lf 7453286321284087955464) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12013723795) (lf 1135014320561684532) (lf 8117459212916736180292) (lf 12013723795)) (node (lf 1126004372998078634) (lf 981902372551442472) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1892547) (lf 111057050353684) (lf 1892547) (lf 1892547)) (node (lf 3219847) (lf 8707610877302113878028) (lf 3219847) (lf 3219847))) (node (node (lf 1826977) (lf 819734300642836496) (lf 1826977) (lf 1826977)) (node (lf 127008023109831) (lf 8265042163909842763828) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584211047) (lf 122607895248952) (lf 7584211047) (lf 7584211047)) (node (lf 3506491) (lf 97862440861716) (lf 3506491) (lf 3506491)))) (node (node (node (lf 73733) (lf 3424627) (lf 9002812842170206535722) (lf 73733)) (node (lf 11142328850567594852366) (lf 837768490630152220) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 63228026183699) (lf 8043744296414825070664) (lf 63228026183699) (lf 63228026183699)) (node (lf 16712130743) (lf 1099008064269221996) (lf 16712130743) (lf 16712130743))) (node (node (lf 1155085) (lf 98966985670696) (lf 8707746009480191049784) (lf 1155085)) (node (lf 101717107957927) (lf 1080959575597105192) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810525) (lf 1062924286098661384) (lf 1810525) (lf 1810525)) (node (lf 1153060609606910172) (lf 74772696760328) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1237139) (lf 927848738507571264) (lf 8707773038774536716358) (lf 1237139)) (node (lf 11658900734477227950108) (lf 7084360467899201519662) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 16040911015) (lf 860285396503117862) (lf 16040911015) (lf 16040911015)) (node (lf 3375377) (lf 891789696731414540) (lf 3375377) (lf 3375377))) (node (node (lf 6510092321) (lf 7084360451406527102992) (lf 6510092321) (lf 6510092321)) (node (lf 4899512329) (lf 9150666023434607001652) (lf 4899512329) (lf 4899512329)) (node (lf 7584211053) (lf 1004411581708681284) (lf 7584211053) (lf 7584211053)) (node (lf 3162439) (lf 115454224334868) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4764803079) (lf 3506557) (lf 9003001993354556440618) (lf 4764803079)) (node (lf 1466419) (lf 864793387331960860) (lf 1466419) (lf 1466419)) (node (lf 14765670596) (lf 8265105228598277226574) (lf 14765670596) (lf 14765670596)) (node (lf 136905775554745) (lf 765686706262409224) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5301985295) (lf 131954482479144) (lf 1062950674377670712) (lf 5301985295)) (node (lf 35737953558569) (lf 981884780365135912) (lf 35737953558569) (lf 35737953558569)) (node (lf 138553499295962) (lf 1004410478438940684) (lf 138553499295962) (lf 138553499295962)) (node (lf 2023663) (lf 7748542312855034740744) (lf 2023663) (lf 2023663))) (node (node (lf 12349341832) (lf 1008919579315667022) (lf 1098999263142838360) (lf 12349341832)) (node (lf 11806492703664705601568) (lf 9298059828740921819182) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1621361843396739112) (lf 882810541734133802) (lf 1621361843396739112) (lf 1621361843396739112)) (node (lf 3473695) (lf 8117459182130410602508) (lf 3473695) (lf 3473695))) (node (node (lf 30239724199943) (lf 7379562399781945344016) (lf 30239724199943) (lf 30239724199943)) (node (lf 1053962173398212802) (lf 9298239977124063477814) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8255332435) (lf 1098986069003329604) (lf 8255332435) (lf 8255332435)) (node (lf 3539279) (lf 990902974870536212) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1122313) (lf 878307490117713936) (lf 882803389405626418) (lf 1122313)) (node (lf 1482805) (lf 981894675969933340) (lf 1482805) (lf 1482805)) (node (lf 999917328870719638) (lf 9298239994716249522262) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980599003) (lf 7305658325498614562824) (lf 16980599003) (lf 16980599003))) (node (node (lf 9731956873) (lf 1008913530592428078) (lf 1098987168514752572) (lf 9731956873)) (node (lf 16711622837) (lf 1080969471201902632) (lf 16711622837) (lf 16711622837)) (node (lf 12987084341976450695200) (lf 91265840758804) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8657969217) (lf 76969840640012) (lf 8657969217) (lf 8657969217))) (node (node (lf 51131384569877) (lf 1135030264486920288) (lf 51131384569877) (lf 51131384569877)) (node (lf 15369576645) (lf 7896044232040197341236) (lf 15369576645) (lf 15369576645)) (node (lf 9224444023324234301610) (lf 945860937054306354) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3309867) (lf 882796790993436692) (lf 3309867) (lf 3309867))) (node (node (lf 31338833174537) (lf 8265069165716397735952) (lf 31338833174537) (lf 31338833174537)) (node (lf 1495245658788495372) (lf 9298239979323086733370) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 1675407239156768882) (lf 111063492919370) (lf 1675407239156768882) (lf 1675407239156768882)) (node (lf 3490139) (lf 8707664934791293583398) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1138823) (lf 3260777) (lf 7453376409769309945894) (lf 1138823)) (node (lf 8633913991695749628042) (lf 123151745089564) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15101190289) (lf 9150566950839874437184) (lf 15101190289) (lf 15101190289)) (node (lf 2023543) (lf 122610311200856) (lf 2023543) (lf 2023543))) (node (node (lf 2885804043) (lf 113262784528412) (lf 9003074055346641010738) (lf 2885804043)) (node (lf 134152768102578) (lf 1135030259721961500) (lf 134152768102578) (lf 134152768102578)) (node (lf 121510733439179) (lf 74771019038728) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852565098911132447113276) (lf 8707664918298619166728) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14161436819) (lf 963877534855512118) (lf 909834882774548548) (lf 14161436819)) (node (lf 35738222026805) (lf 1135024762163740712) (lf 35738222026805) (lf 35738222026805)) (node (lf 1990851) (lf 122609640030228) (lf 1990851) (lf 1990851)) (node (lf 3318163) (lf 8117369110137863028748) (lf 3318163) (lf 3318163))) (node (node (lf 1826971) (lf 927820693310341136) (lf 1826971) (lf 1826971)) (node (lf 8486430125394151096454) (lf 8265069185507607035956) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449731119) (lf 107758515421244) (lf 7449731119) (lf 7449731119)) (node (lf 3375425) (lf 101159096746004) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630618117) (lf 3309941) (lf 882798990016872490) (lf 4630618117)) (node (lf 16040452267) (lf 963869282075574300) (lf 16040452267) (lf 16040452267)) (node (lf 12470512453668770955282) (lf 9298122893429356281928) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577781943) (lf 6124949611188743929864) (lf 16577781943) (lf 16577781943))) (node (node (lf 9887580933094851559428) (lf 105557613084712) (lf 8707755016679445807160) (lf 9887580933094851559428)) (node (lf 135802102669479) (lf 837768490630152232) (lf 135802102669479) (lf 135802102669479)) (node (lf 8389369947) (lf 105012755857420) (lf 8389369947) (lf 8389369947)) (node (lf 1056879) (lf 7305793433487435923464) (lf 1056879) (lf 1056879))) (node (node (lf 12282159251) (lf 1008913531800387648) (lf 1098987168514900038) (lf 12282159251)) (node (lf 516151) (lf 8855247898978539700270) (lf 516151) (lf 516151)) (node (lf 1108016365720617126) (lf 882796792805621798) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3490065) (lf 990868890009960460) (lf 3490065) (lf 3490065))) (node (node (lf 15100813457) (lf 8855247882485865283600) (lf 15100813457) (lf 15100813457)) (node (lf 13490512009) (lf 7379562420672666271798) (lf 13490512009) (lf 13490512009)) (node (lf 1974511) (lf 945863686705791044) (lf 1974511) (lf 1974511)) (node (lf 3342663) (lf 134148203708436) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4765048839) (lf 3408255) (lf 8707691962986127622194) (lf 4765048839)) (node (lf 11289920815357093109778) (lf 1116994970222805020) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 1761367) (lf 8265123242996786741326) (lf 1761367) (lf 1761367)) (node (lf 136905708437688) (lf 882780298318872584) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 11745222795) (lf 138549404860456) (lf 9003074058645175894072) (lf 11745222795)) (node (lf 66524816023605) (lf 1135007169977434152) (lf 66524816023605) (lf 66524816023605)) (node (lf 778327) (lf 909804096918732812) (lf 778327) (lf 778327)) (node (lf 1958079) (lf 9002920909869565952008) (lf 1958079) (lf 1958079))) (node (node (lf 6107389979) (lf 981902379597906006) (lf 6107389979) (lf 6107389979)) (node (lf 1153027620231119008) (lf 9150593962542034059310) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7315742763) (lf 990885382885965866) (lf 7315742763) (lf 7315742763)) (node (lf 3195173) (lf 909804096448970764) (lf 3195173) (lf 3195173))) (node (node (lf 10847144912192706764806) (lf 8265006115321614434320) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 8634058124478159274122) (lf 7896071256936496496698) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577896691) (lf 945864779774967878) (lf 16577896691) (lf 16577896691)) (node (lf 3293523) (lf 120952453791764) (lf 3293523) (lf 3293523)))) (node (node (node (lf 9740061023700435124228) (lf 1008895936393117712) (lf 7748524321546269409330) (lf 9740061023700435124228)) (node (lf 64325524299827) (lf 1135017065582231580) (lf 64325524299827) (lf 64325524299827)) (node (lf 53332287348809) (lf 9150666044325327929434) (lf 53332287348809) (lf 53332287348809)) (node (lf 16846250203) (lf 8707610875103090622472) (lf 16846250203) (lf 16846250203))) (node (node (lf 10805715085) (lf 1135002774548742190) (lf 1062960569982206012) (lf 10805715085)) (node (lf 33539064487979) (lf 963880277192015912) (lf 33539064487979) (lf 33539064487979)) (node (lf 1153045214564941984) (lf 105015306240020) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249050849) (lf 945832893064839180) (lf 17249050849) (lf 17249050849))) (node (node (lf 85837127663781805736280084) (lf 79167521783824) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1630279) (lf 9297996781644673400884) (lf 1630279) (lf 1630279)) (node (lf 8389533805) (lf 990896933328093234) (lf 8389533805) (lf 8389533805)) (node (lf 3506479) (lf 990883183660941332) (lf 3506479) (lf 3506479))) (node (node (lf 466985) (lf 9298122862643030704144) (lf 466985) (lf 466985)) (node (lf 61028197556295) (lf 8043681241621995257920) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104933028083) (lf 1062960569982206015) (lf 139104933028083) (lf 139104933028083)) (node (lf 3318163) (lf 828753596807315494) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155653) (lf 3490145) (lf 891803990382575654) (lf 155653)) (node (lf 1342130966965370923) (lf 9298167898639304491024) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 13893198023) (lf 7896134310629814681664) (lf 13893198023) (lf 13893198023)) (node (lf 139104933028069) (lf 115461539430482) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9740205152083120300036) (lf 10939072540) (lf 7748542335944778924082) (lf 9740205152083120300036)) (node (lf 33538930286613) (lf 1135020364117164060) (lf 33538930286613) (lf 33538930286613)) (node (lf 1549291054346977352) (lf 9298276029010826690656) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 68727732084845) (lf 7748398197666958622728) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1204243) (lf 900827139937992756) (lf 129749620555836) (lf 1204243)) (node (lf 94905178124558541550600218) (lf 1135017065582231592) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892581) (lf 14965768212) (lf 1892581) (lf 1892581)) (node (lf 17248952545) (lf 6567788564747913576460) (lf 17248952545) (lf 17248952545))) (node (node (lf 188431) (lf 981863889643995152) (lf 188431) (lf 188431)) (node (lf 98531217785703672605851654) (lf 8265006135112823734324) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 139104396091621) (lf 105015708975160) (lf 139104396091621) (lf 139104396091621)) (node (lf 3424567) (lf 93464394285076) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335435) (lf 3285391) (lf 945847187119161382) (lf 1335435)) (node (lf 15839084684) (lf 837765192095219740) (lf 15839084684) (lf 15839084684)) (node (lf 131956429406408) (lf 9150666030031676768320) (lf 131956429406408) (lf 131956429406408)) (node (lf 7986896983) (lf 134153237332056) (lf 7986896983) (lf 7986896983))) (node (node (lf 13624254603) (lf 131952334995484) (lf 1062950674377441336) (lf 13624254603)) (node (lf 31339772698647) (lf 819750793317302312) (lf 31339772698647) (lf 31339772698647)) (node (lf 138003542139035) (lf 1004411577682149384) (lf 138003542139035) (lf 138003542139035)) (node (lf 141304224719085) (lf 828737104132898824) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1243022085866012676) (lf 864793393975787578) (lf 8707809066472044118084) (lf 1243022085866012676)) (node (lf 68723570860061) (lf 1080987063388209192) (lf 68723570860061) (lf 68723570860061)) (node (lf 16443547845) (lf 122610311200788) (lf 16443547845) (lf 16443547845)) (node (lf 3457287) (lf 7453313345080875483148) (lf 3457287) (lf 3457287))) (node (node (lf 8191210140627507527822) (lf 1116971880478474256) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 4899528773) (lf 8855401024664405458996) (lf 4899528773) (lf 4899528773)) (node (lf 16040943823) (lf 12818513980) (lf 16040943823) (lf 16040943823)) (node (lf 3522881) (lf 101160975794196) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221568645) (lf 3506553) (lf 8117450191423830261802) (lf 13221568645)) (node (lf 1581231) (lf 1135006070465789980) (lf 1581231) (lf 1581231)) (node (lf 14698569875) (lf 8855446071655795523656) (lf 14698569875) (lf 14698569875)) (node (lf 8121147481) (lf 7305541231908302716936) (lf 8121147481) (lf 8121147481))) (node (node (lf 1140973579) (lf 117660831105064) (lf 8707773031077955321912) (lf 1140973579)) (node (lf 9076653869361651925142) (lf 1008905279020367912) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725987057693) (lf 860285394758287372) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105583) (lf 9002893888271801679880) (lf 2105583) (lf 2105583))) (node (node (lf 12416376969) (lf 1135014321366990912) (lf 990902974870650954) (lf 12416376969)) (node (lf 1564847) (lf 7600896323561772761134) (lf 1564847) (lf 1564847)) (node (lf 8121098313) (lf 1004418176765280294) (lf 8121098313) (lf 8121098313)) (node (lf 3326229) (lf 7748515293456293724172) (lf 3326229) (lf 3326229))) (node (node (lf 160532187643908) (lf 8043600150440423374864) (lf 160532187643908) (lf 160532187643908)) (node (lf 7181295691) (lf 9150485880549023481910) (lf 7181295691) (lf 7181295691)) (node (lf 1990771) (lf 122608700555332) (lf 1990771) (lf 1990771)) (node (lf 3440973) (lf 990899676335603732) (lf 3440973) (lf 3440973)))) (node (node (node (lf 13355786375) (lf 89619861569552) (lf 97862440943666) (lf 13355786375)) (node (lf 102816619585683) (lf 981890277923356700) (lf 102816619585683) (lf 102816619585683)) (node (lf 65426781003847) (lf 8265123247394833252438) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389615675) (lf 990866690986377224) (lf 8389615675) (lf 8389615675))) (node (node (lf 7600842263877932630150) (lf 837765199141748782) (lf 990899676335603772) (lf 7600842263877932630150)) (node (lf 12416639157) (lf 1116994970222805032) (lf 12416639157) (lf 12416639157)) (node (lf 1827023) (lf 990868890211549196) (lf 1827023) (lf 1827023)) (node (lf 8658067569) (lf 1098953083654438920) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698373275) (lf 1008926176385433690) (lf 14698373275) (lf 14698373275)) (node (lf 680003) (lf 7084369478396991160372) (lf 680003) (lf 680003)) (node (lf 16846266603) (lf 122607492366386) (lf 16846266603) (lf 16846266603)) (node (lf 3162407) (lf 990868890010189836) (lf 3162407) (lf 3162407))) (node (node (lf 1035927981531652258) (lf 8043681215233716191248) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 6241738765) (lf 8265042167208377647162) (lf 6241738765) (lf 6241738765)) (node (lf 16577880243) (lf 1004423676470984774) (lf 16577880243) (lf 16577880243)) (node (lf 3211609) (lf 6567806593440074252326) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 155659) (lf 3195235) (lf 1062940778772791334) (lf 155659)) (node (lf 11745452171) (lf 100059182333980) (lf 11745452171) (lf 11745452171)) (node (lf 13893165199) (lf 9298086860234290741312) (lf 13893165199) (lf 13893165199)) (node (lf 136905641205941) (lf 1004423677276291154) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 13490004101) (lf 107214463729692) (lf 945853784188928050) (lf 13490004101)) (node (lf 4094074901) (lf 1135024762163740700) (lf 4094074901) (lf 4094074901)) (node (lf 1794139) (lf 630578720997998600) (lf 1794139) (lf 1794139)) (node (lf 68727329366077) (lf 801715504489578504) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5570207763) (lf 1116991674574110772) (lf 1099008059235991612) (lf 5570207763)) (node (lf 138001260109979) (lf 1080977167783411752) (lf 138001260109979) (lf 138001260109979)) (node (lf 1876131) (lf 108858027065364) (lf 1876131) (lf 1876131)) (node (lf 3162371) (lf 7305658327697637818380) (lf 3162371) (lf 3162371))) (node (node (lf 1319063) (lf 1134986279256293392) (lf 1319063) (lf 1319063)) (node (lf 127007486189767) (lf 7600959377255090946100) (lf 127007486189767) (lf 127007486189767)) (node (lf 1135039063399416036) (lf 1004411580903374904) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3277113) (lf 891810587452260372) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1089541) (lf 3482023) (lf 9003074048749571244070) (lf 1089541)) (node (lf 61026049810447) (lf 1080959575597105180) (lf 61026049810447) (lf 61026049810447)) (node (lf 131956429357200) (lf 8043708267617806041160) (lf 131956429357200) (lf 131956429357200)) (node (lf 16712130803) (lf 1062972122370768988) (lf 16712130803) (lf 16712130803))) (node (node (lf 13624369291) (lf 138551552344092) (lf 7748515317645549535288) (lf 13624369291)) (node (lf 93696104730989123407855654) (lf 927837185984806952) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956933029675162) (lf 74773166751752) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445872513900345131228) (lf 891787497708158984) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 3691175955) (lf 1008913531397734458) (lf 8707854102468317904964) (lf 3691175955)) (node (lf 68723570810909) (lf 1135039055815114792) (lf 68723570810909) (lf 68723570810909)) (node (lf 843815) (lf 134153237331988) (lf 843815) (lf 843815)) (node (lf 3326217) (lf 8707691942095406694412) (lf 3326217) (lf 3326217))) (node (node (lf 6509830173) (lf 8043564121643404345360) (lf 6509830173) (lf 6509830173)) (node (lf 4899528713) (lf 8855446060660679245876) (lf 4899528713) (lf 4899528713)) (node (lf 16040714415) (lf 134148203995196) (lf 16040714415) (lf 16040714415)) (node (lf 3260741) (lf 107756703416340) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1006706695) (lf 3375485) (lf 945849386142416938) (lf 1006706695)) (node (lf 1974465) (lf 1008906378532012060) (lf 1974465) (lf 1974465)) (node (lf 16443400389) (lf 9298239987019668127816) (lf 16443400389) (lf 16443400389)) (node (lf 8658034777) (lf 8707493781512778776584) (lf 8658034777) (lf 8658034777))) (node (node (lf 5301723147) (lf 123151745310760) (lf 8707809059874974351416) (lf 5301723147)) (node (lf 35737953558581) (lf 837769590141796392) (lf 35737953558581) (lf 35737953558581)) (node (lf 139103322218715) (lf 122604942229516) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056431) (lf 8117459179931387346952) (lf 2056431) (lf 2056431))) (node (node (lf 12349341846) (lf 1117002671837872200) (lf 9003074068540780544074) (lf 12349341846)) (node (lf 11806208975238779568160) (lf 9298023799943902789678) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1621361844068073544) (lf 1098983323579875366) (lf 1621361844068073544) (lf 1621361844068073544)) (node (lf 3522845) (lf 9002893890470824935436) (lf 3522845) (lf 3522845))) (node (node (lf 19596214276) (lf 8043618164838932889616) (lf 19596214276) (lf 19596214276)) (node (lf 129207314800843) (lf 8855419040162426601526) (lf 129207314800843) (lf 129207314800843)) (node (lf 7852679219) (lf 1062957271447494724) (lf 7852679219) (lf 7852679219)) (node (lf 3408207) (lf 990900775847247892) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13355901063) (lf 819744752043212816) (lf 7305793456577180106802) (lf 13355901063)) (node (lf 8929043885775664726162) (lf 1135012667535654940) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 118211661586583) (lf 9150593984532266614870) (lf 118211661586583) (lf 118211661586583)) (node (lf 8255135803) (lf 6789149491433807593480) (lf 8255135803) (lf 8255135803))) (node (node (lf 1224996691971784716) (lf 963877534318641198) (lf 945864778902454332) (lf 1224996691971784716)) (node (lf 16711622839) (lf 963875879145439272) (lf 16711622839) (lf 16711622839)) (node (lf 12987084341976450695256) (lf 1098983321835044876) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 8658034785) (lf 747674506507747340) (lf 8658034785) (lf 8658034785))) (node (node (lf 33537319477261) (lf 1080987068958376032) (lf 33537319477261) (lf 33537319477261)) (node (lf 1728707) (lf 9297978767246163886132) (lf 1728707) (lf 1728707)) (node (lf 16846250187) (lf 1004410480989077554) (lf 16846250187) (lf 16846250187)) (node (lf 3162411) (lf 9003074034455920082956) (lf 3162411) (lf 3162411))) (node (node (lf 3825541159) (lf 9298059812248247402512) (lf 3825541159) (lf 3825541159)) (node (lf 7315431437) (lf 8855446063959214129210) (lf 7315431437) (lf 7315431437)) (node (lf 9224480056519836713138) (lf 1098987168514957382) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3359067) (lf 7231925408891845099558) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204357) (lf 3342691) (lf 882796792335859750) (lf 1204357)) (node (lf 15771984011) (lf 113254932480028) (lf 15771984011) (lf 15771984011)) (node (lf 16174932169) (lf 9150548936441364922432) (lf 16174932169) (lf 16174932169)) (node (lf 16980549813) (lf 1098993765584724050) (lf 16980549813) (lf 16980549813))) (node (node (lf 1812045835) (lf 107215269134364) (lf 1098976173398622258) (lf 1812045835)) (node (lf 134702591025331) (lf 1135026961187029020) (lf 134702591025331) (lf 134702591025331)) (node (lf 104575551798932480008470554) (lf 74773166194696) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 114852675792889672658419772) (lf 7748434226463977652232) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14161207443) (lf 837769597188259894) (lf 8707755023276515573828) (lf 14161207443)) (node (lf 1126004372998078618) (lf 1008923970718318632) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1990891) (lf 122609103093780) (lf 1990891) (lf 1990891)) (node (lf 3260675) (lf 7231889365801174908940) (lf 3260675) (lf 3260675))) (node (node (lf 1269911) (lf 837748699420753936) (lf 1269911) (lf 1269911)) (node (lf 118211393151111) (lf 8855337974269622157364) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584211023) (lf 990893079265796152) (lf 7584211023) (lf 7584211023)) (node (lf 3522875) (lf 990889780730806292) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630585349) (lf 3178869) (lf 7231952432688632627242) (lf 4630585349)) (node (lf 11142328850567594819598) (lf 864790088797028380) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12470512453668972421186) (lf 8265105225299742343240) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577880279) (lf 1099008059235991647) (lf 16577880279) (lf 16577880279))) (node (node (lf 15944059559947) (lf 102265520603176) (lf 7748524324844804292664) (lf 15944059559947)) (node (lf 101717107957911) (lf 1116988373152940072) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510321755) (lf 1062972116733624328) (lf 6510321755) (lf 6510321755)) (node (lf 1139548161054703836) (lf 990866690986704904) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1237127) (lf 963877535526600768) (lf 945864779305205830) (lf 1237127)) (node (lf 1564735) (lf 7379508373079091216430) (lf 1564735) (lf 1564735)) (node (lf 16577781959) (lf 1004400584578973734) (lf 16577781959) (lf 16577781959)) (node (lf 3408145) (lf 909804095509331980) (lf 3408145) (lf 3408145))) (node (node (lf 1319057) (lf 7896017190651223769104) (lf 1319057) (lf 1319057)) (node (lf 5973286921) (lf 9298239976024551850036) (lf 5973286921) (lf 5973286921)) (node (lf 8657969261) (lf 909834889686761540) (lf 8657969261) (lf 8657969261)) (node (lf 3211591) (lf 5906071572) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2617368583) (lf 3539325) (lf 828760191998033970) (lf 2617368583)) (node (lf 32439284441139) (lf 900822184887795740) (lf 32439284441139) (lf 32439284441139)) (node (lf 16376365266) (lf 8855401038958056620110) (lf 16376365266) (lf 16376365266)) (node (lf 141303956283577) (lf 801715503818244104) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 9731956875) (lf 136350381572136) (lf 1098979471933505592) (lf 9731956875)) (node (lf 66524816023607) (lf 1008906378532012072) (lf 66524816023607) (lf 66524816023607)) (node (lf 1826911) (lf 891789696731439116) (lf 1826911) (lf 1826911)) (node (lf 2023647) (lf 909801897425715208) (lf 2023647) (lf 2023647))) (node (node (lf 1269787) (lf 1080977171206242382) (lf 1099008059235991640) (lf 1269787)) (node (lf 11806492703664705568800) (lf 9150548926545760272430) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1621361844067827752) (lf 882798991828877354) (lf 1621361844067827752) (lf 1621361844067827752)) (node (lf 3490079) (lf 8707754992490189996044) (lf 3490079) (lf 3490079))) (node (node (lf 56628540203047) (lf 7600923328666862616592) (lf 56628540203047) (lf 56628540203047)) (node (lf 981897982089117834) (lf 9298276005921082507318) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8255332403) (lf 1099000917779185732) (lf 8255332403) (lf 8255332403)) (node (lf 3162451) (lf 1062960569982205972) (lf 3162451) (lf 3162451)))) (node (node (node (lf 22541129293831) (lf 927848735286345744) (lf 8117450195821876772914) (lf 22541129293831)) (node (lf 3825639475) (lf 1008916274136809500) (lf 3825639475) (lf 3825639475)) (node (lf 1108007568553951382) (lf 9298276023513268551766) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980598971) (lf 7453232278088559411208) (lf 16980598971) (lf 16980598971))) (node (node (lf 1187983) (lf 1080959579020197934) (lf 945866977925742652) (lf 1187983)) (node (lf 16711688377) (lf 1116998268757737512) (lf 16711688377) (lf 16711688377)) (node (lf 12987084341976450662432) (lf 122606686879764) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 8657838145) (lf 882782497342128140) (lf 8657838145) (lf 8657838145))) (node (node (lf 51131384569869) (lf 1117024659922944112) (lf 51131384569869) (lf 51131384569869)) (node (lf 13490495621) (lf 8264979113515059462196) (lf 13490495621) (lf 13490495621)) (node (lf 1941613) (lf 1004418177570586674) (lf 1941613) (lf 1941613)) (node (lf 3326251) (lf 891803990382395412) (lf 3326251) (lf 3326251))) (node (node (lf 3825541159) (lf 8043744265628499492880) (lf 3825541159) (lf 3825541159)) (node (lf 1495254456089526284) (lf 9298276008120105762874) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 1675405039932162100) (lf 111057050468426) (lf 1675405039932162100) (lf 1675405039932162100)) (node (lf 3277149) (lf 9002812839971183280166) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1204359) (lf 3309929) (lf 891803991590617126) (lf 1204359)) (node (lf 1400973) (lf 131948911853596) (lf 1400973) (lf 1400973)) (node (lf 16174932113) (lf 9298140903429819285568) (lf 16174932113) (lf 16174932113)) (node (lf 8121147507) (lf 129749620555839) (lf 8121147507) (lf 8121147507))) (node (node (lf 5033517067) (lf 117660831105052) (lf 882806686598266936) (lf 5033517067)) (node (lf 16376045746) (lf 1117024657037197340) (lf 16376045746) (lf 16376045746)) (node (lf 138003542139091) (lf 105012487749640) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792886373586534460) (lf 9002812823478508863496) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 945853788618670227) (lf 1008906383028650038) (lf 8117477227315245695044) (lf 945853788618670227)) (node (lf 35738222026781) (lf 1008926169741606952) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990819) (lf 12818513940) (lf 1990819) (lf 1990819)) (node (lf 3326211) (lf 9002812825677532119052) (lf 3326211) (lf 3326211))) (node (node (lf 1237135) (lf 963849490866176016) (lf 1237135) (lf 1237135)) (node (lf 8486466154191170060422) (lf 8855364995867386429492) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175194347) (lf 122608700391484) (lf 16175194347) (lf 16175194347)) (node (lf 3408193) (lf 882806686598234132) (lf 3408193) (lf 3408193)))) (node (node (node (lf 172037) (lf 3342709) (lf 93464394432554) (lf 172037)) (node (lf 11745419407) (lf 981883680853491740) (lf 11745419407) (lf 11745419407)) (node (lf 14698602707) (lf 8265123239698251857992) (lf 14698602707) (lf 14698602707)) (node (lf 16577650871) (lf 6567671468958578475016) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731940491) (lf 107215269134376) (lf 9002902921859335503928) (lf 9731940491)) (node (lf 100617327796375) (lf 864790088797028392) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241869853) (lf 76972189450252) (lf 6241869853) (lf 6241869853)) (node (lf 1007727) (lf 7453367386077380771848) (lf 1007727) (lf 1007727))) (node (node (lf 14429642899) (lf 1080969474624847936) (lf 8707854103567829532742) (lf 14429642899)) (node (lf 516143) (lf 9150395804158429397038) (lf 516143) (lf 516143)) (node (lf 8121098343) (lf 1004410480183771174) (lf 8121098343) (lf 8121098343)) (node (lf 3522833) (lf 1062926485121630220) (lf 3522833) (lf 3522833))) (node (node (lf 15101075617) (lf 9150395787665754980368) (lf 15101075617) (lf 15101075617)) (node (lf 13490495625) (lf 8265006136212335362102) (lf 13490495625) (lf 13490495625)) (node (lf 17248952557) (lf 945863680263340100) (lf 17248952557) (lf 17248952557)) (node (lf 3162443) (lf 891820483057057812) (lf 3162443) (lf 3162443)))) (node (node (node (lf 79187223900077411688054791) (lf 3441023) (lf 9002839868166017318962) (lf 79187223900077411688054791)) (node (lf 102816619602099) (lf 1135009369000722460) (lf 102816619602099) (lf 102816619602099)) (node (lf 48934106587207) (lf 9150566958536455831630) (lf 48934106587207) (lf 48934106587207)) (node (lf 140754200477880) (lf 891787497707831304) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 13892706443) (lf 138546787147816) (lf 891820483057057852) (lf 13892706443)) (node (lf 66524279119913) (lf 864793387331960872) (lf 66524279119913) (lf 66524279119913)) (node (lf 778319) (lf 1004413776973873164) (lf 778319) (lf 778319)) (node (lf 1827007) (lf 945830694444744712) (lf 1827007) (lf 1827007))) (node (node (lf 12550627475) (lf 1008923977362178134) (lf 12550627475) (lf 12550627475)) (node (lf 1597507) (lf 9150666020136072118318) (lf 1597507) (lf 1597507)) (node (lf 7449960491) (lf 1098983323848310826) (lf 7449960491) (lf 7449960491)) (node (lf 3227941) (lf 8117477196528920117260) (lf 3227941) (lf 3227941))) (node (node (lf 127005875364007) (lf 8855301925681393827856) (lf 127005875364007) (lf 127005875364007)) (node (lf 6241738821) (lf 8265006138411358617658) (lf 6241738821) (lf 6241738821)) (node (lf 16846332147) (lf 1004418178912763974) (lf 16846332147) (lf 16846332147)) (node (lf 3342675) (lf 134148203937812) (lf 3342675) (lf 3342675)))) (node (node (node (lf 9740205138888510980100) (lf 1008913528579162128) (lf 891810588660383794) (lf 9740205138888510980100)) (node (lf 3557187605) (lf 963883575726948380) (lf 3557187605) (lf 3557187605)) (node (lf 66526963769431) (lf 9298239996915272777818) (lf 66526963769431) (lf 66526963769431)) (node (lf 16846250171) (lf 9002758780282980319240) (lf 16846250171) (lf 16846250171))) (node (node (lf 1187981) (lf 1135014320159031342) (lf 1098989367538040892) (lf 1187981)) (node (lf 67624059232299) (lf 981894675969933352) (lf 67624059232299) (lf 67624059232299)) (node (lf 942183) (lf 97862910623764) (lf 942183) (lf 942183)) (node (lf 17249050817) (lf 76971719688204) (lf 17249050817) (lf 17249050817))) (node (node (lf 85837127663781805736280076) (lf 810727101253779472) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 47834058006599) (lf 7379562419573154644020) (lf 47834058006599) (lf 47834058006599)) (node (lf 1639378441600868458) (lf 1004423675128807474) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3522863) (lf 1062940778772611092) (lf 3522863) (lf 3522863))) (node (node (lf 335881) (lf 8265123208911926280208) (lf 335881) (lf 335881)) (node (lf 43435743043599) (lf 8265042170506912530496) (lf 43435743043599) (lf 43435743043599)) (node (lf 16712114419) (lf 1062960569982378058) (lf 16712114419) (lf 16712114419)) (node (lf 3375457) (lf 8117396146029278461990) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 548869) (lf 3514795) (lf 909818389160493094) (lf 548869)) (node (lf 1342130966160039946) (lf 9150666003643397701648) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 16040714443) (lf 8043708263219759530048) (lf 16040714443) (lf 16040714443)) (node (lf 16980582645) (lf 115455096979538) (lf 16980582645) (lf 16980582645))) (node (node (lf 9731907719) (lf 4496621596) (lf 909824987169898546) (lf 9731907719)) (node (lf 3825639445) (lf 981902372551442460) (lf 3825639445) (lf 3825639445)) (node (lf 1549304248956297302) (lf 9298276037806919712880) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 70926889558125) (lf 765686709349597192) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1543675923) (lf 963877534721294388) (lf 134148203937852) (lf 1543675923)) (node (lf 94905178124557991190806554) (lf 963883575726948392) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1925349) (lf 107764957872148) (lf 1925349) (lf 1925349)) (node (lf 17248952513) (lf 6789149493632830849036) (lf 17248952513) (lf 17248952513))) (node (node (lf 778255) (lf 1008885487810871312) (lf 778255) (lf 778255)) (node (lf 98531217821732469624815622) (lf 8855301945472603127860) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175177957) (lf 101161445589048) (lf 16175177957) (lf 16175177957)) (node (lf 3473719) (lf 1098971775351734292) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1597579) (lf 3375473) (lf 1062940778773020710) (lf 1597579)) (node (lf 1433647) (lf 864786790262095900) (lf 1433647) (lf 1433647)) (node (lf 123159128375440) (lf 9298239982621621616704) (lf 123159128375440) (lf 123159128375440)) (node (lf 7986896951) (lf 134148203995224) (lf 7986896951) (lf 7986896951))) (node (node (lf 11476787339) (lf 131954482479132) (lf 1098979471933276216) (lf 11476787339)) (node (lf 65424767508519) (lf 837765192095219752) (lf 65424767508519) (lf 65424767508519)) (node (lf 120410684874907) (lf 909801897895477256) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304224719069) (lf 8117396129536604045320) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10182836931262867980292) (lf 878307492936286266) (lf 990899676335767620) (lf 10182836931262867980292)) (node (lf 35738221977629) (lf 1117015860944044072) (lf 35738221977629) (lf 35738221977629)) (node (lf 134156258156740) (lf 129755190755348) (lf 134156258156740) (lf 134156258156740)) (node (lf 3178761) (lf 7748461250260765179916) (lf 3178761) (lf 3178761))) (node (node (lf 1318945) (lf 1134986279256391696) (lf 1318945) (lf 1318945)) (node (lf 40136939708425) (lf 8265123228703135580212) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943791) (lf 6376063036) (lf 16040943791) (lf 16040943791)) (node (lf 3547567) (lf 990893079265738772) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221601413) (lf 3539321) (lf 8707746001783609655338) (lf 13221601413)) (node (lf 1433745) (lf 837769590141796380) (lf 1433745) (lf 1433745)) (node (lf 8929206034056095482002) (lf 9150593976835685220424) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121131097) (lf 7453115184498247565320) (lf 8121131097) (lf 8121131097))) (node (node (lf 1140973575) (lf 119857706909736) (lf 9002920936257845018680) (lf 1140973575)) (node (lf 9076653869361651826838) (lf 1080962874132037672) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389369885) (lf 1004400582834143244) (lf 8389369885) (lf 8389369885)) (node (lf 2105567) (lf 7453376393276635529224) (lf 2105567) (lf 2105567))) (node (node (lf 12416458889) (lf 963880284506996808) (lf 1062960569982320714) (lf 12416458889)) (node (lf 1581121) (lf 7379562416274619760686) (lf 1581121) (lf 1581121)) (node (lf 8121098281) (lf 122606687289382) (lf 8121098281) (lf 8121098281)) (node (lf 3391773) (lf 882782498684698636) (lf 3391773) (lf 3391773))) (node (node (lf 19596214312) (lf 8264961079325340647440) (lf 19596214312) (lf 19596214312)) (node (lf 7181393995) (lf 9298059833138968330294) (lf 7181393995) (lf 7181393995)) (node (lf 7986913395) (lf 990899676537126980) (lf 7986913395) (lf 7986913395)) (node (lf 3490125) (lf 1062957271447273492) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11208351879) (lf 107212047613968) (lf 990889780730888242) (lf 11208351879)) (node (lf 133603213598867) (lf 1008911876090232860) (lf 133603213598867) (lf 133603213598867)) (node (lf 103367511432038939215151126) (lf 9150566962934502342742) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8255332443) (lf 1062924286098046984) (lf 8255332443) (lf 8255332443))) (node (node (lf 1187857) (lf 864786796906020910) (lf 1062957271447273532) (lf 1187857)) (node (lf 136901614297269) (lf 1135009369000722472) (lf 136901614297269) (lf 136901614297269)) (node (lf 1843297) (lf 1004423672578670604) (lf 1843297) (lf 1843297)) (node (lf 8658067553) (lf 8707854069482969071624) (lf 8658067553) (lf 8658067553))) (node (node (lf 981886983751221386) (lf 1117012567442522202) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1614019) (lf 8264961099116549947444) (lf 1614019) (lf 1614019)) (node (lf 15906726091) (lf 882803388063408178) (lf 15906726091) (lf 15906726091)) (node (lf 3227943) (lf 1062926485121859596) (lf 3227943) (lf 3227943))) (node (node (lf 1035923583015338118) (lf 8265042144118633463824) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7315480589) (lf 8855337977568157040698) (lf 7315480589) (lf 7315480589)) (node (lf 16846315731) (lf 1062958370959122502) (lf 16846315731) (lf 16846315731)) (node (lf 3277145) (lf 765703200144965670) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 9518817189505810874372) (lf 3228003) (lf 1098969576328626214) (lf 9518817189505810874372)) (node (lf 15772016811) (lf 102258474024988) (lf 15772016811) (lf 15772016811)) (node (lf 16040714383) (lf 8043744292016778559552) (lf 16040714383) (lf 16040714383)) (node (lf 16712114357) (lf 1062964968028889170) (lf 16712114357) (lf 16712114357))) (node (node (lf 13490069641) (lf 100066497314844) (lf 8117513246216660074546) (lf 13490069641)) (node (lf 7852236853) (lf 1008926169741606940) (lf 7852236853) (lf 7852236853)) (node (lf 51133398278219) (lf 1004379691844468744) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329235005) (lf 7231925392399170682888) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 5570256915) (lf 1116999922052169780) (lf 7453376426261984362564) (lf 5570256915)) (node (lf 138001260044443) (lf 1117005965339246632) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925351) (lf 122608834625556) (lf 1925351) (lf 1925351)) (node (lf 3187075) (lf 7453232280287582666764) (lf 3187075) (lf 3187075))) (node (node (lf 1319055) (lf 783705503087001616) (lf 1319055) (lf 1319055)) (node (lf 113812943986823) (lf 7896107282434980642868) (lf 113812943986823) (lf 113812943986823)) (node (lf 1957999) (lf 909828286174543928) (lf 1957999) (lf 1957999)) (node (lf 3359035) (lf 909824986230177812) (lf 3359035) (lf 3359035)))) (node (node (node (lf 872488965) (lf 3506545) (lf 7231925411090868355114) (lf 872488965)) (node (lf 11142112669538808283150) (lf 1116988373152940060) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1728595) (lf 8265069196502723313736) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 1098999263142862940) (lf 16712130791) (lf 16712130791))) (node (node (lf 13624500363) (lf 95668450738216) (lf 882806687940509752) (lf 13624500363)) (node (lf 93696104730989123407855638) (lf 981880382318559272) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029609626) (lf 990866691188293640) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153060609606975724) (lf 909801896486076424) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 5838659591) (lf 1080966176089964602) (lf 9003074065242245660740) (lf 5838659591)) (node (lf 11658630518499585720348) (lf 1135043453861691432) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 6912794663) (lf 134155384815636) (lf 6912794663) (lf 6912794663)) (node (lf 3244301) (lf 9002839847275296391180) (lf 3244301) (lf 3244301))) (node (node (lf 4362346513) (lf 8855220860888101011472) (lf 4362346513) (lf 4362346513)) (node (lf 5973286981) (lf 9150593965840568942644) (lf 5973286981) (lf 5973286981)) (node (lf 8855513644349823500462) (lf 134155384815676) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3293509) (lf 108856349261844) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1543577607) (lf 3391869) (lf 1062942977796276266) (lf 1543577607)) (node (lf 1974417) (lf 1116992771199516700) (lf 1974417) (lf 1974417)) (node (lf 16443482309) (lf 9298276015816687157320) (lf 16443482309) (lf 16443482309)) (node (lf 8120901689) (lf 9002641686692668473352) (lf 8120901689) (lf 8120901689))) (node (node (lf 3154239495) (lf 123158389325864) (lf 9002956965054864048184) (lf 3154239495)) (node (lf 31339772813353) (lf 864791188308672552) (lf 31339772813353) (lf 31339772813353)) (node (lf 16980353243) (lf 882810539720867852) (lf 16980353243) (lf 16980353243)) (node (lf 2056415) (lf 8707754990291166740488) (lf 2056415) (lf 2056415))) (node (node (lf 12349259912) (lf 1135017070347386952) (lf 990907372917162066) (lf 12349259912)) (node (lf 11806492703664705601592) (lf 8265042160611307880494) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1621361844068073512) (lf 1098969576328912934) (lf 1621361844068073512) (lf 1621361844068073512)) (node (lf 3359007) (lf 7453376395475658784780) (lf 3359007) (lf 3359007))) (node (node (lf 1368103) (lf 8264979093723850162192) (lf 1368103) (lf 1368103)) (node (lf 120410416439435) (lf 9150593966940080570422) (lf 120410416439435) (lf 120410416439435)) (node (lf 7986896979) (lf 1062972120760156228) (lf 7986896979) (lf 7986896979)) (node (lf 3457359) (lf 1062958370958917652) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13356032135) (lf 837759150552727568) (lf 7453367409167124955186) (lf 13356032135)) (node (lf 8929061900174174208146) (lf 927851479636181020) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 135804116066455) (lf 9298167937122211463254) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980599027) (lf 747672308961034248) (lf 16980599027) (lf 16980599027))) (node (node (lf 1224996691971784712) (lf 981880387217866798) (lf 108857557303356) (lf 1224996691971784712)) (node (lf 12953526453) (lf 981890277923356712) (lf 12953526453) (lf 12953526453)) (node (lf 12986944728738600517664) (lf 1098955282677751820) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 8658034753) (lf 801717702841499660) (lf 8658034753) (lf 8658034753))) (node (node (lf 33537050976269) (lf 1117015863829921888) (lf 33537050976269) (lf 33537050976269)) (node (lf 1613893) (lf 7084387492795500675124) (lf 1613893) (lf 1613893)) (node (lf 16846250155) (lf 1004411580500721714) (lf 16846250155) (lf 16846250155)) (node (lf 3195179) (lf 801731996492808212) (lf 3195179) (lf 3195179))) (node (node (lf 2751782921) (lf 7896134284241535614992) (lf 2751782921) (lf 2751782921)) (node (lf 7315628045) (lf 9150593969139103825978) (lf 7315628045) (lf 7315628045)) (node (lf 2007157) (lf 1099000917913403462) (lf 2007157) (lf 2007157)) (node (lf 3391835) (lf 7453286337776762372134) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335429) (lf 3178857) (lf 8707745999584586399782) (lf 1335429)) (node (lf 102816082649227) (lf 117653515862044) (lf 102816082649227) (lf 102816082649227)) (node (lf 13893181585) (lf 9298122889031309770816) (lf 13893181585) (lf 13893181585)) (node (lf 16443547829) (lf 120959097602136) (lf 16443547829) (lf 16443547829))) (node (node (lf 2885787659) (lf 109962102112284) (lf 8707854092572713254962) (lf 2885787659)) (node (lf 12349513906) (lf 1080987063388209180) (lf 12349513906) (lf 12349513906)) (node (lf 104576584825608357357961242) (lf 122604673466376) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658288700) (lf 801715506368626696) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12013756563) (lf 864791194952532022) (lf 9002902928456405270596) (lf 12013756563)) (node (lf 1126004372998013082) (lf 1080981565829988392) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1925315) (lf 115461539381268) (lf 1925315) (lf 1925315)) (node (lf 3285391) (lf 801717703512834060) (lf 3285391) (lf 3285391))) (node (node (lf 1269903) (lf 864770297587630096) (lf 1269903) (lf 1269903)) (node (lf 8486466157489772093634) (lf 9150485879449511854132) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7584210991) (lf 1098979471933562936) (lf 7584210991) (lf 7584210991)) (node (lf 3277117) (lf 1062947375842476052) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1409392645) (lf 3195253) (lf 7453313361573549899818) (lf 1409392645)) (node (lf 11745452199) (lf 900818886352863260) (lf 11745452199) (lf 11745452199)) (node (lf 12470404365078690807826) (lf 8855401035659521736776) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577880247) (lf 1099008066416705644) (lf 16577880247) (lf 16577880247))) (node (node (lf 1946263563) (lf 107214866432040) (lf 891813887195267128) (lf 1946263563)) (node (lf 135802102669491) (lf 1135002771930857512) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725987057755) (lf 1098983321566609416) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153060609204256988) (lf 1062924286098374664) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1499287) (lf 981891934036115520) (lf 990900775847395398) (lf 1499287)) (node (lf 532543) (lf 7600869301964008489006) (lf 532543) (lf 532543)) (node (lf 16577781927) (lf 1004403883113906214) (lf 16577781927) (lf 16577781927)) (node (lf 3440913) (lf 945832893065166860) (lf 3440913) (lf 3440913))) (node (node (lf 1581217) (lf 8043591143241168617488) (lf 1581217) (lf 1581217)) (node (lf 13490512069) (lf 9298276004821570879540) (lf 13490512069) (lf 13490512069)) (node (lf 1657395039200723052) (lf 909834883244310596) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3260743) (lf 120952453562388) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4764852231) (lf 3359103) (lf 7231952437086679138354) (lf 4764852231)) (node (lf 11289920815357227335731) (lf 1008908577555300380) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 16376283332) (lf 9150548944137946316878) (lf 16376283332) (lf 16376283332)) (node (lf 140754200477940) (lf 828737101985120264) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 11745239183) (lf 136347495456808) (lf 8707854095871248138296) (lf 11745239183)) (node (lf 66524279136297) (lf 1080963973643681832) (lf 66524279136297) (lf 66524279136297)) (node (lf 794719) (lf 891789698409218060) (lf 794719) (lf 794719)) (node (lf 2023615) (lf 8117477194329896861704) (lf 2023615) (lf 2023615))) (node (node (lf 3959660571) (lf 1117005970372755534) (lf 3959660571) (lf 3959660571)) (node (lf 12953526433) (lf 8855419035764380090414) (lf 12953526433) (lf 12953526433)) (node (lf 1925227) (lf 1004411579963850794) (lf 1925227) (lf 1925227)) (node (lf 3522847) (lf 9002902897670079692812) (lf 3522847) (lf 3522847))) (node (node (lf 56628003266567) (lf 7896071233846752313360) (lf 56628003266567) (lf 56628003266567)) (node (lf 1053955576127045770) (lf 7379562422871689527354) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7718199347) (lf 909835982755938374) (lf 7718199347) (lf 7718199347)) (node (lf 3195219) (lf 1098989367538040852) (lf 3195219) (lf 3195219)))) (node (node (node (lf 22541129293829) (lf 963877532305375248) (lf 8707746006181656166450) (lf 22541129293829)) (node (lf 4094074931) (lf 1080973869248479260) (lf 4094074931) (lf 4094074931)) (node (lf 1108007568553853078) (lf 9150593986731289870426) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846315739) (lf 747672310840082440) (lf 16846315739) (lf 16846315739))) (node (node (lf 9731940489) (lf 1116988376039227438) (lf 111056580591676) (lf 9731940489)) (node (lf 1116998273120780468) (lf 1135012667535654952) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 17248821469) (lf 105014769303572) (lf 17248821469) (lf 17248821469)) (node (lf 17249050873) (lf 891789696731086860) (lf 17249050873) (lf 17249050873))) (node (node (lf 85835946946058649289785356) (lf 1117024662070427760) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 15369543813) (lf 8855274923874838855732) (lf 15369543813) (lf 15369543813)) (node (lf 68727060930667) (lf 105015306551346) (lf 68727060930667) (lf 68727060930667)) (node (lf 3359023) (lf 909818389160312852) (lf 3359023) (lf 3359023))) (node (node (lf 2751782921) (lf 8265105194513416765456) (lf 2751782921) (lf 2751782921)) (node (lf 1495254456089477132) (lf 7600959383852160712768) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 1675407238955417652) (lf 990902975072010314) (lf 1675407238955417652) (lf 1675407238955417652)) (node (lf 3293533) (lf 828753594928267302) (lf 3293533) (lf 3293533))))) (node (node (node (node (lf 1335431) (lf 3342697) (lf 7748542329347709157414) (lf 1335431)) (node (lf 1941675) (lf 136347495235612) (lf 1941675) (lf 1941675)) (node (lf 16175079625) (lf 8855446067257749012544) (lf 16175079625) (lf 16175079625)) (node (lf 8121147495) (lf 129755190755416) (lf 8121147495) (lf 8121147495))) (node (node (lf 9597722763) (lf 119859854393372) (lf 909828284765143096) (lf 9597722763)) (node (lf 16376070325) (lf 1135039055815114780) (lf 16376070325) (lf 16376070325)) (node (lf 121510733439131) (lf 882780300131205128) (lf 121510733439131) (lf 121510733439131)) (node (lf 139105067245805) (lf 828737102253850632) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 29139004465171) (lf 1080963977066709046) (lf 8707773037675025088580) (lf 29139004465171)) (node (lf 68723839311931) (lf 1080983764853276712) (lf 68723839311931) (lf 68723839311931)) (node (lf 8929278100447367282850) (lf 6376062996) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3350935) (lf 828739301277106188) (lf 3350935) (lf 3350935))) (node (node (lf 1564823) (lf 981863889644093456) (lf 1564823) (lf 1564823)) (node (lf 8486466157489704943750) (lf 9150512901047276126260) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194343) (lf 122608834625596) (lf 16175194343) (lf 16175194343)) (node (lf 3440961) (lf 891813885987192852) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630683653) (lf 3252619) (lf 7305793452179133595690) (lf 4630683653)) (node (lf 16040452263) (lf 1008905279020367900) (lf 16040452263) (lf 16040452263)) (node (lf 16309215443) (lf 8855419050058031251528) (lf 16309215443) (lf 16309215443)) (node (lf 9150697582724241866934) (lf 6789032397843495747592) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9731940485) (lf 109955995164712) (lf 7748542339243313807416) (lf 9731940485)) (node (lf 135801968418983) (lf 900818886352863272) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718605853) (lf 122604941901836) (lf 68725718605853) (lf 68725718605853)) (node (lf 115457138689183988937637950) (lf 882780299661443080) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12282159239) (lf 1080971125838446656) (lf 9003002008747719229510) (lf 12282159239)) (node (lf 1581247) (lf 9297969756748374245422) (lf 1581247) (lf 1581247)) (node (lf 7584145481) (lf 1004411579695415334) (lf 7584145481) (lf 7584145481)) (node (lf 3195157) (lf 1098955282677465100) (lf 3195157) (lf 3195157))) (node (node (lf 1368227) (lf 9297969740255699828752) (lf 1368227) (lf 1368227)) (node (lf 110514207752328) (lf 8855301946572114755638) (lf 110514207752328) (lf 110514207752328)) (node (lf 17248952557) (lf 1004418178778546244) (lf 17248952557) (lf 17248952557)) (node (lf 3260747) (lf 909834881834975252) (lf 3260747) (lf 3260747)))) (node (node (node (lf 9597689991) (lf 3473791) (lf 882803388063383602) (lf 9597689991)) (node (lf 133602945179827) (lf 900825483422728220) (lf 133602945179827) (lf 133602945179827)) (node (lf 48934106587159) (lf 9150666037728258162766) (lf 48934106587159) (lf 48934106587159)) (node (lf 140754200461496) (lf 909801896485748744) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 11745222791) (lf 138551552344104) (lf 909834881834975292) (lf 11745222791)) (node (lf 66524816023593) (lf 900822184887795752) (lf 66524816023593) (lf 66524816023593)) (node (lf 1843423) (lf 945832893937762316) (lf 1843423) (lf 1843423)) (node (lf 9445859000902036996286) (lf 8117513223126915891208) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14698111123) (lf 1080981571400237142) (lf 14698111123) (lf 14698111123)) (node (lf 565315) (lf 9298239972726016966702) (lf 565315) (lf 565315)) (node (lf 8255266859) (lf 1098971775352168490) (lf 8255266859) (lf 8255266859)) (node (lf 3260709) (lf 8707773006888699510796) (lf 3260709) (lf 3260709))) (node (node (lf 127005338427527) (lf 9150449830861283524624) (lf 127005338427527) (lf 127005338427527)) (node (lf 7315480645) (lf 8855301948771138011194) (lf 7315480645) (lf 7315480645)) (node (lf 16443662547) (lf 108858027212870) (lf 16443662547) (lf 16443662547)) (node (lf 3424599) (lf 1062970465587003412) (lf 3424599) (lf 3424599)))) (node (node (node (lf 79791760605864921497911300) (lf 1080953530431176720) (lf 8117459203021131530290) (lf 79791760605864921497911300)) (node (lf 7852171315) (lf 981897974504865820) (lf 7852171315) (lf 7852171315)) (node (lf 66526426882121) (lf 9298276025712291807322) (lf 66526426882121) (lf 66526426882121)) (node (lf 16846119099) (lf 765686707470549000) (lf 16846119099) (lf 16846119099))) (node (node (lf 10805715081) (lf 819754099167117364) (lf 115454627168316) (lf 10805715081)) (node (lf 32439015923739) (lf 1008916274136809512) (lf 32439015923739) (lf 32439015923739)) (node (lf 942187) (lf 122607492284436) (lf 942187) (lf 942187)) (node (lf 17249018097) (lf 990868890009632780) (lf 17249018097) (lf 17249018097))) (node (node (lf 270351) (lf 837748699420655632) (lf 270351) (lf 270351)) (node (lf 56630687883271) (lf 7600923348458071916596) (lf 56630687883271) (lf 56630687883271)) (node (lf 139104396091627) (lf 1098976173398417458) (lf 139104396091627) (lf 139104396091627)) (node (lf 3162419) (lf 1098969576328445972) (lf 3162419) (lf 3162419))) (node (node (lf 3825541129) (lf 8855419019271705673744) (lf 3825541129) (lf 3825541129)) (node (lf 12322920488879339946054) (lf 8855337980866691924032) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16980549875) (lf 1062972121162809418) (lf 16980549875) (lf 16980549875)) (node (lf 3408225) (lf 8707691956389057855526) (lf 3408225) (lf 3408225)))))))
set_option maxRecDepth 524288 in
private def p35720 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14bc02d83868f6707bc3b6c1c90ecb01fc394c75b0e37212c39445018086471a110c2211d4a00cc28090c12356088475290af076600cc28090c106c61d943b0871b0f5e0dc23b2c2211d4a1d060fe803303911c3e3d483708cbf19d436f465b8cbe1b0c32d45018a02142c283870f06c242dc20283d68e1f14041108ea50a16141c0fe83d703921d6438787b3237610141d690b68a03088475280a51e5200bc28090af06be0ecc1b882211d4a0294794802f0f5e1c6c3b0871783fa0722280c2211d4a0294794802f015e40e400d91b921aa142c282852321a607f42ad81c90eb21c3c40583ef21a2112486483650b96140c29590b7076e46b2110d1b921aa143428585090a0a3644110801b0046024c38b84fd09fe172c2e690c920b21404857852321a61f6486080af014a40e47948039236e1d6438787650eda08243a082f91ff609c40f882a103b6016c85b83b9073a11b423582c68fb314048d590ae8a03140486887d9044114068dc90d50e2e172c86482210046142c284919f2182029424d8f29088e00ec22d91b921aa172c864849b0a0213f4285850707a60fe420290b7074a0dc41c091afa3161ea28cfd1b921aa1c5c2e6905909fe088404980230a1a14241f08f29014640e41ef90d3237e42848e487590e1e1db410482f9053e09ba3ecc3eb07ba46f238bc71721a646fc8dc90d5214247243b0871b0f5e1f641118f288fb31c5c8698523215e0d7c8df83e121821704080837107420e942148405216d1c5e2ba91b90a4e46ac8dc822121aa43040528f2900721c5c7fd87410eda1c3c3ac91b68e83088486080af2072156c049801b0a1a1414103822703cd1c5e11080a51e5200e405790390ab615d48dc85270036142c282852d03e207243ac870f1016140c1b090b7077246b2110d1b921aa143428585070442467c3a090af0a460114869802b1f4a00f48e891af1ff614b48e287590ebe1c3c38b880b0fb20d8c2ac8502a35f46e486a82210a1a142c8cf8741215e011401591d11f4a00f429190d30a0e14148d791b103ce40e4113855b039a1d643af870f0e2e1db4103809d0fb31f6486051d18b961734864811b20b146be7d2803d23724354110919f03961d64387880b0eda1d7c38b850d0a161d0485780450056148c86985051b2646bc81c855b23a243041b1809d0a06081c2958227216e07ac1dc839d088246828e8c50b0a0e1f663ec83d8a35f08842868505235d473e01c81cca33f0a4c7d24741a37243542858507239a1d6438787d50e82010c7948fa507c20fac86090d1233e0f623a0d1cd0ebe1c5c3a0804104421434285802b020a04947d251cd808207328e4c28f0399088611090a0a37f148c02090ae844308840318ffb237243540f88041051e42bc29190d3237e071a110c2212391472e1f68f28904320fc41051c980c63fec8e2c1f10391088600e804b00ca42dc8e290af0a46434c3ac870f10161db43b280631ff614ac1b0801123724354286850903e2076c15082212072156c28185cd20b209c417c8209012e3ca48e3c0f7018147163b0871b0f5e0d841d283708443019485b852b0eb21c3c02587b306c246fc8698523044242bc79483a5070a0fe41f09193218146fe03290b70a56018c7fd87590e1e1d9402581f103b60a843af8717107246e486a91bf2142470e14791c18d1a17da8dfc01d21aa143428485cd20b20a7c13651b98a42434c8dc8525215e01040e68fa5051a42828d8c50d0a0a07c48d851bda182029479451bb87f2101485b852b00a60e128dcc7610e361ebc29290af23720f7c86051b98a4a42bc020835f0a1614141b883a1074a0ecc85b8ea5080a01941cd47d98fb220e48cf85f70d1643428dbd1a31f4946d631e8143058946ce0808090a3633fec8d7c23703cd46b6202839aa3573e9429190d30a4a435401e829323461d7c38b874107c6434422490c92353043409247bd8f7a21243ac51a7807607228d2c10d024d468e14981cca34318f40a18474a33f123424d90c9233b0d942e5810d0875466e09391998ebe465e41287408ea306243f788510ea10de60238378a32b19cc256519386d615c405783d6a32319f4189476b86ce0edc20283790a0e0f5a35bc4e50b5a104235ac6b50d821ada38fc71f0ed51ee63fd87b8a31f2164413518d90921ef28c5c70f0f6546263d98849102d461e424876c8007000c8c2c55b040d41062ad85592081460e38b87d8a303001c000917f8a560e1240cc5530e271c4c40c517d86ce0de23dac7130f6945ee4248764a2f320fc3b8517781e245d64019173905a1ce28b8c13d028200aa8b7c13f027600aa8b6c135026600aa5e0c0c901dd1c8e03781e886a70cdc1a947218b2e1bc426c80c9036213cc3fe88030e461c843f687391056126407683e70b6d2b665e082db059a0b6456c4bc1a2da2f041678af4a2db0b4416e8acea18745b485883e1218545b61f283eb215545ae36386c506d20dac20850c5a2d643141f690aaa2d70f9c1f090b2a2cf0fb486f5163851e4362765c3a507660ebc7655161a2c6459c8b051699e2e09fc79f5167851209d483551658d921b041088316a2c70a0c8b15161a2c2458e147827720b9458682a827f214d457e36486c722bb019c03581a4a2b700cc01e80391c7145668ac8f6707d645428acc3ed07d23d928abc1b306a1) (ReplayFast.packedGroup 6 0x1e6439647198ff61c623fbc7fb0fed1fa63fd87e88e631fec39847db8ff61f6a02ec82d00b920ae416882a8f9f20b43e74779905a1de22ecc8430bb11f7e42187de9073214442747ef90a21fba3e1c8510f851e464288790901f2164407471d90b21c723f6c8590fd91f2e42c87ca8f1f21643c7478390b21e0a412c82510711fd641287f48fcf20943f34797904a1e5a3c6c8250f191cbe41f872e8fcb212c3f2475790921d5a386c8490e191f5642487d48d7f217c35f483390c61afa40ac85b0d7d204e43086be9023217435f480f90ae1afa2ecc8330bb1140e4088502901b203c281480b901a140a3abc80b0a051d5640a85028ea7204c28141898eaa06223a7c75303111c963ab81888e3b1d3c0c4405d8e4a0172007c71d001d1c6638c800e8e2b1c5400747118e22003a386c70d001d1d1e0d684d709e61ffc428874702ae05ec42786650d2e1ff442c878f05020c0a183c339060d0c0e19c8302860b0ce4182449789b2125a233c4db08cd11a626d846887ff13741ff440389ba100a21dc365087513c626b84f089db135c27644ef89ae13ba936c4e124d949960d99264a4bf0d0492f519589c246521adc33f06b5490e26f9242a47b06fc91e521d89c64872923c1c1248d48de1a09236a50f0bbc8c751f18a7247c2942c1b1240146ee37a91baa42b158490a51ef86d647ba8fac5eb23e9474e1b591d2a36f0ce48db51dd86d647723ecc3610fb10de61b38378a3a313848e8519186824642121c3450485104627284108953138425443db86d60f6a1eac36b07a90f4e1b583d285870d0c16142c786860b1a164c34305910c661a0831886270d04189431186820c420f4c1bf03d107960df81e483d706fc0f54269838609a2136c1c304d9111e1b6844683c706fc0f1439d86d20e7223cc4e308f111de271847688eb138c23a42c186860b02162c343058909c60e1827084d7070c135426f838609ba10dc1c104350e7e1b4839e87370da41cd439786d20e5a1ccc36907310f5e1b583d687b30dac1ec447189c611c2239c4e308e513ee26f84fa8963138425844ad89c212b2255c4e1095512be27084aea4d30da4934526785da499a8d0c4e3234141660e19058a36b0d0c8da528380ce477a940c723077d49fe09b814a83cf14e40f3527d807e0dc2905d20b06e149ee0869254a4f3144430c524d827249340a547e1900e1f823c2c8430f0949de1058310a4eb17d41b887af107549ce0859254a4e31d0c41d526f8afe161428f526d82c64652935c06300de0efa934c06f0a720e7a06fc0df01b600aa1b8c35f06e1144e289802123bd499e1a18633026e0b12932c4d70dea13c2931c4d109f545960b09164a49f04e4927526183560c740ab817a81ab058c06a81a48e9b1e9c3a6525f8cea0c4a27ac4d709e949762cf859d0a3d496e1a181370581496640088419086210292bd25724b205cc0ba8e38a4b339940b78e4aa4af396472081711d693d861ef83ed1ec149561af803f024a482c1b8525386da0d9c22b52518df21624357524f89c618e41c88476a49b138c391923d0c7211da925c1b9029949261df8405073d491e1b585710a3d491626f81b90df613ea18ac3410629490e0dc84faa483156c04b8503040e20543bac7990ee948fe91d923c842f09c4015821702c20c5a91ec06303d148ee29b85330dbd48e61058312a46f19d418a51ad8df246b21adc6fd06b548d629580530aa648ce0409231903a1cae3fd872aa31f0cfc0db835a8eef463c3bb522f819208d218bc341062d48b61a08675062d48ae37185f10d2d48a62ad8561223d489e2d585a70a3d489622e84889ed7025c1044f5f877e102c1cf4f5d87660eb48884f4b9eba3d2c7a483df1ed53d2e7ae8f5f07ba3d2a911c3b306e13d7e1f18f5d9ebe3d741f48f42a4431b2c360865ca43f1b9434b521d827211d290dc3e507c244b290cc18b032a052a90bc3410bba17841895215813a0822909c5df08a51ebe3fd87aea423062c0ca8150a41f043401e8293234648368cc81248e871fec3a1520b8f621d163cc87448ee3143c28886808ecf141c28486808e4714e43914739867e1c240de835a8c4f1bf4359412d83621bc426b8597067a032417c87fd10062164416874f0eee215c39c882b241208d407680ef0b6e08042968051012e00bc2ad82090ee61dc43fd883f0e32203c3b3800f0a06076c096862703121afc0aa8661062d48262cb833d019208ca903c6e50cc615ec25d8699240b16dc42788511051480e3748350a403135c37884f2a3ff00cc8e451fd8ab6025c8e7820723f7461c3ac51f986d21394271839ea3ef090c05480e307ad1dfe04e820682a721243bf414f829e06340a951f58236111a157c33b055d47ce38d87aaa3770cdc8dd41e7837e01bc11f81e6a3e30acc39151ef814a0f528f6c8590eed47ae26b84f302f247a63ff91e790a21d1a8f2c13902a1478e8c787caa3c319c4337851ea3bf06fc0f351dd814a0f5a391c1bf0e45476e19f835aa3b3060c07651d782b212628eac59703a208d28e9c0a507b1474633b84430959471626b81b3237613cc8dfc7a3100b201c40251bd86760b4c8ddc1b306a946e609b81b705d205428dbc66d02b60c0a8d8c3410cfa46b62ce86dea35713841a0867f0dbd467e30386b0a0b317ac08d826ca0730a0408581268fb3)) (q (ReplayFast.packedGroup 6 0x4d0e26084c715314d062f484ac8f9f1f3c40151b784aa46da99fc14308ed4cf609c8476a67749dc34b53398f1620ca966c6e725994cde31582aea66b1ff427947258e4a1f4a999c15f03494cc63a6817c8f271d2c3c952dd82ae199496e817ca37b200c35e91bc8e8f13143a351eb827247aa997c43d23414cb633e8213062d2ede1a08bb6a65714d41ce5329885e115a118d1ed04614a9637d92a4a64f1f7c400532589e645d498a530d8fde1ffa97dc2e90e714a561a98bb382fa2ebe3a587a2973f032c0764b978b620942564d2fb06e1290e2bd9318921b24341278bb3121a290c2108b970a922b225c4c20b24592cf60ab930c94872ebc4868a430366092c5c447778b2e47543bb85b694872ecc5d78a43264a2e24378890d098613cc43187fd23da091c59e8ac90b2e4a540fa8b97046a105c0698b9ea64b092c486530d864a4c323a7d1730e9d4c8e3f787cca643209c2db531f8e1213ea98bc37b00e60efa390c15b0cda1c8296cc6c30d961aca94cc21b04494a4e37d86750d65498e31a86dea49b0f0c8fbc59b08012ede33c83150bcb179436f4bab8b3608ca5bcc55316d71c4c3ad49bd8f46201427a490f8cfa0c5a486c9bd148647dc48685c30b8210645cf9293035202e406580ed22e61e8439987cb0b3610041e18bab049a2e249658bb70ce61334359490da3ee26f452180b903522ecc5b584b3098e12f45db8bab0df619cc35986b10aea14842ff8b79167a4c745c486f3068a15d437d84df121e243410f85831592147c931923b0b56030c1214b79a6321bcc94c8b8896d72ecc8fb89bd148602e45bc824517121bcc0d48ac9249a45cc3d0835505960b4c5b581b9253f04dc0a6524d83524a7c92692d8a4c7486c2ca8b9f082615245cb4b79a3ee498c5db86fb176626f452180b903522cf406480ed0e6a479c98f8b890de64c5c98c8b790aea19d426886b2a63f498c5db91f7263b06f498dc6fb10bd498e5d989bd148602e40d486e50af64c6459e824517120cac93192caa63303242cb921aa62f055c18e817ca5970cac96551f7937a290c05c81a9175e130c8fb8bb3049a2e2437a84f31006092498b51f7898602e40d486f1250a45dc3ff880300e6479c8b991d901da032459e91f717124c3c431831d176e0b2c5bc820b242248b28fbc1a90172130c942880322e603b406491f6a62f2cf48b99314a5d70c949755315819203b2989c4c50dce13ca988c80322e61ff48f680c90b2e215c0fb80eea61f0cac96b530d8cca0c12985c6e926130d4c983c699260b20e43ce53038fa2204a980c1b3247d4a8e95185b6a5ff10f490e52898de24a2494252e18de64b8297ec18325c94bee3b187b0a5f347b439952f78cda0f0c24c52f5841e15ca979c0d308054b5e0d592d6a5e319fc25852ef9006060c8b980ec817f161c28f40bd817e02f401552ed8c5604c423452eb82ae13140d687ff23ce02e40be52e9826e0b12954c59525514b9e06492e586a64ac407652e38b2e4b82931d2e10f3a1af493152e1a56e4b7e41885b6a58315ec37284c702b2198c1e186992582126296ec6990e9b1d3442a474982fa1d2407652db8bfe1ab296cc079172d4b5e262923ea5ab056c24c52aba556052a969c18f033a052a968c137058d4b3e03191dea59b4a2427951d9a3b205f2965c6e906a54b262ca8400a58f14e41ce52c582b212fc961c66309314b063cc8852a55b06b495652bf8e8a1faa95ec1650cfe12ba95dc6d308ed4ae60d684f2a56f06ac95ac6f306a54ace34c86bd0b6d4ac639d87a2a55f1bd41a952ada50a47a40be523f8dea48fa955c13705ed4aa60658400a54f05f48f484f2a49b104c92680ec90631e9441841bb837613ea952c1bb10bd4a8e94d84f4a54348bc048529f817203c294ec4f3253720144175299837a13ea94bc7cb0e654a56127854917654a4e1248b3ca523166c11a528f82fa03c43a4d1730e914a368c187aca517198c24b52898d3249de41c87fea4c720e434c524d81962e7a924d23906a148fe1a992398f46201427952358eea1d52917c05f00c206923a9c7190ea545de8bb9284a4470624409521b81da16dc901c73d106147de1228b3ca3d70e2c23b51d78cc6212a8e2c0cb01dd46f641585b68f2b1e5440451ad823617ac137412d868204b210bc1c3042d468e1b592488e4312d4390519f837e49328bfc3ad2469455e0df923ea07306b48f54bc186d647da3d9c0330f65218e19b91c490c30d0493b485f89be498a06ac4e101a921761f3921a90b700d491148598ce246b242bc33d245d21461a29238909f0cdc901477f8ac21dfa425c4d923ad21261b0917e908700f48d1483f8dea46f2416c03f2071201e31786568ff71bdc8cf4355866e0d52119c33d04650f2e1b183ca8fe706bc5e044f389ae13ca1c0c36107010e1e1b0838685630cec1584235867a08d2117c33d045d0ab619d82ac84630cf411847a7866e455a1a8c33706a10d3e19b834e869b0cdc1a6443986ca10e21c1c36107050e161b0838487130d841c4443586ca10d221bc365086d125626c84948933136424c440189ba1002392c7a70e491e963d387a48f2b1e9c3ca478b8f4e1e2a3bec7a70ef91cf63d3873c8313201c0c4474b900e1d2a3e3c8070f8d1f4640387d08f33201c3f9473b900e1cea007c799001d1d8e3cc87628e5b) (q (ReplayFast.packedGroup 6 0x4f542b4882d16c609dc13e8d0296c701040e687610f5e0dc43a1882d1c26042c092482d808233ec6b1828d039a1d843a1812902e635ec22591a91ae515a6020829d16c620b42b48d631b0207343b0875f0e861ebc4128371286a32ec6b18cfb067e33140b98325063a35ec2fc8b8b09a235dc2408b84998b04a467d4cbb99e20d04a204b318dea13ca2b4ccf106820d0c1a293f91a0615a45988cf6905b2d8c0208cc519763324676810b039a17343ac87610ebe054c3a1882504b620b419285f6a7f301040e6810b24192d8e5b18cfb052636029eac70f1ad2341c13e803d039a35a4683810b04fa4f52693c1530eb134460d5929496c709fc13e8d2c83ab33c41a0834503aa074c3aa870d0aae024c10d4569a7f215a468883df1a4d211e3d2884696630bec598943f16c551061a28b31287f074455d543d8dde1944a1dc8470f4a0d52a1cc6ef06a950de24d83d4a86b0d041a1833f16c62d9418e8a30a867005401180c0a84b0414a12540589b610e29fad1c10395486e1a083430bc20a5413551c1821a4832719c5cb238134ce2bd921a992719242fa470fa80a34cc65d804106be33c40f8870f192601441d993f510b51c3e0208cf103e20d041a180430e1e34b42f0827104d6007413981c50ec21ebc1b883a11a2f03e4048470fa796345c020835f19e214b41a08343068a172c719827304d209ac0118515043633dc709870f0eae156c1118d269c67010467881f1038a1d843d783711c270ebc68e4d33a80a010467881f1279634cc0e287610e861ebc1b883af23523812700c0150046357607e80c09a6750140208cf10a5a07c49e5834106860d14139829304d209ac08280230b8a14542f0821b19da357470981c906be1d643ea87570876156c2b0848d1c6634cc700540584a6501413994070526341aa02ccf103e2071c3b08743279636ec683803d235115a61a083450ad25012a18c763038d50be1d6940aa85b0d1419f8250a85748c42a854298a561542a13c51504355096086834106864f2c13885e11c25508e04b80991aa64fe46da5421a316507e3d48370816f02dc386541d8a1e16329ebc04127ad506e2b391dca833145430c541786860cfc9d25415838e504e5b5854ea82315e43ab540f8082503aa06c34106860d14a0681e2a81f2b240e5540d803a09c428881e4a817014c040540984d609a4288801d03d5501e1a083431ba24ef46b454058146086aa01c3f9109150060208ac903914ffe1d693fd80a64fee01993e4a7e7014c9f953f986820d149fbc571015e086a9fac7b10e5a02029f9c7610e5602029f8cb6b0aa14fbe2ad8756a7db00448be53eb8a1e0f5a678ccf1272a4e629f0c28127c14fa61c384fd08714f9e8c187b696f32de40e253e581024f8e38d875b03914666085827d23314f862e68d42a7bf11741c053dd8e321d82699c56723a533c66998cf0a7b7006c06053d9880a464a9ebcac903994f4e29583809a9b01941ce4d339a664f4c6a6827327ab00f490653d3807a35349e8c27303994f3e29293cd808a0ef48be4d438c8e17d2699c10d0216350c69993cb86820d0c9e4c11b0bd609c29e3c5670b194f16022917ca78720842be53c18d0616323bec77d10654efe09292710be94ef62f0826aa7770c745bd53b98ab63daa397c72f0eb94ede1d88370a76b05bc519ca3514660c7c52253b38c8e24329d8c3ad0a56014c1c353af807a4666092919903954eb60208370a757175c0888438a75320943af53a5a7360bda6a6ccf1274a00f46a693a7824a465c3af81cca74b0d041a18105021609a469953a38b9a4e862fa883d907a1d8c0e6539f833e06440a6539da2ea4dba9cdc6c90dae195a6a6cd4d1a6609f46784d4d86820d0c6a65399833e06440a54d4d84d6178467882931a994e5e179814ca72b0d0c1a2939380c6078a9c8c5970b6d4e3e194884ea71b0ce4332880ea7174e2c5be831f16e14e2e191832917ad1e0e18f81310c56095416682af109e1e0c3cd52e58de617960d792e485a317a42f242ad8c46095416882ac8d33199434c5389807a07129c3c0b9035205f29c2c52506f14e0e2ff8611244d4e060dc813909f61b0c23b537f8ad216328fbc0d323ed140e8c18502a67704e40a55313896e198c37381ad26260cb499d537d82ca19fc256408b8dee181c32c40878116021c015537ba5620d529bcc1570cca0c0a9bbc63b05914dd637384b709e54dce37a936ea6e306c45cf536f836213d29b6c62b02620ac296ec4c725b94dae3c88814a4ef49dc34e52dd864a4b729b4c5950b6d4d9e31182b0a6cb112c25853638c8e193c86d53618a8a2c929afc545165d31d663a935f08fa310425b8c4ea6bf29c42628c3a98eb120423d8c67096e31d29aec14308f14b3633192cca2971884328511d9e96217488e83ed2295045608c811503494d6e8a38f6707c244a254ac4c1098612d454a5359887a11c28acd159224d4cde0989336860b0c143c8879ca55f06cc95752d58cda4b528dec4c70af61b940d69313237a4b32521c1a90dca02e45215321901e4c828ecc1a90e761d2c8ec535581724d529abc0cb26ab06a49899353a2ea03b29a8c20b062d4d3e098862b03121e24157474f8e9e03b29a6c43d08e94d069a0815f04d14d2e2908618a69301440ed5341a0b24d041355347835a4c4a9a2c6630d31) (ReplayFast.packedGroup 6 0xebc082925496c72d8c12c47819b1a1e048bb473f8e361cfa8bbc52d0a5632641da803303fa072c3b087430e56020400591768f03517c295852d09fa14a4a378d3f247a018ca1a82a11ade044412c87810e8645de2758ddd807a04926c6c463075e49ec3924d3780825202695cd6f24d234d2652c4e309ca35149348ddc9933138c2728ca524d2326268dc5ef0a5614b436386d50cae4ecca3f4d1589c613946c692691a6d324627184e51921343e02893e499f351dc8c5945c99eb138c27286288cbf197c6694cbf89be13942e08cfe9907148c1bc44eb8f6632fc27582231a5513ae3d98cbf1a1e13ac6418d1b1a5e33d4392836310161c4c3d98cbf01fa1c9426f84e51a4210ac32385b10a990f6e27084e5014a0f6a641c5590ab633e468a44eb9906342c2758d209a371ecc65f8d1b1a16113c692947907c6345268dc3df1a1f51e468a4cff81fa10aa67ac4e309c2172c2e68d1b1ca233fa64bc3a9074a371263ec1b122ed315e63e8a9e8aef15dc2a647b398ae1c9401c84df09c213941ea83d30036143c3d985b1049e092421391df074233d40f894888f67137c272842b084a039c08082470742477c64b8cf500a21eca641d483074a343a63ecc7d0972320a67cd46719f152269f881c8a90f0a2448654858202109aa40c3af24e951ee0d986f506aa46fc9324c57a8f63454a408c5707c2342a62bc6c70daa113c6978d210cae191c2248c5708ba346aa40d4811a2910ce38684330ead520e27184e507420ecc1cc8065192d520668781a103260f84685946f02951c9627184e50a5a14ac67a92691a1d13ae1da83a9192e51bc687449394f212e462344918e4a1002231c4e309ca14b42958d3d24d236ca230c4df09c6135427084e51862311c6208c3907fa0fec27584e9092612442318461244551fe27184e51a8e49a46f04def89c613946a892691bdd315e27184e109ca319c1e18c56a8fb35249348de4a5374a6c2db547b9a4a0f9468a547989c213948f75477a3161f5421c843709fa0f0c1c0547580b614bc1c2547381fa109a38ad1830e2951c603291f8a8df138c272806507720e62a36d3cd029551ae288826ca8d3138c27084e507aa0f4c0118515088d519e27084e5015e15c41ed40d18bc209ba066c0cd01a21c32a32c4e309c23942a31c6150d6149c609292710bed517e0d0819302992eae0698baaa78312149b5c7e50f554c261de814aa5fb06840c9814aa36f19b49b591b6a58f1bcc1a7529583661bd433184b706524e3c906d3050d2d3a1e9f18084999b11fc2408b148cbf32fc01f865f06e21ec43b18ccd1d070a348e64e5186da47d266cc2930395324666c92691981203627084e50f23159c1e9465f89c613941d083b3074a323c66c862980ca0e6230fc4c7017206a4372832b25fa4a521e3c67f02ca0c5a1bfc6e90cc64c220ecc06f258d075e37f865c825f1be432f410f8c9e07d42a9405da41a483c02e40cf80b6076202ed20d0b960114016805d22f2043a02ed20d0b960114016805d1cae0a240e6875f104a0dfc2fa405d8026011402e812f241a172c1ba8377005a005400881d703921d643af875b0faa2094389843908b6398c22e8e5d073a14a40678e670c8e153c2f985b12781075e0eb94350b31075e2e583650a52075c1ec8e5f0c3e09cc0e687590faa1d5c1e3843a8c3f144413682b30b3307c472841d78b96123421d87dd0ec6075a097c045021a48340978045021a172c016810f839a1d7c412810f0be90dfe3258e62821f191c73140cfa386396202ed20d0b960114016805d021a075c3af88251cc604bc6a1405da41a01742e58375008a00b400880cf1cbe0264087875903af0734097c28f1cb1043e287855706ca1f543ab870d0872116c1bf945e819f483c906405d819e094c00a802d008a20342b885670aae172c1b2805d039a043408787590ebe32546488e671ca6461c3ab8825238647f47b585f70bea166433286e30c3e20543c88302819f011402e8111021a395202ec011002a00b40228375101a172c2b38571039a1d7c41285f50bee1b8c2ab83650eb21d5c3ea850f087610e426c845b0cc60e74a31805d1d061174743405d8c52025c8fe870d067a166409780cf03ae0dfc02e86bea8c73a24767809706fe1c32406c80d22f309fc1498e54901b09cc28a85cb06ca09bc13682f90ae2159c2ab82930512399c7298e5727720acc8bc8e510a5a2032906c0451cd200b400a801128c648329aec10d274d4836086920d26b9518e0228e69051a3ae2a30d19b239d517e1ce8e5ca8bb002c1c3545ba7ce10d2a2cc6470905515e148816f2349515633984a8a6bb07340e4827d050e07c474e8ea91cfa0acc9ae851103d1514e146816f28a3466c0e6544f8ace0f5aa26c5f3289715ec2a654498c8e1532a23c57107b151165b581c8812b0d9408780950e19510e29583ad00a60e12a20c2911c6605bc41d8743234950fe1d69138a86b0acc0f453f98cea1aba9a4c52d26914f5629583ad0aa54d76139828704da0acc7544d7b9af60e02709c8491af74f9c21b4d73856609b26b1c7dd0e8a0492693d20d239d340e36586c30c261aba67dc0ad015e0c5a67bc63d26b933b62838505080a0e6c664c01b07ad331601c80331c8532ee108816106212d8e69381cc905b00f417d8209230e1d640e645698e1e)))) (q (q (ReplayFast.packedGroup 6 0xb22a45c06f23bd520e03594829d973b2c75f54899da20e94762546d964a51b457947698ed21ee43ec5483857207a2a40c3e7080151fe0a28476a8f306cca36547785f20812a38c37d08d151b637a89bd0f4d519e3249154a8c304542235259a4b213d2a2fcf3507be3cc279ec3e11e795176897914d07c23db2a2bc11304d9514e032839aa7cb142428282b3286a4f8e00e82709aeb00cc6ba53e180725182693c0391a4d20b613c882ca69f136c9a74e33852238ca966c4b72599466601e9198a72b0b9494f52e38de64b8a973c1af25cd1d1e1918746a2af4e548ab4bc1868a2f026a2c1b11a894ea601c81c889ab00f426a412f868204ba9bcc03728ad4936069924ca5ef056c97b5315835e4c5291fc1b1247d475619e91d4a69307dc9a44cc5808233129aec32526f14b2e0d592ca90b70d7c42d47a78dea1e9a943c6fd250d4cfe04b9184a66b126c1ec53338c7a4cfa98fc4c525114c2631182ae8f9f082c1e3440389e61f3c20152778de215ec93b934681f7008c00a80fb018149560368398a3eb14c41cd51a980d206928cdc28d04ee3e4a8bbd17704fe09f47e851779f1a0a4c84150f983e233c26bac1ef27c601ea6b8d23b22ba07a26b2c2d104dd275e23e89d69aa335441f483df21f1354687283e321bd352e18d831d147d352618d831d1475351e2d2851e9a8b03249a9928490c71bd44314d41819616542014d3f837a4c7a69ec0ad09460f6269ac6c50d9a1ab268ac6f70cad03560da80d5010e13849994cc18c1e196a61cc1b126e9275e376914a878b462c3ab83c52885270e1d2927c80af015c326c52508c306840c9946c80af015c275405988ba4eaa02bc05700b1033614a826c80b330e412c8c9700b2124c6bc40599872096464b94651c12043468a925480af033497e80731872096464b803f06e21eb43f387b10e8a1ea48c5810100ae1174a2f846100b235d4249c10b04fa495202cc46119820414249925480af0964231838709121214005805900ae1934322864f024206b426181a109c6064c43184f31002200c3c29173056203bc4e189d7198f0ba40a64cc189c61384644c5df088d30e60d08193029613ac27184e1187236fc2ef8447020a00f466393a6987313ac663803d26b930d62f08618986700f48cd81ca89ab0a1c0e54461852a1182249c27d051a3592230c6cf03361784159826d04d6007469f40cd9a8e06840c98493019a34f42758461029503362758041092609641d48c8906c2118c26f84e309aa13941b887a90f621eb48c587d50e8a20943f38c331a9230e46608d4508ba10dc6158c35070e033402c83a9024248943268159035a1c7499a4cc189c613841b691f50896330261cc4e309c204340858d451ca234d2619c04104b20ea41b887b10e8a1ea48c5849308c6137c27184e1187230cc61a8387097234e600581209873010412c83a906e21ec43a284e309c211746a2836d23ea34d40858d388927138461c84e306da47d469a82590752124c69e804106e21eb441284eb27c23544085844b1a921ec43a28d39824205cc69c4d31897e2a2267cc00106e130e66a2825908ba124c69e8c391a820ea42318cf90f520dc401f84ea998334d49f08d50987309641b0846328ce34c4a3c8cc10f6630e44068d4b0ab635c422784491aa23514086845d0b96140e28184389ae320346a5947919820fb469e4c399a92124c69e947907d63302249c1a103264c22230c25907521b1c26f84e30daa138461c8d4908c23504a3c8cc102e229c453a8a7308fa12dc2498a7b0c0e195a61cc25907521b1c27186d5089e195c6b88c39089211746a2446184b20ea464484e31a9211846a89177089a33046a2817108ba29c2230c3a90d8e1b542f786470cae11828bbd4791a82138c270844f1a920ef42268d4508ba123c6194d9f908647ec3bf4d719aa2191c6a34cc785260a346d7828d1a2a36740d08193029a09641d4827d051a09cc367819b089a113c66385e11a72018c159826b1a7f078c11b8316998f138c6be8d7508ba34fc6b89479198e05c41de8a709a7f138c270848f077a30ca68ac28d1b5132963dc876099230c74093471785660bda12cc25925f90f6e019881f0ec61c5a12ccd151b3e345412c850f194a32441ed8dd901f2010c69f806301220ef46d9822307be37a26c6c28d09d534de9f881ca994b096428887b3194a34ae01e9452994b138c2708105021a111c6524d15877633d212cd4711a7e096469b84ea84b313ac12c8d2b28ca32946c68d151aaf00f40fd93f499331d0c8d44259a8e234fc03181a10daa094c12c82c503d10966a388d3f247a4b3c275827d1932089c69f8063046e355c12c8c911a2f010c68b4259807a096264ccc9909d5096604b81cd0eb2461c0a9820709fe096264cc3a104fa042c1de92551b65118e294852d0a5635bc64c947108c613aa6c6d4711b19118e296852b1ade326423185291a7e34de13e82871a5634dc68a4def888e115a6b7c07325f934ae27184e51a55118e295852d08c651fa68dc1fd03951e0600e81e884b30a841598d6f02160962392d3a90395118e295852d0e4a37bc68d878108c5346e295852d0e4a37bc68d945f0a5206840c9814b05ca51bc91e8d3e9b1b34fc69bc06328691e0632384fd1a6d1c96295852d09c613843c08ca5089a177c3928463088e) (ReplayFast.packedGroup 6 0x1dfa94ec6f1253a16da5f6c83117d9558e5748b0305aa2b42a36c61528d920c6418956aa8db0a7c36686c529be1b4cab99563084a563c10f858b0596092c2ba959328da497ca8b9564a8db1b34362946d0966518aac9c8c111b21514469546d8b1e1b4cac8946d267a3332a36d46d2b1655d2ab1c6cd0d8a537ca52c247043e105c07a810325ee1854366829d05ca4864a52546da8da55e4ab1947b15e555eeabd8af2a06f15642ad9036ab232ba44318afe8ecb0eb402987649cef07c473b4e7b83fa07c473d558f88161092a83c531081616baa81d5072a054ad641892b4977b308416b8bbcab1b2bc456a82d5164d562e0d981ad142151b6ac5946c906320c4ab4558bab16558c50d558baac64b845784e7983e239e271dc1f11c751ca639481c4959301045645589853e0acc14e5587806601f439481cc9cdb07f40fd8e6cab0b14cc8ef4e6d83e239b2ac1c52d03e22de2ac0c10b021a3a52735c1f11cd555fe2e585f6aafb07f40f88e6eaaf72b8c18e8a1c9aeb01446ba556d863a55b2a48d491165555e65788a1b063a2b82a76cbff10c6311257dcb0315fe11f457d4ccd999a53b2abbc29d294b0c5ca525575a6c22c9aab9c6091a291d960198765039555c601e8e5aaadf184c293556d82ae3442ab5c6f306a92fb654b831d17d955a637985b6aacf26f48dd55658386351aab1c6f12545558660f854517f946fe0d986f509ea46fc957555f8d9a1b14a31555d86d20d9c1df4bf197e20c7c1958a5697e32fc418e8a9aaab7046c22b54a5a94a09c2aacc7c30ffd1e569a3879516792fd69a684d294b72fd418f832b14b52fd6550831d17e954ce3699532aaaf148461a5555898213ca92cc6ed08fa49644eb555392fe2782aa8c26d0a3645b2aa7c195033a02c48b652a78ad6101c1e95149899e1ab288fc50904e144760d892a69e973da41f3914890bb3d2c88e885d07de0fac88f52a78172130c953554d93c20cb44d9554b80b6076a4bfc97f13020c944e55549899634faaa3c57b0d31551626886b0aa2f1b3436286010d62098ca8b554386420c8c536509fa13a42941ef909eaa531bbca94514b808603024bfc31f065625fa423c8472295550636686c509a2518aa9fc5630b1941567cd827d20a954f60d984f4aa77162c28f553990721a4a924c6f5249154de26686aca943016ca505535aa6a0ca4195897caa6b263419389be8e9b1d340be553388164cf2a98c017004a03029edc01127b554be1d68f50a5b71b3436292daaa5b2dac0e3552b874a50a277ec0391df954a63718c22aa4f42dc1d290aeaa4b0c845f0552386422f5aa90c60104be0a62a52c6db0db2044ca52551f842202c2a8ec0d1235a115aa8dc041007a3f0aa8cca6717ba0c9461155178d560a7287bcf3921ee0f848715515863e2952a89c3e11f8d54468bd9348a59b15ec966550f8bc209b2a7ad4f5170e2f7c1908a68aa1b1bb43778c1eaa1709fc7cb4bcb8c42188c5e5550989a611242585507875e0ed47555505865a30a2a81d0e307663acaa80c531072d34d62828d34a9ff309c534832517bd53f653684b9183944de89b83ad1dc1297618d83270652297280ec52d2039534e2f094d2a9f71b3436284cf0d6525364a68949929253ec23e8946929b25344b854fb89022522a6dc6ef0de6312a7afcf5f0a620efa4a6c96108f625324a4c95d08fe25225fcc48108fa2fe269ac5070b5d2ebe3088d3482ef06ac19394db175e05daa7cc32706522a82a7bca2306562cfaa7ad4f514820c745bb54f5864e0c6c52c54f38ad60f5aa78c93111320c9c48240a18142027c0d254ef8022004c07254ed964e11ec58c547fa8a651fa233c6ed035a119aa65c6d3267a14c4a6554eba67a53a6a748c7108f6312aa74c48108fa30daa73c45308b2177c30c54d3a9a6115aa72c3b31c91538e3249152a9c3130c81c54df8c2a1abaa6ec1d126d9536e0d5832706a1533e17294cea5ef144428a85ae902b137497b866d10291d363a6922aa9b3133c8e8413f858a0b0c09f91dea9af4e343328325109a1a5a40ac7ef10291db6019876c9a8f16a46a3446789ea119c40054d584c60c5279ed0fb1e7a439a8e5d0d3239642ba233c84108ce17bc8a554d383860db42f5851ea9a3097c16244678c5604c436686d30fbe1e1423354cf84be4ba2a66c39f00da0b220adc66d02b6125a233c467266e10bc12985ec887f10fc90e54cba8a64cec1cb523983661bd4260923905b24e3aa64c1ad130149260d983272491531e1f78f46a98b4bdca61d323249930ce0868c32a9331b143699498a36f13648db54c18dda13d2a5fc023003a0392a5ec25d236952ee0a182c8a97304c423354b78d8a1b4c32b51b7867646daa5ac6ed16551da63b480cea6730cec315933926d952ce0c584aca963134422c54af9f860e947e554ad8e361c42924c4c3249152ae37a9248a9531bc427a44ed8de213b27aec4cd095d3b2e7ae8ecaa94f14ac5bc46178c2e149a743c0331d0d529608b81a4a18b43147968f2107be3c92a51c6910d1a4362342c685101d52862978388a93f00cc3a083ad00a61d92a4ec143058d4f0e9e1875c819f14bc067549b83560cac42754998c16195aa4bc7ef0f3952560ac9331268945e68bc8e6904fa3a72a49c03d03911d1e3738746a9232bcc16a8ad6a91f01ac0f4548da35a)) (q (ReplayFast.packedGroup 6 0x386ab1ac5cd0b9635f66be94651c1958ce3558f3a8877172c21d56318a464f1ab17c0470181057e0af811c96d707f43a08b6b27a958b6064874eac57182c2fe851eac530d142d586deac3738f413f8e4ea32b13348ca416382c6586aafcc0432bf1589e05483d6a6634cc434b5625843a0f1ab11c5210b19588633b851f079a12bab0fc1650cfe0c528c7c2f5231d582e42a87a506a5177e1b585212c15176e2ee85df0bb6067c23a561d85ea0942b0dc15f00555866179814eac2f0bcc32c5307a60e0d42b0ac19709614bc60b292f08cef19dc33d851eac271a3c147957eac2331ac12789f6ac1f08dca45560dabe657f2b05c5670a3d582601c91c8ac0f137426c809d0ac20f2a649c28b1925581637f95beac071c04adf5601808a0ee44c254598ec21fa46e184db09ae51629b5d36b06e157fe1498d1aa6d74dac241528d86e24a34afec5cb09b2136c21a55fb8fba1d8c42155f9814a00aaafbd1832bd557d626d84d7090a57acaf9c7d50fc557c69f395eaabdf1f9c3db53d389ba136c9e955ed8fce121226ac1fb09a957ae26c84db021a10daaf4c22319dd579e318921cabcb014c1c155e384e64f5aaf0c2231c69577e291917c80ff00bc03f54a98eb21d02993c7bb0ec61d02234d4a9264e11a2aeec7012485576e346857ca5bf034c96f54ab836652aaaeac3430c661b7a05fc581017d511e0579446a2bb01bcaea41eba2ba07aaaecc29304fe3e2aaebcf47074a3d42aeac5390735574e1d49176aba318e423b55cf85a209aa3c9c157167a1e4c9c355cd9d2e3a441d18e8eab973f7c7e383dd1fa957262f385e30dbd4a4631a86df0bce11e22eec5dd0bb61b7a423c1af0dde211c1aa4d9381a64a426c8cd931b220692ae3c59b03a2215aab3c6f50366559aae2c62f0c5a147aa9dc5832a7556ee0d795baab8704dc0dc82ed0299570617692d0ab7f18c432b55bd8966218aaddd37b01dd4dbe378936ea8771bb416d943b13ad56e61e78410ab6f1bdc35655b582720532ad9c3bb130956c62fd8d14810b18c423b4083810a000404155af872e5404ad6c5350dbd52369c5948cab571c0427d55a98a8a2b1aad3c1bf0485322622c8c8908a501a60348398aaa306bc1a9548d98060c6c5f54a018262280296fc59b23ee4b7c11a477d89ba0cf42cd877d046951c69bd80eca3ab165495a4a018c4211fca3849ff8b2a04a24e6d255029527162f08270935b070c09981372aa1261603280908f0f15b41e941878ce6061c50087870c0e1b0436586588f0f19cc4c289d9030e0bd450041878ce626144ec824d0ce626144ec818713fd0ab60a193332342522ca4641878dd619cc4d685970cea273419c8661250e26dcad282e9133e27140e88623055a1e1c3c287791022061c8ea55a5836e0d6aad1c6150d69182630486b4930b26141a38250930b19cc4d68985140227c636589bd8c0e34524c2c6730cea273419c86610dde568c4de84b310c627f420c89f1130a569418e834eab4719cc16f899e937b1bbc3398675139a0ce433089bd13ca107c20a89fd13e2135c8dd859b2b4526f637786730cea273419c86c10cc226f44fe841913e256941aa81a709f556962cd84dd2b471e8c3cd87d1101e4bcc310862306f627d499989c4937b1bbc0d991bb090226f25d5cbab23ee4b7e3e8877a82531bcc96f834e824704a40028122a7bb07bc02893dd038956860c18400a2770eb489d559f821a042c838559d863e283aacdc5230b19566656f8a13063a2ba25ecca6117b20c94606559794222bdc1928adcaa330c7c54f4bf197e25462acac6f10dce309aac9cc4917fa0cac53a5441806e5102a94c6ed2a515436375950c9ebb19cc7ae485f8372217a979c59b25e54ede01a93b69a3700cc68d54cf8c6e533a21fc635087d527631e949ca91714e4a45443386ca10ca248c4dd09211dde19e87769ebf55747af5563aac6564c16b82df17752bee6668afa9ff707c47fd5593978a0b4c60051f5881647d2ac7c5470a96311461f84b914ed45160f69014a24f449c7b283e1228955de0f89000aacb07c47fe556188da111aaafc1f12019550622b8e510539545e03291f4a9db05140d254eba3da4752a6fc38b26650d2e080834aa9a307c480454a580c65612a36c1950959495e526816f17712fb60f8900e979f07c48014bbd83e240625dcc1f11ee529360f88f0a8697093caa0834a8db706ac41845af83fa495a1a5c6cd0d8a0d2ca6f4467977a0b4c16f8bce8697091ca3686db0d9a1b6436285630696119c20b85af247639b2233c34b0b16091ca3684251cda144c5dc434b8aea091ca36824b0da60b2c17982e529a2529410f957d2b1e4cf4aaf84b308ce53ac1a58bfd182211fc610434b8d9a163c19b9219062e29345f6817f069606acac98a96a9d7163c369886329d64a745fc81ad14d5119e125946d0aea162c17982e529a25294ac784250da64cf4aaf84b32afa0b2c2c794ed1d9645f4abb80172a2e119cab0956517da06ac54b54eda9da13b4ab28bfcaac3558461044678b1e51ec276893f184a2efc6098a6908ce351aac9c777145555de0da86cd0d5648640a5819d043e55daab2c83103564a6e2a38a9889db1bc494d84eca9a3091c2994e7983fa39e25dcc5ad0da606fcac285331a8e01aca6845338a660792526ca4d063a2ee291ac561246a) (q (ReplayFast.packedGroup 6 0x172c1eb852b08ba0fe46c88438888b02dc1d08d38816f113c0af917d00ba02dc1f3920f211632c484140b7821a0f9c02980b700a6422c84a83d907ae11741d5848d07f2384a0afc36707ce0fbc286852506ee0dcc0af802b009611148458dd107b20f5c6769091091a0fe48419095021a0ea46f2c45d1c2511161b383770a1a057c015804b06e60f9c1f7844510861d648c58de5089242248498d7b07ae0ea4a014de586e642141eb8ced07f241ec84683a9109135ee8448ced20fd11161b383770a1a057c015804b016f04341b280370526210c9f080b70eb1057e1b985250a0a00dc1f383ef088a057c84390850877422c2e5864705264e820afc01d020a0f641eb848d02be0fe409e839d0876424484a9083075214ac22e8d7a9b2336443eb443b8526210c3ac875f0eb61f5441287130876423483d8647075214ac6bb4445889211141ec90889a4f0a4c6934dd1a1164cd484c4dcb8e8a1cb409080b900f937261db907e9b4b0fe4a214d39806e1d040fe87611d0e1d0c39580b91a7202026c8c7b5070135dea2585f89ab309fc14782931f11347668e827d051a41aa68ecfbb04ee3e62670c19d031e02340a54b7b8c66570259fd2b101d5294e0d480b92631291e18e92b69467055c192817c944b12fca4a4a238e06463a387c1ad0972480498684968da307f4a4f41eda42618620eacda50e1e025468e81d503da05cc2278e1683db28cc51281ed0da20d043648191068a0cfc5118a35148e13ec3598a3f0aea16240d986f529ea165c9514a478e1e025422781d494670a3468e4a2583aa1c3c04a844f1a3a07b41a0833f1c2e05cc41eca3314ba550c52941d59a3a07b41a08343068a3894148803d107a07343ac875f0ec620945128e1f0d1a38cc5bd891116da2cfc70293cb1aee042c2e682fb03a9289668e8e25052220f41118a24907b347471282910e1e025436886c90d061ac441e84491c09289668e81ed06820cfc9da8ce083ab07546ac41ed9a3a28946bb93cb1c0a291c70b8da502e604341398cf1033e068c0c88199007a049c8cb87430ebe20ecb098e25243636440f69388948f291c6d2483d8b9620f2523cdc9144a35dc9e58e051c4a09cc68e803d2382472241ec03d107a17da512c2531b96385c6d28dd11ab20bec1a083451a3a05cc5238a249ba30d141a093f71be6087c70f825307c6385c6e5c29d1b931c3c22780949b77039c128470f8e1e35dc1b78d1d0ad2042c6dd470fa7961c3c1b784568e1f0dbc38785ef1a3a50946ddcd2b1b4936d60528d5c9b33138c9314d8985a209c26bec6e51a6535a6284858c9aa7116499a845690371f9c3f2881b106e154c27e8c9282ff172c08693be81e3043469540eb81d605fc0784d35832a0c52688c6e902b212fc6884d07896a0f0c67ac4f3261a1262182c31d256e055c1824ccf8cf25352645c6750c4d1e5e37295468e5f0b7c8dd468983a203242cb885725f203ba2afc2eb0abb18cc32e44799a6a54fa1a4c6d3294a0b1a19ac56707b10cce365847886630704112432fabb241e413e8fc8855300e40e6872f01750a9e28b850b0b190a96282839c84af0704ad34229a3421c8a0e9d3332916527204acd9906820d1404a8d5327ee087c10e8db51b960f9c667409599ea09cc67883410686025417d8d6927921c3c6dd803903a6374490d8d891a0e07b49fa41d3812a0bec6b4870f00720d0c1a093c91b7647243b0874326f2341a04ac3410686095c6b493c90e1e36ec01c809524360aa46838dd10ec21d0c9bc409586860d0412b8d69279236ec1b2870f0072508c67a827319e2322c19a8d8903da07143ac87610ebe461c39887970406082411582290abe15740e982a7054a1c6404a810504e217846e8832f02da062440983490d120cc2197c33301760cbc34481af244515766788d8903da0d041a18acc84af095c15480390ad10aa69e88cf484af33d41398cf10eb2461c0a9855d055213fc12d8257001a074410142a98eb20aa42aed1871ed615a2154c75902a633d41398cf109fe15742af855b04ae0aa419f834115ba372c64583351afa17045714d7d8de64c8267accf51a0e33c4692c1f1233133d61a083431ad2501c9e48dbb241e341a523ccf106820d0c50781d1148d339e2968550996310141eb47b3812e1c323b6c4df09ca1ecc21283a11a4a1ecc6738dc909be13941de842b1962039c70d876c8f6716c469287b308c6154440f876319ea07223d9c7b309be13941d094729a4b58d467ac03d1a49339e67a85b119ce32c41d980412c6a118c9f8874099eb1ecc26f84e519fd339e02087b32c6a118c0e4875b0e26339c2a885b109be139407c842a99cf0e841d28cf51bc91ece67380392c6a383465884e109ca38b46e487b31bf20f4c28393cc8f67339c04c8e0d196238b46e4803903921ecca348e311afa0a4c9d754698ec251bc6f283611a4a35f438c805b00ad38b667383e11bf20fb471651f987660dc2716c80d1c5938367068e1b89c61394028805328f93836673803909be13947068df906c602641f083e71b9238b42e08d25084a35f41d083b70e2258d46f2871b2815383601c84e109ca0f4ca3483d50a1e3834049801b23f20d94b1b8de50f76386cb1cc45d276158de0078d7d1a491c96392957e9afb04340858d7cac6b07c402b8e312c6a349414993a10c8e) (ReplayFast.packedGroup 6 0x41cc08183ef20ea13e41d08d390ee61dbc3a187b90e260a2c1fc842b0b621534327872d828e415a145c52b070a46041c0800b08ba41c47c5844b20f2051c092828b20ad0b1616281e2886301f41f683e720de040c1f7907509f210c4215840520da014c1fc802f001e0e843c394750f761c7c396884902060e840f9905706ae09420f9c1f30101212611381ef019d1e1e03e83ed07ce41bc08183ef20ea13e4218842b080a41b402983f9001e0e847f6878703c607a469c85290ee61ee41c2478780fa0fb408183ef20ea13e4218842b1fda1e1c162c18d23be094429b835705891e1e03e83ed07ce41bc202906d07f234e43b987b9288510c60178073001e0e841f6807d012a35b41f7907507ce41bc2d885bb082a170c218906d0ed23fb493492810c7a468436f849b0f0d1da6296805103ee17ce9198550886301f498b800f87da01f41f7907507ce41bc21884f90be641b4081842707f2003c6bb8e8e801f10c4081800f0e23006c00980908be713e42028103084d10c603e83ed07ce41bc00780a9015a006c04a8d6d07de41d40d2843120da10148fa807f073611bc28783d309421b7c27b85c3084910c603e83ed0e223fb42188e8f20e60fbc83a837b0ed2191c83c844b20e211742f9476983ee00bc8bf471180fa0fb42188e8f07ce41bc0e7874520da4c9ca549443230e1daa218c07d07da0f9c837800f015a02546b6801302024a8203fc40524a9003e03e83ed00fe3fb40078e8f03ee014401783e720de0fbc83a8431205e14b46b38d6b20e60ed438887690aa2154c2da85b30c9e19140408727230e45ec9dc9349266e1e1440888bf0cd24fba3b4c07d07da003c7479073076a01fc7f681f700a200bc919471180fa0fb40078e8f20e601fc7f683e720de1c442f984050e33109c12784248e230fbc1f6807d20ea41cc0078e8f07ce41bc03f8fed0be6101426583d48be70fb403e83b503ee00bc83693b10f761cb4a05400f80fa0fb41f7907507ce41bc080800f07aa132c213400f87da01f41f3906f07de41d403f8fed086240bc04b852d07f21014836805b0e220d8424d93350a2a3e2c01b87190fc617cc3dd800f020a111c225845b20e641e41d4864709111c661b0918b0e1a0e24082845b088d1c4603e83ed00fe3fb41f3906f080a41b402d83f907de41d4218902f012e0d847c580372b3e1c443da85f390920ea483944318ea615c49ec8d3d266a41b42f99071044e41cc1d4845d03e21da203fc07d07da0f9c837874520da073c1f790750ea602546b687190a1e48ec69e83d709ee170c1fc8409085a039c0818101034a457c74783ad00a6510c21887bb0ee61cb469c807f03c607fc15c90568e3301f41f68d7b230e1d648e78f8b051a417a218c7b90a560d841f783ed00fa41d41f3906f005e014ca2193b107f24b7c8c983d5205e126c04b924120e210c438c4d7b839e0fb403e8d39259e3a3c3b5807d07da0f9c837874520da35de99394428ed70f9c1f6807d20de0fe496f91930ed534e603e83ed044e08dc3b5d33f205d1d4e2b684a107b11d16202915c8be70c549fb4577abda1eda281c0a908120f5221dc4a10f0d01f621d807d07de3e5422784491f323e4c7c880b58752117429583610c8e172c05a800b070e1edc8c587b5104a205c40585770be510ee03e83e708760edc7c6443b9f1e3e3405bcced080a45f4008801327d60e6a03ec07d016e0e841de83b71a723a4205bc3ef07ce02dc009807d0a0600dc8be8525087633b46fc907d22ee1d1221dc0370876421a3a2c6470b964e82281c50322fa35ec224907b19da4212281c50308923722281c3b720f502d62e5852b08ba191c21c87d70faa1c4c41a944c80fb01f405a84490526210c28187590ebe20941b0852b07521d14846450380fa02d4224829310861d643af875b104a1c4c1b0852b0e8a140c84647458b965044abf407d816a112422780b7212a424403e8e9d077a057e00d8013236502d605b801307de1d1484c8525089a45f40af9093016a423a3a2c3ef0526210c295875f0eb6209438990930752140e3238d76816f0f9c1f780b70a1e140c3a28449089a422484c90930ed636423a2c0b70a1e0f9c3a290850ea641ec3b5c3b71ba21daa3a9c745211a379428147458a0602dc2ab803707ce0fbc1b2810d0e8a372c0299093210e14ac2278571212a40c42e580970ea5372e05b83ef07ce1d1490785070a1e37e41db917d00220e6c20290868e8b140c05b85070a1e0f9c1f78df3016a45f4008807d1bf20e6c2029089089e422a03ec10d06ca00dc02983ab00f902d60868365006e0e841db8df900a601f622e8dcb09fa0e1c3dd87450e5a003c09080b500f937e683f844f210537ce0868d269b97043401b805308ba10e46e587dc9ba30044202839a8a070fbc05b850702be1124227855707ce4f3474a8e931d3a3a5c1b2810d00ba172c3b58e9108ba14ac281415fa79a3a6205bc3ef02be02dc9e68dd11d32112474a4dd1816e3744224908d07ce42141eb840520f637961d58d389ba30fbc1f380b72112423c1eb844d1ba210148498d91a0fe0eac02982931086561c3b080b919631d0c09140b782be0f9c1f7810d016e42241ec83d7279a12341fc84051d3241fc849844580a60eac6f240b7821a057c1f3844f016e0e8422293cd076e3a7474b8e931d22))))) (q (q (q (ReplayFast.packedGroup 6 0x3e4c4b886f112ed3e4e37586ed12d93e3e73d8e790d2255f245ec24511793e2617887389ed70dac1b694549e874bac9a34e97a5924c8c4254e9586ce0da41b58f4f1e86107c49883a31eb53a4605c8a329c63133c4a248bd849222f249ac36d090211ec4a195e7126938962a289429c3f0da41b68919827211ca45ec8bd1c3624cc43989191c3e389449f89450dca0d9c1b582a70af63b0c76c936907c220bc716c73b01d5389648c887306ce0da47124699864a1a6270fce1b06d60db470f89370ce612a4266842a9c3f2464439836706d2387c712c079077e24c242fc6fb10bd387e49f8e1b1266032c7124919927e21cc70d8933019601cc48c89451c3e24dc712c89503520f0c07792972591387e1b5836d0ce6225425484b3099a24ec61cc0b918f9246649f8e1b1266165426e836906d60db43728c39126e4bc449383390cca387c48c86bf1286186c310933d1269387e3728e1e987324fc70d89330dca16543318c391232387e415857b0b6d30e649f85471285246637280731c3624cc2ca84dd06da30e4af38e1f126a0bb448c833b0c561afa70dc5ad1c35387e372836d2bce24d426d807306d6165470f893b09be206c910865d0af6575430d93691232209c415833b271a1afc493866325e224da70fc0cb036203bc8b98803268e225261cc36b06da1b0436287010dee386c49d8945126606c406580ef22e6200c9428c39096612a449b4e1b86d20dac07184109c2f0eb488946b781c61ada709c2ed253d38362bd929c9c0b0cac41e4a5d907a29749dd4b3d98462cf45ee4df99f720a4c8864de5851e34726e8c6a90d461b7a6e5c60d0cb53726202944e9b2314d431e8d4c9af70ba492d4d7782c2547a6b3c5350c62353269cc5a12a2d345629086568ac7158c2b286de99273f7413f8f9297e71a943548458811718cc0454a59a9fe324c52c832b17e5324e18e951897c7141ca0c48bf819e046c8d04849850e503a40dc6d30d8a19722afc7030abd1f6e1a280db015a06923dcc32d17c51e1e37e93f88edf14d4318839e8ed7134c24d84568ed3191c800472d932e0b544c94107820e3772387c6ab2c451c3637b86af0d963452281c20b048512260ac870e886306b425c84f287a3130c94e42c585ae2d92114c1b1298107ce09b948e821f482c09140cf8c7a52ea054c2130cfa0c6203ec52d021d01be02881f2801f003c1d083ed00fa0f9c83780cf1d1e0eec839906d0a5608a4838845d058a01bc1c3838100160fe41e9848d01521f7421b40a9801e0e8403e83ed019e3a3c1dd906d0a5641cc114907108ba01bc1c085030eea1daa037c07d07da140c7f6843100de02546b683e720de122405481a5019e3a3c91787bb0eea0f42281c43100de0fb403e80951ada0f9c83784890152069400780cf1d1e0eec8369073045241c422e83a10e591226162843100fa0fb400780cf1d1e0eec8369073045241c422e852b00de0e8404a8d6d07ce41bc1eb83f908120e040d2918b102e140c2448fec8a07003c1d0807d07da033c74783bb20da14ac839822920e211741f3906f058a0f5c1fc83810f761dd4218806f012a35b420481a5245e0f4669c813703c50b1603e83ed001e0e840678e8f20e60eec836822920e2117429583e720de143c2b8902f0a0612341628fed259e089c99f87730f721f6c1c3800b086d0b161f383ed00fa41bc28183d1079a003c1d080cf1d1e41cc1dd906d07de41d408084cb0589140e1f383ed00fa41bc287809500de033c7478d6d0862003c1dd906d20e608a4838845d0742140c0d2870d1fda1cb63ec918909111c3609b923c89130fb403e80cf1d1e003c1dd906d0a5641cc1d0810f028a415a218c07d07da0fbc83a83e720de15d405984a3288e0892114c3ed00fa003c0678e8f077641b4295907300de0e8404a8d6d07de41d41f3906f0936140c08a844b20f2191c11480ad1a7a0f5428a83f9088e116c1c087b70fce1222114c07d07da0f9c83783ef20ea35b404a806f0936140c08a844b20f2511c817800f019e3a3c1dd906d0a560d840d28139028a111c7c590570b8a4fbc41a8c92819f01bc00783ed00fa02546b683ef20ea0f9c8378073019e41c424d8503022a0efc20283d507a602b428a95610349033e03e8073001e0efc03e83ed06ca10bc017800f07420f9c83793d9080a40bc11480971fda07dc0288431019e1c32218c727010108a611492688517516c9d840cfab3e3e2a037c3ed00fa0a2c0678fed00de018c1df800e819f0fb403e810307de41d427c800f07420f9c83780cf20da0eec2028e8f085600bc2d88768819f0a2c00d83ed00fa040c1f7907509f2003c1d083e720de14bc83984310f76462c38f8817021e415c1ab82c5082a094411381f1019d0b1621583d50b62126c162907088631f64a3a845d07f250dc838428b80fa0fb400784311d1e0eec836828b1fda016c295907307421dbc1fc83852316205c087872c8edf01f41f6828b1fda003c2188e8f077641b4839810307de41d427c83a1012a35b41f3906f085616c42dd85c3058a41c424d95c907aa008c7c5844b088e051c83c845b20ae191c0fa881b09110b1622e87d92316205c0f89428851701f41f68103001e02546b683ef20ea0f9c837828b058a477c20a85c30a1e48ec25083d2851701f41f684311d1e003c1dd906d0a56) (ReplayFast.packedGroup 6 0x220670d841b083223b443b8a4312bd1fbe196832b120e3e242764495883a00a426888c9117a13b424a8a2311f2093412589771486220224aca2312f1107624a87ef11bd00a670f84b306d60db420e802912ba256c97884cf1252258c332935d0dce0c94426c78f109a494c2f78696805310741b4836d119e11ec01488df11a623a422e828d1ded23a61468efa91a70d9c1b688d308ba4f5c7a248d386ce0da49eb8f40805300a44694873a2321174887402982de11ec28d802906ce0da41b5836d122611744398fbd27ae09cc193828304da09bc27688e91f3d244e23d816f0a3600a41b3836b06da21cc7e093d704e60c9c141826d04de13b47d188e9a5e20bac4b348d3892a1fbe1f0836706d20db43f748cf86ce0da41b5836d12ca4bc4267892d12e60c9424a88df07c21fbe870845d21b9107670f87ef119e25c44ae8953144613b446988df083a23a44b6441d883a02e443e48e991be125470d88f307ce4b8a469c36706da0cac3e68972919f387c24681590fde233c25988d326020d9c1b687cd1191237e1b4836d1e66117479b48d38dea06b4259894d12ae105c70d888111f202e499248cf835a22f427688d31446253447c8957082e06dc19e88cf0192237c1ad84d291bf0b2c174934f1245234e46984ec91b302e46a248d394462582467ca2311012326195832712f2244c462c60f05e60a7a3f7c48d1c3e12cc26983ff12e2181c929449586d20dac1b690eb08ba43d21ffc1ad02b20ffc2768495144612444b043ff878606b40ac86f509e61ff43f687ef0f960ffa3f7c36706da25843e6c60708ad125645e84ed144623e21ffc499092a1af422e83fe89230f0c19e924d0b36034c3e684910fde117c24a48c38786475a460c36b06da498445b892925e2256a45bc1ab02b205ea458c6630dd21a5a2b0c0990ac20822439c36906da3e4422e8f8c8d330e8c9eb419b83361b7a1aec3a521dd00861ae83a110e604044398021003202421aec36706da0d7422b45d3851e0a347ee435d86ba21cc013836700320db422991c70a16145c1b3836b07f61aac2c685d30d3221ae12684ec8d330dac1b6834729e20ff4978841f09a5174e1b3836b21ed0ff67028a5c87f74d6c1fd83fd223514be893892722360f947a3451386ce0db42294465a62204b21aed5e306b90fee1ef88e886bb0d9c458827307f60d743ac951b03990d761b3836b223622dc1b6912306d244441ae84650a2640548a2852f215e1d5c2e585d722560a548394465a30e089c3bf9043043e087489483fd87ce3d1a1fdc36706d6446c45b84ed06da448c1b491111b82370c139887300e60d7434c8e1b0492091c46188d310d60fec1fe86f31c3e06bc07788c50a561ccc23281c7101e1d642e987568d330d9c1398513202a438c46090430d321d64a8d81c48d330d9c1b5911b06d2444428d8029230e45ec90a869905f20bec150827120e523061b383692222144c80a852f00b60dac88d88b706da448c0138517043a086c7a392f1275200e404c88c908661d6245bc5590ac2230489448b186ce0db489183692222370c1ae8245049a092c70f8a2305de4a1c857873903f63e4c46788b111a6237c43588c511b208a42cb812d08ca1ff49c688b6924f0f741f58f5a91d30fb47ad487386ce0da476588729183087c82142c384ba0b0c16086cb1a6921ce439955d03fa230244ac1fd280121ce1b3836b1d7e3b541ef83e11dc6088c724484b8596053a34cc52f2a95163e36586ae89db249c49d8895035a212c49a88bd11d2130c27787fd0f96250c49b924d126613b4439841d127e389442544ed8d3225144398369124e24ec4258935112a06b426184ef0ffa1f2c45e88e9128624dc926893301b20dac208841d127e1b342c7916b0c0e1abc2ba84ec92871a644a18944926312d4a62484b90e624c420b8699128a212c49b8943899e3daa425c927126624ec45e88e9096a0f0c92687cd0f961fbc3fe889510961ae4218492790e61a64952894490e722f412888bd11d221cc064907b096641f449d81b1124e24cc20a8931126a13bc4019173112a02e4076492790e641f449d81b120f612cc34c89450df222f447485891c6224dc92694c50f96249c3fe867509e61abc3768607128538c634c8e30a0fb41ec34c84d1128941ee83e85c120f541f6013801901813a560d880ec9d2306c43cbd35309e51a6644a86830d32170415346998f2e3a4434c8e95083a24fa34cc93b035a1b9c26388bd11d20dac1b6893309e61ff43ff87cb23ce20e492691f7126e4bc44938a3307ce1a62748c797127606b437384c70d06009c1b3801906d60db443980c110ba13cc26987ff25e2479c74889269d2b1e5c49d81ad0dce131c34188bd11d20d9c1b4836b06da290c2bd920110e61ffc20b883912621a6449392f109a644f41d2912c8f2f22f4474836b06da1e5c192892725e23a544998419127e290c20d88729d2b24dc26388bd11d20f0ca6191d68f2f1e5c49f84191266009c1b3801906d6108c43980c10172217474a83c3099624da3cbc8bd11d2290c4398797083624ca3cbc8bd11d2290c439857b098e0d9c1b5836d258224dc97889270f2e214c3e892f3084224c41d283a9225122f612388bca0f70d9c1b5885ca0eb356468e506fa2e6200c2795031857607a2817c1b125393e562ba85b69f27)) (q (ReplayFast.packedGroup 6 0x162447d831f0cca4c2a0bdc88907fe070c14e817b1156239c0d588f50de6238419388ad06a21e8c402885f11e248040bd885f098623c23cec6730d6105ee1ff88ab11ce23ec44481ab10aa238442787a30f361d2c3c7817b11de0c64472935d117a0a04453417b9156239c0d5884f0f3a20e43d187990e961e7c3c288ad065606fc0ac84bf0cc62304915817b092e23dc140842f16f6579c471933711d522f645588e7098e4982456c8ab117a239a42ac3ff03860a721ffc8ab11ce22b447d83ff065622221ffc889115a23ec2f788ab11ce0ffc477885511810ffe45588e711ea22b447d85ef0de60c644728665098e0ffa42ac8550f4a4b2a460c4bf1161213e45588e70652070c0df884f05960b3492d88e2917b0b6445748b789864c02456c8ad11560942456c8ad037e22bc080957c915b22ac47381c30382497c472831b0c2a2382455c24d11ea22bc511854711ed229e0e18d1c8633059418c48a38386070492f489f8b4e090a34ec6ef2b751a6e34e86b90d351fbe3f79372913b16b4a79489b934a267423e89a09133312453a84bf18790d262d18348911b14b40f88552910718bc29d48819726218c5be4879808a0242167c6e9241a0d3a054c19d0152103404240d98182010c99d40a9859e105420c80a90b42038406c84e525a6024400a804510ee04bc32987cc90ef134c64442cf882a02a42d086ff01c203640d1819d031e139416786df0ca618b40a58091002a01146f742cf8d9626f427281a30dfe168420a80a901c203640ce818f0b820b3c2ee86810ade052c048804304490b3e36586568153006443b80a90d9619ec17680e30b421bfc07081e30cae0b3cb154783864a2e2a167c40d0a7502a6204887710f2168437f80e305da0bd417982cb01b2068c0ce818f032e030c27284af09621b7c25990590ca61064224814b00e6170400c85272b8a15cc0548201059e21f43c180ef0e6645cc8f6878f10061e844408b3d09e64d1c35d8233169922061fe834c8f0721f4440886313ee26e450289c70f06273a440c9db13c2272c3a389b290fb06b40d581a913b50b3e41e887d059e06c40d78a66859f0b3c077487d92f625f44c6898724722602167c73722e61e143d0834d1422289c5318a35059e292243cc1970ce6133c25743198386070433f831890ef0364a9881c110eb17041124873874a0eb4755486b874a3c8a40ad1731029219e37f8656902b1e841a647efa2ea1fca3e6c67524a11a5e31182d50ca1146e8618f2a8a2f1b2c3584495a8ba3d8489083e71e990ce619c86eb0929144e18e83528a17354487d90e707ba4422276d4ad010112562ca881489230b548dd44399d820e947664423836650ea142d11d01720a1481c43ffa41a4b2a1bec25d052d0db63e88799078656849614021aa721ffa00cc01900410b3e16794dc803300642894029a9d61cca013c32b1a2100660148027003235721b5c2ed01150da60ca814c86cf0cac980416da44a117408885d72be610e2014c02902da142c28b83670b1a1aac9294367805217040b642a786fa4bca0b6c36706d20db4153816d06d60f9c1ff8f44854f0da41b682a708460f847b1845d1ea90ffe22e8f4086d70d9c1b4836b06da21ca0b6c3ed07be05b2153c36706d20db4892845d222905b61b4836b06da3d3c22e8f588053387c0b689610052258c26882a70dda2572014c3ff09da05b444e802904a6107434189610a36142c1b3836b120e186419685f122d243a422fc3e121f91076177829687ff22740b689610dde0a9c4b1832b005212cc1ff895b09964c044ae43ff8dde094c1ff949b05960b6c14b890687ff198c0ac832b03561e8c3ce874b107223040be86970216349a153c16d113a13444ae87ef129905b644e802909660da41b58641144613b40b6896309a2133c4ae895b07fe1bd44a88495260221dc19380d9120e0d2c208416d84a6117c483816d24ce246a0b6c6e906560dac1b68255059a24a4a4d92f10f461e744ad874b1072198c45b82810d2d00a670f8029113a00a4153816d0839117e307925282db0d9c1b688a308fa22ac0b687cd1159108e1b4836b06da108a153c4d109960a9c44f4423a286117489942a7915a198c20e84db06d605b4455847f0c421b8c44c841f114e0a9c2bd84210826219c44d80cb0b2a0f0c9648dfb260505b61b3836d144613b4194888d0c1e115a014c029084611fc0b6845f09a212444a7832d06562414276884d85de1ce222fc45f09231074211445f82da00a4211847f08be234c0b780b909960d9c1b593d70842104c43a887907863efa22fc327065a22f421084130966134426588fd110625644b481a902b212420b6c029084611fc23e84db1c3e12cc1b4836d1292233c0ac841d02da234c19388e9117a13b422e845f11e6092c66a887d035258b20b6c15902da02e443e8417048e254c24888f2884700a470f842312922574376895d09660dac1b687ef12c6134c9788929064a4d74332884c8fdf125443b808f2ab91256267895b02b212cc88e80b92072494c30a828d120d108e21184d112c5108e24a88770846257c2108545128d125624a895f1486187c45e88ec892b1254195886a892b02e41b383691e663cc420f83a3128d00a670f836b005212544b084d10996258c4ad87ef110225441e192c11e6a257c05c842310ed) (q (ReplayFast.packedGroup 6 0x7d412840258a1a4a940124231897a53120fac50d263a00920c4c2771edd00960e181c10a1a497c0c4802503ea24ac47c88a083eb07d401288ef0312070c0e0850d24be24bc4528321055507d60fa8331004907d646580250496007c2cb8575253a088c37884c310ca1ddc4424025804a24e4477893d0382232c46d801f0b2e15d4463929c804b23bc012818903ea070c0e0850d24be007c19e88bd09ae232c37a8231044a15d411a8891114a0bf418d859711164c8430d86232ae622a211ac01f063a2384497423183860704286925f031222f40128231063a070c0e0850d24be22d426182d310c508c607e818903860704286925f11220c6c445801f11de22942cb88bd0166009443882231056351424884b30c1222a2116c7a30e764c52012c18903860704286925f045a08c4012824d122e224c492832111a6240a118c22d0312070c0e0850d24be24ac450891d12720c8448482e304ad0096116818903860704286925f004a005c118823510e223f44734235803e089c6dd42318312070c0e0850d24be238c48a928711f508b60e0850d0312070c92f822d1122223c18d88d3111508b60e0850d0312070c92f831d064e24544698900831308c443d8189111e08b445b8916845b070c0e0850d24be245444781570496093443688f5123d062643d88cb03860704286925f003e062444888b7124a092c126886f125e22d40fe8688831321ec46584d703ea143400f833d038606fc0e088691fd60bfc12a82350b2e166c1168301068e4abc3d1818905463fdc1a8801f044e242c4aa82f311a209444ba84170a96252a180c50d11de24f4155d287121508d60e181bf10d23fac12a81f506020bfc00f887b1196135c19e88b907a208d43bd82ab03121bb446082a3049a3fdc467890285571dec3bc818905561afa1e8c87b1196143400f80c911be15d42c488e710ca0f4443f48e78496239a46fc1c111b522e643d80250382005c475850d0aea162445b88de90d321ec43488b9003e07444764869803e0744125824d110a2344434815711eb1bc488e48b9803e074445c48cb836606c40d6889304962192460c6f50dda1bc449e89751182242a43dc231123a007c450887b11ea06fc46581d103fa39bc07b953091eb007c0df8f0903a2232a43dc50d003e070405982250aea16244b580b90b2e21ec12592e1127108c6286823111ea21ec127896b1196151c1b5896e91eb08c447189391142070c0e0850d24be24ac0fa801f037e039c05c95311e120894115858912d620ac52348df836623d400f48c78986224a118c8e30a1a007c11381c1118e237c118825091ff04dc16448df91c6007c12788df0aea239c0d99301098623d645285972569239e00f8893127a06b447048df837e070446f48c791da22e212bc50d038623d20fac1f5049a07d4286801f04ae221446588d10496165c378886924121dec8f68805104e4a1421885b70966231c2ba86730c4d095e0fa81c30382143492f88e71256228412b88f986424a1c4844257837e070412b8fe691cf07d40e181c10a1a497c00f824b11ce24bc43785970de248248f688271f2a23e2473c50d003e070c0df81c114464a1c47188e711fe074412a8fe491ff24842a3891e91f7223c19088fe91f307d4198c24b066107d600f80250382005c0fa8893127206b4477893d0b2e130c47e929c83eb0704286835103ea23e418e88850636222c01281c1002e229447d88fd8aea23aa47dc01f0b2e22840d9883105a6234c44748f9837e07047f388f903e2232a47cc1c1037e3f9c0f888ec91ef09fc9d148ed916e2212470c59707a107d60e181c10a1a497c49581c30382143492f889103ea007c11388ec8463162447041f583860704286925f124a007c127892f116a165c0d684c32402218c3fe81f5046123d630a829891e71e8c1a6482b8f4220ac3d1873b003e0704ab488b3262923c601993dc91db23bc12848a787c63b02286c0250382005c47688a7003e089c2868519038209442c680fd044923be01281c1002e23b62e088eb9aba0892474c1f12015237e11280f72af9236e1128025002e357246ac5ef05391dde00f80c9038208942ba877711c6223a459c57501660892453c24d0a3a143451188df0c3223a446d88d5116617c445348e98a1a147430c88e7038606fc6f28d5917d9239e48588e58a8e2432471c1c3037e35ea470d5310449095e465801f038606fc0e88d7b1239007e00f824704ad237e0e1841c9183070c17888c091a70b940e181bf24b5021609c8084919f0bcc4a0484f8c0e196a12bc84f003e095c2158249003d23260ab911c9183183c14c48bd91420c74495487190e221bc18e8864915f07c47ff48ad81961a72455c1af2ad521569698242909f007c1248855109d22260fe8e3a90ab143428c885f0b19213e1238331aa620cc21ffc1af23a9095e07185ad04ad0c66361924282f70f0c74b401f911222ac47383ff11f60cac18c88f102f6007c0df8017049e22bcabe841f01210ffe0bd81c106a31624112824f2a610c66444817b1156239c0e086f5063223ec45186f90b12239411280b32ada12cc25c86b30ce623ba18cc8ab11ce1bd444481ab0386070419584c506a2239418c831311de1984688930b016615d419843519156239c44481ab06a202ccab6435182f622ac47383310aea) (ReplayFast.packedGroup 6 0x25161e6867b2c2a10424a1c1b92b69250606f824280d701ac03381a4927f091c0f1493d823617ac6b9413ba6ee04ec223493585264f5a495c6310cb924a60b081a4922f0eec23b48eb95b22ae448682d51579015e02b88ea8a63015c29848df80ae245a42cc0572b9d1f6e02b87da8ac7015c2b1483b80ae374241bc0571b1120d602b96288edb015c94846df80ae3592050c05701411b5602b95c88bbb015c2ee46c780ae56ba0f5c05703d5196602b92a08c9b015caea45f580ae35c2097c057025d0b4602b82d0822b015c08a451980ae2eda272c057245d138e02b885889bf015c91d446380ae455a154c0572361096e02b86de834b015c0d242599dae3af41f58e4682d3015cae49460824f229432c4109821205a409341a18a22178c05fd2cf0591015e0d080bf0742015c1b784e509c64bf43148c971bc102fe0d08d21034202fc12d82591c11096e02b836f265102fe02b88df017e1db4225927b1c11096602b80bf0eda112ca328e290dba35e20d0c05703420e8c49a41a180ae0ebc12c805711be07c4a07405780ae4bf426f84e5077a521202bc0571b89064e0b782a880af146402b4153972611f45c7405780ae375432381a10326053402b88df0d8e1b540a986571219054e02b8457085e24a468582cb08c619346ea892b11be06840c9939705de30042fa810b11be02fc41a883b02a61d0c12d8123063a52aa326c8df0d8e137c36a8c472c2e2e4a231c0571baa191c49588df0bea20dc38984630b624bf426f84e5011e10aa02bc0bf0eda112c3268dbf11be342c086803d1bba465c3af805703e2071249dc75b0e2650a249cc237044924de0198b78926b237c9eb493385be296a497c16f141524b601981ef1a1d249e019892706e114661d083af0a31249e8f9880c924b51142a9492383e2500246fcd8d11be015c0f88da90c9a367448fc3af2801246e1d8940091bf237c6d7828d1a5d22561d8889491bf0a3c1498d04901b00cc02881ef01011f6601d83708d9f0ea4367473fa4d607a236ec28124e51b6639f8ddc8d9f117424793e72755118e23194488cbf093c43c4519992e138c2728dc51b660ed43148ca089d712dc50c410f807e043a270c24304a1123e22e87d888c332c43b044278a8a152450f43c5923e29ea05fc461078a0f9421380bf197e197a05fc42708c20f141f280bf09be13946b78425077a32fc6474427884e118627084e5101a11841e943c5878a24946dc8dff07d632fc66e43c5817e137c27283c50849109e05f84df09ca33fc49143c5817e137c272842b076e0ef46ec8ca901ce1b4205fc4df09c213942d880bf07a60f142e089231bfe03f4492842707420edc1de8dd9195207f402984630aa2207439588bd09d50f161e284e509c202fc1e984df0b8251cc49143c58b820f741f18dcf077a32d40fe83e3017e0f746e783b71bd20ef465a8e23004a118c1d085b109661b7436c86cf0d8e1b541e2853b11be1ab471b848f0c8e00cc7088b7928ca246a1e2c46307420f142e283730a3d0f161b18551078a205a05fc9270a1e145428c80be9217014c485448f89be138c270848f08ba31a42608c649257172c2e689299b7e51946b649278db21b3c2308573043a248a492c3e907c636e2491c92319d60f946ff492387de0f8c66e44618a0e138427291ef08c2248c6e783ef19a5248e1f483eb19d51f0616382c905ca09ba24cc15907860fcc3e087cb0fda100435e849892431304431475182b2136406587510c11247ea8a8a5e923b18aca5c491b8526542a48bc0ab028e53b248ac08f2c31244e26094aa9217117408684850fc6462c3ea93e8827b0f1c1384125824a04f42394909a0b24bc2483c6e92ad92416260930092071b942bd9390920301cc0a748fd8af620c247dc1b101921bc43e987cb0e7a1ff441380ed09e60fbc9c848d98986236247cc43d08e523d60dc814a91df530c30448ed90de052a475c06d2351239e37892b891c702e48ec46958dca17c416d8695260a4b1a470c6fd28c5237e0e780572475236e15d863e886710cca0f48d381c200aa468c9f10ff5233e00c82131a06147a31ac159035a33d2092c471266618d413640018002002c09248cb84924fda1b6c4bb0b2a0db2463c6e50af64d12461c4cb09f606349a648c18982383245ec031010114c629895ac80330064a9d48b9803258aa45ac0192bf122a600c96208cef006433b41638032058a452c0192b8902fe00c80be91270064aa748918032351a06ac01901a9223e00c9382810f0064043488b8032489a05ec0190179221600c926e90ff006492e42178032085a43dc01923c121c600c916e90df00648b6486d803245c2015c0190055147e00c851e90d312ec2ca857b0dca198c1b688530d25179e2f3849d088d219601e93a6905700f447b477987ce0fb480947778202052a3b2c1fd1cd51afe31881d6833707c478341998332066a198c5090661186e0d783548c1312ec46143fd868e0ff22edc4e30bb5166e3399148860306e4180450d8dea54f2248c0a52c5d0f4631695b086a31bd4aca40b7876e02da06fc019044e007c06f43318a22534a180d53329950bfe26d933885fb130493b42ab83fa1d92151c31b2a85095e83b800f1e3109560d7873322e647b43d088570d760d5211ac3c3175507d6511890c804b007c113802511de)))) (q (q (ReplayFast.packedGroup 6 0x450e36586c10cad44f6a23961f27ed44ce1958bd69f1300942ef86b708552a7637b8f888383070408d93c9042200aa213c427153a152c50e512b8a92151457a51278ee2137a6b4c5151ad1448e22c84570996111a7c6c6530ac622e2548c457053a046c09e8446929b139c5484945875e25320c9c28d032524de0fe89368c6b12e431a47c1826e1f02463c6c31f19042601b8108834317ac0d047938976231a34bc6ef0d2d19e626387928663145419842638cf2098a2d2c5a5128903362f080cc929317a44a44585877a27c22bfc5850afe4466012851e89bf073c26f428589860a126a9c5671aa5444e1b19234855b18f41564793864a1e4a884c28d051e3eaa133c15d04cd43c67b9827d1fd921fe012887e91bf4f2422b40a7814e237a875d0eb21e20ca41958a3e87e30fc4aac84f2a1f7541453550f59ec228d416e8a6aa1e32e141968a66a1d72a6c611832717613d2e7a5915492bb12c4224895ca1c32ccc5b78b83170a24c45bf50dd875642a2133c02504ce0c5a847c77d0349422608b81a4a10f3c7c57f94ab15d1098e1318312a10b284c582832b15d1352e55f8a1315fe49245744bdd94d60b5c5244b75a10e421252bca5716ea2e141908bdc96eb352c1938b7494af299c6a58a56a10f565c195831d15cd4216510959d142141fe0d586e9260d41f68cd907b9f6a09f483242ab9d660aac8775073aba62562834cb2914362bc4195850a8ad315a46e8505baa4a2432133c21304ce0c523dcc4a509a51e0e3c18b6e85470a8c3dc4fe5971618245c14dbf9fca3ad25f5c31d17d521fe43f8dbea0a7166c0b3504ba096391c1ef8e4ca0970fb41f08ed8a06302ac10d5013942e0cac58d411588a604546444dd99bb211627fbca3716fa0cac5cc4fe7893a115a7f2cb6b21e13f0626084c314d90086373802109e535466a8825a9bab19d46ea4f95914a26f206bc1f3036a01ac06b91de9f271be43594f9199ea0a344394f8d837e1b2c31b84629f1322946d9869f04b53dae05683d49ed31dac22c4f6383560d526eac6151ba93d8616c82df121922161e88607137a1b2c31788851ba93d66339825a9eab1b343594e7783fa39da7a7c1fb03fa3a7a78cc1fb1e310d3e377834e9e8b0ea47564c9d99e207bc64e4f379e5e0fbc86c4f33a78607325d7cbaf1e653cd60e781e509bf33c426f4f33a5b621fa621c06d0295226644c895714f612e46214f1f960a2bfc2628a129e3307c47fb4f1782c612aa780c1fd1d693be625a84c3143138c62608e3092930c3408b827090e30c5c0ae896306250b261a188710056069408b82c88efb058c4a440d381a61df275fc1fd1d4d3a5ea0981c49ae309746b84e6b95e22c9c5708a1b0dde55b271bcb1d097a286a718c4c7143538a605287528edb1db4ae8851e9c4b18e429d4d2f8c7234ba711c1f11ff12b661a081a4858b2b641624e1f943e283416a8a1080db01b409c839e9c37045422b4e118626059a706c1f11e1104fe1a1851f0c6e0b4409f4e0995d2559c57f4dff9bfe517a568cabf15d20b345684daf86820c246d74e058a4a45f26fdcb29237e2bda36ecdfb1bfe3c5c79886dd1a0937fe1f391669bf7439c7dc86dd20d137be8528f1f07da42726f4cee3055644e2475c1e503c614149f642c591d6243416f82c49bc32b6c57b82d5165d37662f384569bab1be43574dd18bba0b4414e4dcf946e130c5c94dc5a856020a6e0c19d031e0532237c46f04b536fe2b9851e9b7702942084d598bba1b5422b4c5787ba451a548cc57098a12dc54842a98682096c1548d589b7311cc31f4db3914a195a6d7c1a50226258a6d4c53b0a3d36762ee934a9b33166c1ec4d8d8c923da26c4c057073935ee03581e283d7137c0f54d798c6e096a66accd51f5135c617292e89adf137c0f44d6d8576096a092d0590249126625e84989acb04740154d158d9634542b28d598cf2147a6a8cd990c72147a6a3c32f075e256269ac3af07523d02697c3910a75349ea978e489a4310549344d1d8c9e3d92688d36328cd343e3238f289a17544c7ea4d059dea3c041ef8ef899ff14c41cd4cf599ea0ecc1d28e5c99eb396c1d68fbc8c6f18ec31b851e8b57089c00f85ab0b4e33ae45c94b699bb15b412d4cd9889e196a66ac27d20b5334e329865504b532fe1da83a91c89252e036894a996b029c0724c9399261924327910699530ebc1d490dc99430ea47674a5d874a42ea439c87314ba437264bd4e51e8d324e85386472141323e8c983fa98d314dc8184bed839e33c416882bf0ac6147a5dbd04920960f748294bab85ce196a5c7c6f70d5d2dee57a847d15d92cf614393ae957314b48024a5d87663ab2523d0a705263e6a4a6d3b70c8e25343d549f18a464f12133c2670a3d273e208842a9397051c0a280a0938f051c0a281a492f30a4c79f497783ae196c29088a492eb0564331933092e7065c0ce811c92e319dc254496f807a33624b6d5ef090525ae3f3848282a7054c4864969861208924b3c28f05263ec24b2c293220d258e168826c92c3093417b495f82ea20f24aec677095d0c3e187821a92b719cc0b3415382a6120423f8ba292b3324c149827d2129255e26284b714e5255608a802a92a705844a8c15d0055253e23d8b80929b1c4c2aa494b88de4caa4a4c0ad07b1251e1a181370349035e0da80d70349) (ReplayFast.packedGroup 6 0xd0c0128145028e0ba4128842d0856023404483bb178124a62ff869f0a620062297c1010a5e0e84216452f820214ba44ec025053a115caad8331279609c449480868a5f14bc177842d04a2051c0a28025011a02241dd908e9137159c69e472188ee23e43658e108a5f009410f8223028a051c9da8521277609449c9833f06b2288c216842b23ea023404483bb113a539c22985830bfe1a7c82c876d11220c4c2088197095e4ec42978f0521e207c444d8d0b143a286450d8a090e42283a782d40103e23c1478483e1200d3c1613b8f04a7770d1412282f70caa4eaa9dac147028a009411193a7085a023404483bb211e09449c98a23276324347f893d71fdd3fc65638ac513222a8c46c8a0a9fdf3cc42a38a409e0b3fc47f783e51e094eae3298cdca74f115c82c90748daf1b2c36986d71aa12b6656c826ca7474be439186b6a11f0d142158bc18d6e22762b38409211d1f6e2b38bc10fb622725bbca41176a0c945bb421b815e0c2c10d53a1940602e454c539784ba35c43658312a57715b48ee495b83ca137c33a81cf19e207940f18d7b09be006c00e895aa22f2aec505831d1579387ea4483b3075a445a258c6770961293e5278e1ea45f133ca2350dd836226022f9c0510a5a17ca843ca110172265a5eed085210d293e5ee82df05a6293a487d22f0036007495d45198a32437448752ed90f61aba038c86f00e136169768aec9ac32bc45708b1d164e26843779551292e4b52664cd611b09243e28c890e872f0e5c1cc850f1991325e64b83b5075e390a85bc0b92ad93a8e7518ea5216e42ba981c62f26054e4620481a49ac309dc6b04ab98a562ae29c5caf72ace2ca29c4d4a321b61a3c86b468186161a02985c62f261536ee04f8dbaa16f0e9c85b508daa6a55344c04ff7a11a3fda9c1c99712f60cac4d35379879e00aa99fd33f26e74dcc1f583ed21ad4dce79683e91e554b7e365853a9c5b12fc63b44eb898a13aa4bbc58112ed1dee6c992df0ef60f9c7164ea183fa3a829adc24929154bae2ff86110a3d11b622b846d25d54d4e4cb94ab1341186e05c8a16845b08b430d534f876650029a2c0a101814cfe85990b107de3c8299cc02510f6494299acafd14262ba40138b04a6634cc406050dd8426147a751cea321ba3a82998c0a5042a15ca982d30515d22afc16d8b02a6572c9c57882db15894ca69e181c890ff00941a082a90d9621fc1688312a467296c91952db803a4b6a90dc43d08d6486a992c64b290d4c8e2278d3ea247115c89194bf02d11a062b78680a2bb2c149608afc858f45741635321a11209b298ec4d10d690b0e0ec82c2a6333d7c98c4ebb876a3aea98cd2e3077d4c5e6c484108e0f06dc38391da9297252c208530d82724cccae881e8846b2ac4585823516394c2e365862d10fd1cb639689a4a60f2b04486847d15894c167b08c0105ba2df271fc1fd1c7d086610c8242858f52741cb92550a6a0b1a97cc5ad25f14c0e318839ca5fb50fc77152f981c6090a487c90f0a3d4bae22b845908d62fd2690cd21077d4b8e12d85310c7d4b6e00d816700d54b3e41d8458a593065c12152c3a11209c295dc16700ad4ae63d6896b8c8e25aa95bd3c908a9343e6878f2ea54b49a41df52a383b214de8d0872308e211cc29b948e9d470ec41d18ea283a718cc0eb414183a6078ca4581e502825742950c117062d495e844826e9e93416422a4f31a4ae2f3a685cf4921ca342c0b88f30a53f2dd492eca5924ba151c919529188ae126c22c5267aad60d54a868c80a473129c22a5233a4722f841928c28a11b499c601832d14bd4116085810d21193c56919877f1e2a0f948224f898b8247547c48250a4f309f482f5277a88e227a939d1930449405688894752029424e849827d1fb548ce8fd9232a4df30042a38bfea4cf0ca41938a7aa45f48bc1ce526392d20a72930d38b291a2e6292ecb7514b2151c52d4d3783e214b469b525ba9a207c48149025204e3de4a208f109b53222c121820f0c6e36a2929c1f1205949063668242a477302c5a58c1b298a2f8244fc50f247a227a91ac1f1202d45c62c191709e9348d47a481731de948e652d8a6aa46b05d40b78fc4a0774f5c8748fad2076367c86f5233a28a0732917c7710a6148ae352869f1af1489eb11870b0ac548264658224a38f11649048456a337141493c508982264222697cd2f10f51576380855ca18718cc32b4f2589be4b3a28dd0c30a36471c1ee8f24a25744ac8cd5225a382549a685d4011f5934166828d0b07ce0fb47df4cdd8ac6337290dc56b07a5484e55e956715894836a8785e115b3045c0898ad904d5482e486920b157e151c5ca520b8a9656a2904c49f088d480e2b583d8a3ef47149019368a3eb1c3c3558be2a3e711642688d6922453d6637e8f5899bb181cb11456b8ad633728f0cbe32c452236a22888ca3af19346b74a9d87a2222c54e51d58a0a50727c6c6551f191db695d876ca38f430c79041278b16049a8e0c3a9075e42a28a2c04122893fce782800f1fe546fe80b91b18ef23c2a8d4c4c314f544ae2a5912b1849466e8958af2a32f1af4985518f880a4faca2951898e02195a6bcc3431af146061e88018a2e3162c54e516f8e0210aa8b6c34b2a7d45ae2c18637069620ea8b3c6eb14a5457e1849157a84e09c28a4c63b259d451601c803d1de9)) (q (ReplayFast.packedGroup 6 0x4f5c67a905f23323eb241ed3d71b92438a151c83d044601b407f8087043e0a8a6e4ccc527ae400c70890e8854735a46e482a3054206e499d8a90854755f41514dc9a3aa520c47a4cf5a7ae07f4755483d80da03fc04382230696091441e890d27ae43a432390e2907b47541fe957d274e0a8415143fda5f607921a5c06d010e09ee13d82f6854733141a5427b837249fa0f3c413254902b613f883d07fa0a8a036c1e71446079c17980ff1ad2475410f808703ce01b41d0842d048e02b4081802519ea03cc74795031f1a450c189827f16ea09ec4ac4cf585da079a056d1d5015901b60f38a2300d9234ea4581e30a66019c208406d80da079c07f8087085a091c17991d5059602b407acbdd1fee55f2056c2ed03c901b60f382f303ce03fc0438cf51c3647546b484170496009410f8223077e01b49cc8f8c80db03d408182cb00da02b4875827f078e134c54a88d30f07218c55e427f87fa1e0c41e40adaafa418c55e95bd158901b69cd914305da01b407981a5062609fc0568dc884ff09fc2208b749c37079c5118e1aa0c755f45e08acb158a131450543238646283a70dccf5043e3d1a6bec32d15ed33d60f38087077e117e176872284ff45a46bb83e108be09fc831495f871e10420f3c1e701fe021c10f822323aa35a4216810312be01240128bd10bbe1daa4afc0ff03ce257c2164193832633d2469ce792afa234c87583c71529079e07f81e723aa040c20b80871887310c1df495f9ad247540818087004a087c11184590bbe01240128bd091a739e4abe895f11110e3e06e88d283cf021c1df81e7067e0d5c1c785651afa1c3c215840d0716386a6bec38f0d9a079c1ac833f01fe11641778d9c871f079c1ac833f010e0efc07f8d6908560e3c1c58d7c9c37386c6ec4d7d85d24c620f3c087077e03fc10f870b04a20d146be8f4724d6079c634922704b63f9e7f384d29afb09441a280ff0e1611642908d7d0d96489a6bec251068a021c1df8025043e3d1c9358d7d18d2158a178c2f104a103fe07f903b804a1bdc30388072301295618d8a5486970724a0087592006544475540ff90be0d2c012858325d6021c07f886d8c2a43c207fc0ff08590d2e42f845910da0d2c212842b048e092c81d82f690db0d2c043886d21e3092c80cc10301ea0bdc90c894690db116435486a30b06162c0438025043e10b480c83bf01fe0cfc2058d5900310d2ea5884590d521a8c2c1858b010e087c1a5842d004a0bbc80c434b8d52009410f8103069621b49cc933b1ba22a4271bcef91c6d31c6362853a8a2f1b0c28b4bd19126052a47fc8ff05ed06ee21481bb08492f2e5e58bd10c5631c2872c7231cf138961c98e24a1bf165c2ca8aaca11f137c00c4f3f9c3e573466288f69d1f02541d781d484f70ebc13d4d539a7a4e42094c597025111066a9957c84f735dc220827b1d1d117e22f8f3ea0770d0c04380250b16160c35186a90c6e096ca8383be9fdb0a341478fc89d1f3a3c0f78feca03f07c47385019877e35f47a34fefa8020252436c3430b1645aa058c0b110d93b4e76981ef203d12c68ea93c709613d1e12892f908553c565f78c21063a2a62782c4110851384632395829afb1c8c0f38d789aef417c13f90e8861b069418692569a5f1b346974d65a24e477a6a9c277051e07f474e4ce186260c44360818b09f5103e134885904d6422420792f697e7106c5f5d2f904a12f067808b77a80243924a4d35f165922765f58c028fb74e8c1284721abce468417b4263804a098c188888b2591037ea0680de8a5f19d442c44419d8a07bc80c40ff81fe0efa0f6d26b03c503fe1c6842a81e709b4099814a81bf07946bd894909bd021e012821f010e037c290814510be03cc22593c70e1e03fc8fa82e5109a0a5408082512746227c214819700be036c6708d6481ff0bb451182f32776040412840f3810e217c0a380df0a42087c11195dd09f607b469f86c104e60b9414a81010626094407993c70e4103ce11383a1278e4a7c9eb8f1521bd037e043821f028a051c42f845723aa35a407f82e5109a2a4414e844101be03cc44e40dfa47a094497c8429011a022410b80df248103fe043821f01fe14bc080845910be475426584570e2209446a9872105da1f6c83a920a8fb70bb438b82b71ca24be4a3f4721a74610a2297c0ff05d2288c23cd3a72415058605c80ea81ff021c22c84cb08ae217c0a38145043e0e840468089011e05841288227068a14bc176872120ea0eec209933301fe1e448f984791c351c86012821f0446556c38b91ad01be00ac3ed8d768a5f023c0b08251044e0e84043885f08b247542658457028a087c17b841320b248f49d38791077603fca5b824308f3030c81d883d211a0ff45bb81a901722f645c581a18b2a35f20b0c08f0742021c42f84591ad2132c22b8147028a139c10f82230aea0cfc1ac824505d2288c209939320b24e9c48683bb0f2203fc23c912308b6058487b84850fd61d8c8a293d71fde07120b0cb770dd6151c505815d9322294c55140ff86260c4465d815d0e42376205fd11b208615847a340878a5e2f041728343004a091c07f80f3028a0bb406a80870a4205843558be3186a466c31b80be82c314841a181ed022a2fcc4949332810f251c1a18e1b08ae021c0d08161055a471a685c5210b06223c9154bc18a5e) (q (ReplayFast.packedGroup 6 0x12d45495025850e0a0c1448fba9ea702e4513426784da099c1354db99ea62dac7254d1da1b2191c8684bf39a3a343a4e0c85f1ad247540dc89c1067e1ce469f92fb00da148c1de933b1b712706478885f037235a44e0814f011a00940a6819d033e04dc437932122c232ec0568c9312192706478829e85af0b7c16b89c093a30ef40a7476da496053c04688928ba74224134440f91e20ba420744798ba611e2207c8f113a2091410f8223036e1bf42c1833f004a01b4291840f17e604e499d83b90ed92fce4ad82a2881f41d42c2840f243248b2151c575121a2fcc7f885851cee0a8c4444c79808a3b4c0fe805c93a30bbc478498d898e31e2238c39108e125feaa9897f13a20c744c648f180da409429193c5010e23c4b18953f23aa06e499d921927324b4c98b842891b7236c486502580da0dd4478808703723de6b18821f044600942c28bd09ba331cc1958a8a9b7318fc31b4a9d817229b24b2d0251ef229b2478c85f010f021c21643659f6e440475a900b06ca0434478408780da021cb1883b7107710ac35b8250834758c410f8565076e273c0cb819d03460c5c2b193c91b71021e04382508a2f238c3d1447992ca3ed205fc86316f5021e1a28583043e0094036852306de15d4165858508560edc7a385ad153a1adc1e0883b0a2e374438b82f724be077428f808720ea24342218479017e2e9e6b08ba7097a28fa6b0c4b5098628f205fcf01017e358223cd25f08f2151ca7a4dd19e8e1614ac4829d243248b495b483b8a4620ec15d8dd105ed418e0d480b902b21d2282fc06310f1273e4e7842c817f02fc431950d0de23092824ca1b143e11f450b48d38e461adc46940bf87e2218c05f5029884e131c4a45025897a131c60e4f79897629926e8c1cf19e21a8c354883b09be37446a8863e9a933de4814920f20492dce5b98d491701257e01283b712be10aa7f7cacb14162af430f8ac69e9b09040f14ee5a2763b924e7c3b7139d03fe07f82f699530d0c9d2435d99520d748714f3f9ae61444a1a4955804a029c65a89549d8f3eb414990e89d1f0d041344e7d81921a7245ac025286622d2494c6a5125135f61938d7c9c5b3b1c1d28ebc968b0c745a24c79897a31e2484c90904d5386e13485e9062d2e9623e8ba480e301c401542a388fa0a8a708c6bd253937267168c849aef06b427a4d15965e2c9c2628a1e99eb1aacb198eff04f23c6a670c0b91411327637585b697e7243459c8a3f175a459c4dc4bbd8dda19425dbc99f134226944bd89950cda1bb431a4b718d56491248eca1f0172269247fc31102b922763808db2907b4f5c871463789ee158c2c6420385f6080a09dc5111ca204ea2b0c69f0d4a1804847448b8566502212ccd6923aa096223cd25f1bca445a228cb7116fa0c7451b43fd923a2bb21e2c31b141d0d2e25a84c314e503fe31b88fe817f21f486e4087803221ec2f6407ba0b2115a036c07b05de03fc036807b1a7e4754265835906ae087c04380bf1d1e0e840128223069619047c682eb2b7e450ca5b887110b2243c7658e1f1e7e331447b83b1075641b21a5c0ff00da02fc03d8d6926960e8497d8478854728ec05c89b480f703fc6b491d5043e021c0368025044601ec2ef804903722f4203dc07b010e01b4151845880f7087c04380ff00da02fca818e8f004a02b403d84f723aa0d2c7c68d15231252dc3198870861b0ad415b830d0332069203dc0ff017e3a3c01291d51ad201ec12ccf8d269501ee10f80ff010e01b405f9503015a33842289059056e462410f80ff010e01b405f9503015a33842289059078e3944999893d0446325c1d091d5015a0be45f984290f220e6c073804b241633141478bb7091607243ac8761230e1cac2b0807b04b105761e2889d02ba44ca151c4cb03724cecaa040bf854601b407f80bf0e020ff430793ab067e0d0405643fd80da02fc15180ff043e0bcc38086570c6652dc8a1939b10e2288c0564323865a0c8a05fc223010e02fc10f80ff00da0a8c8f08049052a14840129623278e46441fe84f917a10ff669f929e82bb0be419283c4817f0574177806d043e021c07f82a302ba088c22c8273017e42141fe80ff0546088c036815d043e021c22c80bf23aa520c41e8429048e0b940f2489b97fe31341958a76907b073c67884f90836094411e81a5113656243ed40bf899609cc20983bf0f2220f405f83fd15ea2cbc1958a1e87fb4f5c0fe901e817f2ef45ba82f9198a4f5c0e48759230e02fc32383fc907b562439143fda0923d342b0912082bb0ff448682a300da03fc2ba883d158e2afc5658a0b0dd61084195815d048a2af241ec08701fe01b48ea83fd08b220f44868bbd9cee4f5c3238bbc91b753e487d43fd85460ff446d4959965e0cb450f48db851e0a34a008fc8907b13e4a41814a87fb01b407f84591ad2475404383fc8fb3313c1968a7889170a3c220c1fd03e239f21fec4f92556091497d83fd01e61102151c06d0546021c24586530e021f647f78cdc8fb3194c3808c9d19b9122e03682a30e02087c8a194b70cae56fc326862d15220a8c8a1806d0e0252dc326939b043e21c442c8641010e088c2458701296e4e6c8a1864d10e257740dc84cb107a4b6c8eb448b89ce35dc4ac91690fb21eb43f3848a854703fc0438d6905464d2c14a827319e914de29b88da99eb) (ReplayFast.packedGroup 6 0x93c36c84f108fa2a7c177802511da12c46098b1718e637442608f0089630094258847d0a8e562c5768b1b1626404c9664a9f8a4a113422783a1011e0dd436c84f108fa19042739219036a4cec9cc85ef049e18648cd91d112a2035c73c8b1716362b04824832d05f913c632084e725a606d490c8947029604cc066939901ce13c417786192336474406b8e7712a2424c04144f18dda190496981b52432251c99d82cb0bde093c6548bcb177a211440284f10982130c54f44f1a4ca13c40d68a689953139c96981b52432251c0a58133019a04d41278ca904e600944768d0b12a212c62588f171ab3029405782249a17039c2a380829953190480c46d98c82023c43644b5898612d454340839fb63b8482286d901052a4627384c31eb11a162d986848dbb2c942bd8b288ad3268c2bd89a6855b12fc2628b1c827716ec4b14119a3560adcb0f40e581621b7437c859b0f9a093422b84150ad209242dd8ca91ab2221417b82ad088e008c00e811901ca251c0a383bf027614d41cf46dd849a115c22c841f0ad202c401285c30b7632a4269876b0dba127410e93db04b6149c1e3857318d24c2c8d680fe8dbb32a42dd85c308b2115c20f83a109a61dac24e825b1522430c82c86dc95230bdc15b86ddac3e02b436e849482770efc7288d21027653324aace7911120fbc73d46d58d5e4b7c976456988ae1164058841f0b8616ec29382e50daa02cc10e85691a162a4236ac2490162149c2dd85c3082a107c22c84571a160b94179845701620a74112955b2796376436a83bf028e022404689549a17493c21e933909a5229e76188a71d7933d61f483df1fa533267618ebd07ce390a092d3330249321626094fc92c73a3c4b14c71936651ec4dc4c538b5a10aa5e8ca6b14ce11f45314bb788ae133c198955b088d1b5636a92e295430d7c1b0910e952b14ac6e444e989d224324c6c4d709b61374629498b811223b24c4c6c318e1068e0d18b8484b338c412c8a2092a3263454a8a9b09762a3a074c1af26f603a2489c3111976254244fc1fd1c91176ea558b7a860f055c1834537a6862a842618c8489d326e423e89b488e3130c7e0847d12262a321a2c4c1098e28fa19fc1b107e10a8e12d853b0ced09662618b288483090465a413f83fa3962058c13f0446087c0128345067e09341ac806d0a4614dc2ed8375089a096417186030c2a588c8ea93c70ac618fc1db80b084b30d1409f824d00da14dc2278d3f089a0dd41ac85db06ae091419f802504b2160c6b085ff25d611c401282590d3e160c036852306de088c10f85750b0a10ac448922b10e227041518bd111da0f04936889f1cee39e42d7898909d24a6c54b44e9836213a486e847d0a8e2a2a4c4c9890a8e262a44fcbb71c6e424c67a80b92091176e19f93aa8a6f0d141268a23010d0d162e0889f027e088c10f802500da09441ba844d068a18543038d0b05ed0d161a285211ad24754a9f93c704b23e34449829505ca176c29b923d11ea489a44fc13f0b8223c23b6cf7703de397a09fc13f0446087c14f82970c1e18542e0814f011a1484012962323aa54fc9e3876d112605340c781b704a21c2c44f81c3048525ce380865c8bb7090c4b98940827f3da409f824d144656948f0413f9ed214840128f470b7e09242c485810b72107c4bb955723364d2c6ce813f0bb6075487c82c519924c1a7a3cf69043e00947c491e10d3e1a945b88f790032137c7a34f798d4a09441a28f789f133da43038f690a42088c10f8025278e1db47b48d69029e0eec7c44f798bba08fc7a34f698b823da236bd0e305061b5a7b4c65b010d02c605884729eb3299c25a8a649e9b3edc13e90669c7f1cac00580809c4b434479483eb215d3726a9685529ac317fc34f86a5211d049e2c186a9024d22d69ed88b4931b130c4c64561837e1582688c0ab22bd31de127916c97db0eec8c7463980ce3d32238c63908e116a62d48e24843715c410d492b8e0224aa10cc33f1eb1036e06d821892eb12cc42e474983521d224aec67712b9233e25f89748387070c5f6475183521d4234ac3290d29228e45188ce97e727c499d4885804a2212233c4672b192b9e1658d1095272c8425c8b26948f291c54c8aa1096e2a4a058c195033a02c2523cdc9098a12e463f49c184da4a8413548c78df6551208bc26d04d6045c916479d8df613343ce47818f023afa36bc289221515968129109148d103e04680890055099e36186d6834706c44d94087810e231c20781a306ea0d5c7bc41a3918e148c207858d0aca54fcb188d6923aa068c043824513822b9c7f8916104ce0ef48dc4ae7877a273c9418e6c881f021c4e0840f2b49231e463806d0446087c04389c1004a06dc0a7814d011a3da444948c780da569404341a393820a7c2078d69010e0b8c8ea835900da148c2c6953f03460a723c0cea107d638fa191ca99097a31da15fc32315ce0c8451040879382021c5f9842b22c2231c38591d5053e009410f825125f20d142d682bf0f02258a15fc34522c21c2c8ea82bf17da096c2918fe708b12fce46389c1010e0a7c48680871926087c11180ad211a43ac1e38fef09a635845f980b921ea43c2463c2511382021c2c58583043e0d140a7842b0b5a4be41de88c7259d30e62618c38a1e3218c51a50e983625322871d163214543761f8906d8986)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b4c0da9219128e052c0998025026a02f41258083048e078c03f824f25a648644a382f7228652dc012814b02664e64165805d0aea148c10f917106ca0c5c8ea963120ea02b44ae957d15862aec55e8a0b159619b425e907e80bb4b4c90c894705ee450c012814b273208941008b8f01e6084402e837510dd03ce2e980ad20ea55f488b8abb157a2b1c50588b7060a2b14332931b159501769699219128e0bdc8a194b7004a052c09a933b0596084418a8daf10de03cc82c86f70e0214441ce805d2afa0d0c73b405d97ba017423c921281070bcc08082cb010507065ba81c1209207cc29b8471098e2ca20f9c5db15e22c9458586dd13fd070617e9104810706d40a58133004a04d405e92d30496091c90c8947267601fc127829d01060dcc1ba8417084223b40e0821f112607cc3c8963129b209c20e0c29d004a02f40f1824f044a08040e091930422115413884b30a22257411a81539112054c73d4235846a218c5798acf15ba48ec5758aef15da18ac19c408380fe0a740da814b02664b4c90c89472732093c0418523043e31dc0f993c904e220dc22a86a91ad107ce0128ccf245a4cb48ea851e810706d40a58133004a04d405e822500fe0a749699219128e020c0098211223e45f2041c1b5029604cc0128135017a089403f829d25a648644a3824703c6092c99d9399049e21bc1bb9157199e4cb418580830a3e222473d957d1cee07cc212889107ce10fc4c482ab0daa226cac983ef0af6218c601443f816e4b8c63c870b0892568a155ce7b1112017422483ef1cf107ce44481b5029604d499d807f08360e648c9898909f611241f38c7881070ddc0da814b0266009409a80bd04e64b4c90c8947048e078c125933b049e333c996851f010607cc57d8e092256559caba41f3836a052c09a92d32432251c99d807f049e039c98d841b210a0e644c484fb089201740f98de8810706d4073808315f63acc6ba90088107093c073931b08360e644c482ab09f60354265808286cb386c079434380ba3fda17ec6dd1bf651e42bd8af285472c042bd8b0483e744ac2138949259615ec3cf8b2b15ae2c5c58687df1401054e0fe81f107ce39d202ec3a9076a3b2402e8e4481af06948448d1081072be4580915d142501fe03f8101029d01fe080807f089e577417685fd0c1e194c32a82f50cf6020c165844d0a4a17bc0da824f273248640a580f3026a45f40098017084a224406b8951240607cc46990eb1cf20bf206bc4ab016e054a06ac3b51e89023e65d80ac80ff19ec041844f0a4a06d4127808f04e60a5417782e500fe13ec20d8379278a45f436086c9267648640088399062a035406b929f03e73c0483391991f6d035e12782a323aa035c94f81f28547004412381e305462dd40ae92330b5e3e3c23f8a8c8547093c0f9d57d20522c142638a1281ab093c073929f055501fe080867b049e023c177870b01060b9414a844f089a14940da9399267648640a5813501aa2bec03f87771cf207cc2fa81e30ee208dc188407f849e1c2c01284ab095a01fc36586cd02a724fc15140d5811e0a54227844d01aa13c40fe8ee081ab06d4041808f270a052c90c933b049e0bbc139867b089e113407380d526fa12acb18807f055637a45ba83ef113d035633d8950811f19ec2928619087e020c22781b5011e4c8c9e292aa811f093c292919b0c3214745f18c350bde06d412582f701fe0d0c09b80d70296065c06a86d902a62bec1b294e90a92151c627808f262629e23bbc899148e31d423f8c6f1a62319236cc6d91132291c3bb958f26c11dde2a2894c89e33f6c8a79093021a4eba1b2cafb09e2151c1b246d9a126482a33dc607036a185412582f7026e1dda278cc4518d611fc64043658a92311a047cc4108f6319a041c44f09e2023c90c844d010612b4255867b049e58c420b91dd24e5020e227842109e2020c04792d3036a48644a3814b0266033409a8375089a093c4a886d904e6183c177870b004a23b40498cbb048e2fc46b283648db313c4227842112a2020c04792d3036a48644a3814b026603349cc824f10da0bd48cd91e101ae39e436c486d89e2113c21089510106023c96981b52432251c0a58133019a4e6412782f70caa194c66e886d0db32b1436e84b19fbe09f484b408389e2023c90c8375089e11340da824f010612acb1880251ab223b2041c4f1010612c4273808f06ea0b2c22785ef049e254436c891505ea21b417ec2fd163e2b1c579929516590bf6ac5920110121e9417e8a0b14424e3c50842fd85fa2af4a4d8aca85fb492417e486da5a606d490c8947029604d449f8e7885fb2bdc6be82fc8db3139c4a8808f25a606d490c8947029604cc066933b27320b2c36c82ef004a23b42738951197648cc78085da8db3139c04785ef049e466c48680d71cf241244ac8b2f05fa2caa041c4b109ce023c96981b52432251c0a58133019a0e84227844d0a4a13c436c82730c1e14dc07380831dc11b6604792d3036a48644a3814b0266033436c82f50c3224348e88a4721251b6604792d3036a48644a3814b026603341d086d9243225448e8937d095a02b433d80251d66147c294907b126d1b6604792d3036a48644a3814b026603341d080e71dc2424c041c1fd010513c6047860710d912c60da808f029604d490c933b06ea0e84227844d0a4a) (ReplayFast.packedGroup 6 0x1ece01c81f111191d9e2b2890c8e53254c91645d983d21444961448f8d961b0c26f8ac088df1b0c15b89628457488440d91d6837f0b2c48040bb82e6048a04ec729101901be0df8ff503e201bc84d809d01fa342a04ec09d091e3c7204ec0bb00863a7404e90790082358c3b087af23f102ee04e907900de426c05d83df211503061fc842881770294060409d80de426c6b1875b0e261d648c381bf1fea360c6bf848f1e3a14b405d9083016e422c1b185590eae3e6401e821d20661dfc90a8669013a08ac2d8854f26520f8c371861d29ae20442ec90751865027605d9083016e422c6b18759230e123c78e80fd008e0874819921505f20274037909b0ab20edc1bc918d1b0210b421483f908160f8c1e59099091a134427c84f70ece4d14237890e8177358c3ac848f1e3a01bc84d918b01761cc41f1908a8e6303f4248448f80de003c84d40bb837e3fd484c8449212a42441d4848e80df358c3b087310eb201bc2c2821f1d3a40cc01987b301ce03f478e809701763e640b7906a8f6706fc7fa85851d3a014401985c1043e40cc1118f1d19ea10a41fc8f991ada420c05b908b06c61ecc1f28d2a9adb06fc7fa918b28ea0eac84a4cf5876e34c4841406fa0f21704037806d20b901be0df8ff519ea3a740208d630ec21cac84a83b100dd358ea498f98957f018c68b41bf9aea06fc74e81fd1ac608dc8198227048e1d043ac91870efe422c6b68d7d213602c414c9161157d35f60df8e9d1ac608dc81982270e821d648c3877f211635b40fe855b040e00249fd4d75837e3a740fe8d63046e40cc1138249048e09143a088f10eb2426c8c3855b0efe081c845800927f635b61d983ad20f202dc84141bf837e33d484d4d658cb6482a0dfcd63048a018c11b9033044e06fc6b2905d03f635b4835829922c2244c88b4d6d80863c747cc828723f935966b1824700c605140a38d652366417c021907907da3c726b2cd81011a003c9a28f1c927707f43a083ad1275358e7cc803d1ac641d40e64d63a916420c6988e9d00ba3e643b087af2916420c03189c320f235861de88789ab324eca494d3183fa4ffa695c10d213211248484d11a85248c4a054d0b801e3c7267acf9904463c74835907502de33d42c2907899eb11847414cdd99ba0cb41958abc99bb282c1948a10999335442384b3f967e22aa65dc405077d32a633892f4992f017405844e1843a13822c7c6c30b1d32067f68ec698f3064c35b4c77ab9633d47e283e31f7d31d602180f90cb131ce058842898d71084058494b833a252a633c1fb2ac9315e3698d9108210c361868ad8988341649be934081cb093c072497392e6372c4524c0f89f61c142144c05a40a1a6a1e1c3c325512f6e372857b26d123f62ca88fc906320c43d1873b0fa252040764bbd977a1bc4a5a4bbd964a1bac5934bbb8b0a01b25a4c55b0411298e30a859a89d713ac8ac4231980a2d245ed8c0f0462298a5d2c6c51ea913ae5d294c722510ab62758a1b16522c5421e82ac89d713ac26284b9163610f459144eb942e288421e84ea976f45d40754ba587d60fa47b348c3899610f446184fb0d9652ca048c015003a024233cc52b20390cce56f8a13133219e458241eb8d6e10440cb818f033a0ccc0f54b1386760cdc5dd45a98b5219da586d2190372015c20c81b926760e62560c2bb03c92aee2e0806c82f306a405c8178953f36145674a9387520ed47684a5587c2405a498c931148f2b845858ab1298a2c72498d56715ba2aa4575893115dd28060fe830e93ff152464349898faa10da4bcc9791de5259e1f1911a8a5f1bdc48a852f171d0a96152917c92bb259c87e49598a4601b24a7cf41129b443c1f39114927f41b41914937a2060ed475a468185a21a0412d463f9c7a003c74d45e388d614d42f1863e924f1b5448ac6c50d9a1aba44fc13302992266160914925d1224e2938db290db19d43bbc6fb0d5d15be0fe917888e314c41ce40cf819e4ddc1cf445188a211c41938a54861f412c66441999526287a093c6ab024d02ae05581990ade0c3a36cc1fd1d791b26359856f0cea40c2354c427142629e42a38a768cf7358c8ce45f584fa07f474645db83fa399a2d7c1fb1d7d14768448309106d13c63c39052894708fc6b64471aa46297a21fc3090ba50d1614693ae80bb03f402e4235868a08d2212cba512190dde74092151d790d0e1f48c5680bb040402e814e80ff2bfc03f8c4686730fec862932509290176080805c8617042c6954211864246da0e0c4a31ed506d6056957c8327076412192f92a0102be6ff8f3c80bb0b2c02e81b5049e01240a5933b2732486409b806d048e092c6bd834305e60094112833911da084405784170842070492e957c815f06d402e8049004a23b4049824f00da089410880af26760d0c19c82f3029604dc9cc9219048e35ec12580e706162dd40ae92331cee064c240925508362fc21a1c1b5029604dc9cc9219048e35ec125824f00ba01b4099933b00920bdc012822511da02bc1088343015a0c2ea818dff06150d0e3038dd9171d0ce630a829d176e11620c9c193192d0c2e8738eb7124e4032182c4811ced0176080805c85fb193ca7142ab8c9e45fa02ec05d029d08d652284c3176107ce983921281e72e1c4318bac817b218c4a78b7c810744ac937407f8a96151c622405d8202)) (q (ReplayFast.packedGroup 6 0x216c7dc8c9d1cb204fc0c88ef327520f9c3ac8cc91f62462c05b8cb71f5e16c40609442832306447db8c9d1cb200cc09f885b1f7229447d681c90eb233248c583790a0e0f8c7d880b723ba36947d74191993a3964019813f14a23eb402e83db0b62113c7da8381076a191c0c88b6b03923dc47d78cc903b210b4b018b0299931d843958c9d1cb200cc09f8a511f5a0edca178fae87b7327409f8e5914a23eb42278fb507020ed432383db0aa932de64e8e5914a23eb405b893b1f5d32765288fad10b63ee49e68525070232747d78fb5196e112405a8fb2996f29447d6805d10b63ee47db83ef07c63bcc2488fb0993b29447d68c5380ba5802528ca511cb2017442d8fb907be3ec41f688b51de52d962da80c70bc92946039813f12363ed242dca511cb21d043b087af10b6294472c813f04463bcc01c821f1f0215d45b28fb707ca1d043ad87130eb2462c7d880b71f5e510c9ea893b0da2165495491e319392d963a087610e561d648c591871f6a0ed45b28fb10efe089ca178faf2916113c7b883810c8e22325b2c0b708923ebcb1c8fb290b7216c7d64a5184463bcc2c285c102023eb403680b11f3607ec7da83af14932664324c0b91425168e2d1864916ca0cac5b64649865a0c9c5e145a3949228c41948a5082f712f40bd41ef80a2011c9a241d5844a03f4128419f8b46314a028c051273d025626a875f104a0a1c324868b0bf1014604a9399008a399c04a8e0500a1064601981ef076a2232028c191033e33c40f8809500a232dc02e8381077250b40ea8deb0b623322028c7410ec21cac67881f119e201441c08e4303a9067e678852d03e20174a0b942d03aa09cc2d886472829064604a819f032201140a54e69852636a2733c095077a4e6204ac09521f2247c0ea4e5f8de63d8a722cee7076a4542721c3b5117938fe20291dc9c7b1c64072842a9c63126ca234e238a8e2c124a4c949160919ee086867a9c3706aca1c4e0982020e844c2835c877301941dc91b285730ae46bd4dff8a22533c0f44d83808a360a359c52b0752154a2b1c51f10f6158c3594dfb904a470a6f4c2b30199372e085800e9b5f014c1d583849b5300f44b793af1c7e1d826c8c5051afa35326bfc10b0b9a49c26bec0f90892580448c4d7581fa4f6a06cc139014203626b0ce83051a1182696c5bb085932668c382f9041131e6afd919c95431d8401e829319311ca6012872892b3038c63c490b8756242a369c6fb1a5911be369846e929704046b0465f8776197a2d3c6d31295037606e95b88483019c12045878b0e25621b1c3631541036e2d380da9acb06cc02e90e888cb06c42324d63a376499a438c0251b511466012851886830d0443840d980ba036269cc4cb2b5534b6339953699cf060c88e44fb8372132c27d4cc98752356261dc1570e9130de37586e5189d2eee66e8af715960c9c510447388ea11cc29a839a915322a437686ef17f922a662386f5180122569ce8e9487030e047f182031f9235f47ee82031f920ebc44a8fab03f6500244acd2d112a39a44e58500912b3f7410188951f91197e2029452870301741c08e690cbe07e4101934f1f91197e101865f00da3eaa1c0c65f177602c42b2829f0cbe359217dd1d11151080e32f8d2d040639a417d8f03070203e4216881d1fa235fc69682031cd20bec78183810cbe03e4216881d1fa2320c7f1885f1fba332461b845d1fb2112469c4c37986e15ec61d4cc9923211249c0481d81f2011403282a5027206e49a243818406364217dc2031cd216147f182fb27521d648c58d631fa236bc1018e69077a14ac32f84491fba3f641d4845d07020fe4080842885f7080c73483bd0202080c73481f120be3dfa101c2fb1e0620747f181bf1f5635d410f87411f763e1c3ac8097230e080c6988fd08407522c8f88227040601ba40ec2fb103a3c0a155c1ff05552076698881c85f70bec1bc83a1076e36147e842fb84463f8c3a08759230e08747c3855b1f7635d4023850519920becac4829d03ca4f94113947685f7142417d4cc98a123eec10e8f8704463f8c023829f05f73574049802316920be417d826f00dd197e32f8e690b6235d449d935b1fa120761f38dcb1fa1197e664865f00ca3f441de881c8cbf339c7e8881d077a339c7e8865f1039374602195b299cf0eec664cce719923f22673c24f0b6227c47f18dd11e060f9c1f78fd71fc202dc2248fd11fb23f7422e83a910f214ac0258063070e3dfc8c581f1102e339a6e8c24f27b6197a69ccfe107c612447eb4cc9849e0dbc40e8fd100ca34e46648f0300862612664c02507da3f8c2de8cc8903b3f242d883a51ba22074a954dd183e23dfc0318fc91ba246cc0218f0307da17047f14dd183f603947d54cc99a5a0fac1f08fe11fae33b42b38405087633226e5c0b71fad36be1f78fe09b230ef47344d8583fa4ff26c1c0632365360602291b2903b20743d793ac9aff0ea47ee4d7d87da3c0a6bacf7f125a0ed47ee4d6d83ee4d3a6b1c0b707ce3f5a695c4052835342e89a83ad1db916a62d484c7098229d22d4d1a91891070e2d48d50832746d40e1949c80d3076497c8069032533d639c842c9953169c6544c3387425002560c05d04a1243e08080b0920b4e2485390a30d164292408d26117322df44828b92901b0174b0e430d83f6388a168c2d10619) (q (ReplayFast.packedGroup 6 0x1a622bbc4dd09b6135c1d580530aee0e0a3d5c1230f56373405b8dfd0f7a314c65947bd82461eac6e68123005e016c26c83e51c5634a422482930cf6383a3d5c1230f551e7621e8c2c8407048c101879d1b9a1eae01d8e2103f2016a3cec12300b60edc1de8de71c4232cc3238b6a84070e8402d84db09ae1e741db83bd04061ef432384830fc6462c9e983ef0f551ef63de87b709b6135c32393d3090658346ed47bd89b6135c4b542039bbe080c65647ab8892378a38ac7b70fce1c523cec3ed00b60e8426d84d70f3a327c1dd8db10d32370a3cec05b0e820e84a2c471589b6135c24246d787424f4a34cc64712da4f4a348cd552c0e36da0fcc4db09ae07e2347cca707ca32ba325ce07094f07f414983b51b5112761b892750f5613f440c41eb875e38620e1cd510386128433b849d0a7207aa144d1af27a507e61d792b906e1048e02e80b10446016c10f81f90d1e048c6618cd119961704147879d0852338c3ac918d27ae581c1d18cdb080a335a091c05b0446017405881f90d1e048c6cd85c100da369c6c38289075e4f5a091c05b00ba088c0fc80b10d1e00e410f828f0d221704214842d00da0a7c34c84a707c2363c689864b02451a6627b828f080a1b5c68486991a191b5e26c84db02de28ec4618a3c8d23016c0fc822301621a3c6e183e1051e13642e0806d1a3e37d4948829f02de28f2091c4db09ae05bc24392bf02451a3e291917d089200b4347869110b6483c6d14691851e58243ac87610faa1d0cafe8d1902de048a347cccb197a337c55091c883f3087c058822300b61b5c38a852322fa00b43478cc3199607e466d468f80b61a4402d84d909ae0f946d091c90d1e05d43b087f709911c5610f871519a200e425347158e2a1ef43fc817507ba336a38acce507c237da36bc0b10446016c38a85c1085201b4202890b0dae371c6f193d707463862485c7bd0ff205d46688cd7051e4f5c1d18ce28f7b1ef43fccd9b07d6332a3dec4d909ae1a3c26487f90ec61e761479609239a334238ac52322fa004c19a85c1085a1e74b1846919bee356c0fc8daa894f35546db8d9b03f31a448e44097874a4f4a02dc05b1c6a025caf440f18e3210ec27b8cfe812f025c6af805b043e38d204bc0f11c061ef465c8ac900b638d404b852319da387c1018dec812f025c0788e030f7a32e402d8e35094e374c38a8ded074e1eec3b185c1234e01b40fc8d968e2b1ef465c8ac90e8a35b46a744a781e2380c3de8cb9005e2b2402d8e3509ba136c26b95df016e004c00b83811bda0cd4a27836100a6242c38a8e15094e0bec71385291b5e0eac2bb4715abd6043438a490b816e37b41c087bd1972135c2248e151216389a078c3e11ba60e041f28e2f089238540788dac8f7b016c71a8f411c0616146e987bd07c233ba7a0cf4100b638d42c28dd315921d146958d4f19de07c49d487611c4e1ebc7a2c3af27593d066f6805b1c6a16146e98cf7874a4f4c8c587a927592b2602d8e351592243c65c4ac9874207f45648ded076e50046e94ac98742080a3dec05b2bc11a463de960684074c9c9e9405b8406374c02d86910762389a348c2031ba62b2434843a789ba136c02983a707051a461018dd319ee36b202dccb9020232e43488cef00b60fb46e9405b8d2233bc01c83bd1e82380c05b8ded00b6417c6a7405b8a56137426d81f100b6072465283889e831a441f38cee8d233d046e98203840636b401e84d909ae0a340e687590ec21f543fb95eb1c2a1124717869102e613227a0c0f907be22d47014cf79d060e024b3c417016107ae67b81ea86870d0c4b391289317004400d898a9da300f4a284ecb835e51c275dc3a91f79245e76583af07523aea186ced1061904e609c891723c93cf60d488ce9887104c1dd8c429e3b17bcb0148a3a99e4e5c4518d709e071b9496e4ef380d635ba773c67125313b7696c853b0ac535e66bc89628607055c1814d1b9a3600cc9f94cf58b8210a410f8cf517d5066e0fd819a99eb093467a4ed183f622bc1f6819a81b307c4776405180a2036215cc0510571158e0288562938f01444e34ebf80a24b0a2ecc0510bb12076028881c838701440e149cb80a2272a63ac05118e908ae028822a961b0144586452f80a214ba238c05108e10b4602882d083d701440f5451d80a2147221fc051087d1a0602886808947014425145d380a2174a06bc05101ad24a602889288c6f014431b4d5380a2354a74ec05125c53a6e028921a9d1f014492b4e8180a2480a733c051211115ae028856a9cb301448eb411580a204526a8c0511aa136260288d889b3b01446ce4cff80a233fa6b7c0511add334e0288cd29af701446bd406b80a201aa0b4c05102d1015e02880568a63014429840a780a2029a42cc05110b120de02888368dbf014436f40a180a202822eec0510bb91b1e02886c68cb3014432c44e580a21392271c05109c5096e028825a834b01440d24e43816208926f5d34d087a51b2678c0651a2d28ce26281ad268e47a45194117822e497a424c3af109120c60d78595019620c44554cc99486187c5544083810644ac5744cb780a2272c8a546138c02184c28f4c9da3260f1a5ecc70509f52d1620283969453014402283bd279a1c4432c85070a4a0f6469e923887b753dc5994191819603245148b4517b104fe5288fad00ba) (ReplayFast.packedGroup 6 0x159c04c81eb0246378c202839711861e420f5c01707d600fa0bac175007e005c0f583e107da37f402d8c6b075e0aaa0f5c03f002e0f846fa405b80b60a2c01f41c380ba10b202dc3a503d6005c01f803509b6135c1f083ed0172016c1278025074e27dc20a81c304ce279a02dc03f074a02e400b83ed09b6135c02e83a700b627da1d2c4d7074a0f2e02e8986874b00fc00b84d707da137454084db1512039c1d2805b885a0e84058838b1a52016c6f343a5807e005c1f683e109ae228426e8a8109b62a240f58035082a29d413381c38b4214842de8581038507ae00b803f09ae0e9412783a7082a105c1e581eb14e9105e01f824f074e105400b84d713ce07ae1f581ea879702e401f43a789ba135c54080b913e50e9602e842d063302c401742679bfa10146f383a31c4105d600b803f07c20fac6fb40998a421a942de858c805f005c01f83ed07d638aa00bc03f005e02640ba8017074200d4292844f278a113413383192439099e1d083b50752328c5a2868e82eb00d429283a1089e4f146568e1907ca0eb46fa80b71bbd005e01f84db09ae005c54480b900ba27da00bc099006a149401783a122fa005c008844f089a00fc0ba86cb04ce0a2c25684a9032a0f34239428b89b2135c54780b900ba27f20bac099006a113490e4099813200bc01f828b1b9a370c1da8c9f1b8e0e841d48db102ea159c202865f168a1c641e9853511861b046f5428b8132371c1f7803e813300bc01f803509ba13641d28dcd051636dc04c83a70e1e01b42ab8d8b07961efc6e187e70c9e20621d3c3a50b8237321d2c02f007e1ef4145c28b193e0e840788db10752370a078c40500ca03c2145c3b51b8500be01f802f05160e9468484170826108420f84dd09b20e9c53f8a83016237341f7857b1b8e1334542441789ba136426b841718b6370c21e95f51b79105e0128415006a136426b83a7151e2a5c4b38dcd07de1ef42bd8dc7080e0f342508a9b0d4e096c6a88d9b1a060a3451f43a782de366a1d2c28b007e136c26b83a51512263420b80b913ed0e9626e84db0842104c53e80b913dd0a2e0178d09007e00d426e84d909b6135c1458dc702e229bc53a8a73112e106c20c83e507de36dc6e683cd0a424f1c352867307490a2e01f828b0557137426c84cb14e630b420d80b913c90a2e01f84d714ea02e402e89e682eb0f946db402f806a149401f93cd074e0edc0ba844f089a00bc64a8ca3195657c49e9402f805e04446ef81f9abea376a088c1f90aee1edcafb8e06805f00bc01a852509b2136c26b8d1f1a1a348c68c81f9051604443db85c519fa1f9c3fa82ab0906132468086410d060a5430c43b9851a473a0bac035089e00fc01a844d02e90e9e01a8525089e45f42268017074e05d61dc8d2302ea04fa088c4dd09b204442228d0d016e0f9468943b982e23864afa8e0a874f00d4227852509ba136426d84d714de29d45388a730d860e4c05b8970874b10a42038d5114e100fe01f8cbc8407175c0889404807f00fc67187ad0fce080c66884db09ae0ebc242403f8406334401f8ce305130ebc1b84203806a11342928cdf19c64f3464683b52be9048e1d2805b8512270a01ac203074e048c674803500b6121c66f844919c633941f18cdb016e1a6466b43a7806a048c3258449074e388470c83e31bea0ee43698cac877300d405b8ddf1a3e016c26e94430f521eea1d3c0350c961124091805b0d320ee41d38d231a5234341f180b71a250e9e02d83a70f521faa1dcc05b006a192c22486990d2200d43258449024602dc1dc8caf194e0f8c65943b9806a011c1dc46918246328c6f18de701f20f8c45a8dd68c971a4402d864b1a3e381cafe87dd0f531d8caff464b80b60e9c3f187d52bfa192c68c469188aa00d402d84871c0e32ac34c83bd279a36446ed448780b657f43eb87e5090e483c68f448789b6135c3238486874f136c26b885a83f3137426d95e4806b116402e87f900b600d46e18d0909b6135c42187590ec246343f481f92296327c1da848483f302940518690806b1fe402d890b03f232b401a8d1f12d60ecc946927d1c0e1ea424d918b23de0e9c2028dde83f3016c48587ab192a00fc0fc490b8ff2242c36983af12d7048c71083df1be9242e091890b1c421fe407c83df116a37d2485c8f7024634a448583df1a25242e36987f891ef136c26b93c124f91fe6101805b19a232f401f81f919c51eae26d84d7276e0ec49e046d381ee22d2101c7ab07da016c3d587f904061b4c22488f71216386405b86991bc5242e1f787aa91ef0fbc6fb485b8c8e0ed424146d38ff2016c3698df12bfa1f743b188431a251b4e10187ab016e23dc369891908aa136c26b84cf10b51b4e05b86d30d874d6436188c28da7048c36987ab09ba136c4858c590af62f6462a490b89b6106420d890b13f615ec4fc490b89b602e4546857b151523de26e84d909b6135c47b8c6518a2106c4fa80b9150d23de05b891890b731bc544857b01725842101c7f91b6e1eac101805b07de371c42d8dbd1c62126c6aa890b0eb2461c9dc82f911ee35ac9e48e512666101438c84f71d3523de02d803911ee016c3238dc29217210c684485b89b231e4684481989b6135c24347f987ce1eaa3fbc4dd09b652823dec3e707da36da3d5c1231c42048c02d87ab1bce1a6626d84d70752)))) (q (q (ReplayFast.packedGroup 6 0xf160fe8e688553191c01e829312de2de43af84fd104a350a0f2cc230af6307a070cbb70451019e15486ff0c82093c46282490b760874126848700ce03840f290c322863cd41a08859078a10640548411092211bc83a881088df22d448b43c590b21c6424184a9015a03547729065105604fa0f2c06704461c32070c067090e087411182a90dfe093c65b83bf06e6195c248930a80cf121c126821d0b76231415486ff0c82093c30385dd19a6019c20a841f257600949ed9433196e0efc023844d089e3c5c4a88dbf177602b473c8d731225019e15484870b76019c4418249049e4f6c2374067a70a121c30382cb049a16ec12488c505521bfc264841900ce038468b891701e903866dd8653004a0384208860b0789019e6dd8653004a477c0f2860b00cd1326124824f09924f6c8ef44c985524e141278483122e1c6437f8607049a2314254c0b31fee55f427d9334890f093c243841f0906053a243c1d7244216ec31782230cb60aa41278025090e13241df80430951132632d81d70c5e48842dd8223049e009402384a9a66222e2243c5bb0552093c38c814f1b76452a241c711229511be17681e283c309240f1406780ce07841e2841087271bbc76543918dda22520c8c6151c79033e2e183b7049e02cc2dd82a90776105420f839101624f6ca19824d26b6033c124821d059648641728393106e0a7423784b30c2a120cabe923317e225fca948d6503221e5a241cb751cd64d4c9808a1115d64d5c57b446f849e0aa41dd83b7082a107c1c880b127b650cc2dd85c3049a4d6c06782e5043a48641c98837053a18541dd83b7083e0e44127821d049a4d6c154841501624f6ca1985bb0b86033c90c839305ca09cc12482cb074202cc237957d1cf248cc5f8897f2a523f040c88eca88df2dd45e0853708a620f42f182ad08e611f4834439387260c42067c2f7026e033c23786df08e6096c33a867f12a2134c73c8bbb0a1510de88d877f20850e4e14a80e487230eec0a742a98dfe093c1c882a9270a0e4c32b439b906e0a72154c3910dfe093c1548393a7b610da154c5bb110a093c1c88cf10dfe009432b860b07360aa48d5943307262c3438c439388320e4c43b439b8dfe195c30785bb04b611cc1268223110a0e449ad848319e20b2c2438771049e4f6c056839b2afa540c20c8d4a890f02b4abe95031a96132c2434391883e10541db83bb074216ec11186ff0c82093c2d893db28660874126935b0ede2214239825b10ce183c30584a9072221dc1e380ad2afa04fc2aa881f0ec6524a254c02510fe19dc05684d312a255f45bb448782ba142a242c5bb04b5120e0eb8d67029d11ce2b58e3e888b0ebc1da8ec2886f1b2c3188470886b0ebc79044218afe1ab20a0c1411cd9105e02f8410878b096c33b8e8087632cd45cc8b8d11de2e421d5d0d321a20fbc79443a7806655c21d2c03d12de1d843a187590faa0a4c392919d097e46921d1ce491daa0f9c7714397a22e0e24508832115b90e2619383c487073f147e383ef1de90c666088bf918290aae1f283ef1db10a2e26f91de84cf45d49b7422d937208b459c401f844e007c4454005800a1a12101c005244507e6002938c83d700143a74175800a1c72091c00510650446002881281330014407405b8c4606bca1e403f98ee0a34285403580d607a200bc1fd1cad002e1689074800b001401a81fd269d00160028cad002e00140058dde802f026400b4035800a00d46e18525000a002c00b8ddf005e370a002c005075e00fa002c00511ee00fe002800b002e00d401f8db10a4a0de41d0844d03f100fe01f801700b6327c04cc0f91ba1025e0db933a80b70ed43a084db09ae1d843f48484807f005c01f8034800b002c00b8035000a3424686803f8a4a00be1db8378800b005c07e8005006a112c01780b11a520fa4691402f807e32541d8800b1a1a001421784dd09b6016c0178c2a80b700fc64a83b1000a137426c879d00163434002842f005f101468983dd005d00fe0058d0d1ba2005a002c4d909b6135c68c83af007e121400289890fc500fe26d84d7090a1f9c0ba400b99ee002a01dc03d0399002e0058dc307521c549e9402f806a34642258d228017002c01a852506f2005a005c3bd006a002c2268e070aee32aa005c017006a10bc005802f0a4a0de468f93cd07420444656402f801600bc6e1400b805e136c26b800b0fae1ed43f287f7007e34ec01d8484807f002c3eb87b5002e00d429286d706f100ee00b83a107562afc64f400b805e137426c84db2bd6080c21b84350016041427e85c507121eec3db871f0fce0ea401a84db09ae120c6848cfd0a4a4f343278c951a02033414a8d7305424d24679402f89ba136426d802f074600ec21b800504cd00ee26e84db0fae460c3da87ad19f20e0a017c02f2bd6347a017c7d70f6a025a00bc01700b6026401781231a3d00be017805b013200fc00b803b09ba136426d83a303d610dc133c00b28420e0a0f5c01700b602641d1803f0076460c0bac7ad06e100be02d8099006a00bc22580170246346202dc175005e016c27c84f7002e0dbc20281c10876015c2988c4319fd02666ef80170132016c01f81eb084202c41f68de683d7016c01782ab007d02661d78016805f00fc00b802f07d6348a017c02f00b6108418c402f82ea016c00b8035005e) (ReplayFast.packedGroup 6 0x12a481f407d89aa1d6c389803d050e07ec1d081ed0d4a193c03e94a720211a9626a8759231607ec88890151ab20fe42d882510e7210aa170c4d50ebe1e3414381fb054211bc170864f086e44441138b971ab11a8e143828314a11a6669a95d6825b04b49424691835606bc4be468f9976217200cd52100310b0ea5e82c285f70bec644468b815a1a1e10582248627084c18946858dfe45ba2cec55704a10e3e8a2915b077a0e3c8a2802d1c0a196a1c7d14522b60ef48ad8101071e1674214438fa28a456c9e6860b005a1a2c012915b01220e3c343859d228a0bb41798455279a10b4282850909f2462491e8ad91ace1a12345c10122b51a1e8a2915b0b3a11241de81010b3f5774216459da28a456c343859d0b3e00946754687a2b60bb48a282f30b3e48f437f824f005a0ef404891b32c02258c0a38a29082e1c64aee84490d0b00f401c8efd1dda3bec77786cf1ded19de4dc8c7108f626d22fcc1af069a1e8c39d91c50fe62cda2cfc24f0b3e0ef482f96011105178e2e08c728baf1ba4b0588b08a9f0ed41fd44e5828a051c08084e507622f3c241955f044a38341f583e711d2153c2b8d1930ae2354a2a7c1f1200d13961d88abb1e310ec69e7805d0a9e0ef438c85d7077a051c01280450e2221bc0f78585263a252c272805f0122314c09f854f0852303c2dd85c317b21124005816712d20a7412485e30bf20ea41d88a368b8f0acc2e3465fa79e196a2ebc045077a45f429285bc8a9f0ef49e285250b7a175c022854f0c97051c02e8a288bf343cc90790ec8bc7441c90790fe8baf4f342d084070d8a1614022852523660404388801d1a5a490c27c84fb29324f6c32c81670bae498c90545d79bf225e41f3895c8b7b0a7c2de45c78112051c0f1823d138e11842ec45bd9926196c3b345818b820c322bbc13f050e41522abc7390e0e070a2a7d1b3082f019420b45318fb22432285c13f20fa0ebc93c44a98c9e529a249c7d1022111ae0db846f1b824832230c089011a254a12fc25f0539021e02e8025024e118435186ab010d118635186ab24a10f866b2887d14cd0886429879281fb240475280fd01ee088c86983e108c242ba07ec9011d4a040411085c101f908864808ea504424f348e543e192023a9411093cc81fb2404752822101fa4f3485740fd81fa08841b7846b21a6088c7948e2507c2430426893c688d70dbc4808ea50aea11aa07ec9011d4a08849e6842d215e03f4869846ba39611861ef88b521810eae06783be81fb02c407e83ab192e472a1d5cf29192e0eac64b844f0892434c00b90d52192510485043e59bca0a7448643a583724cea16bc6f70b35083e105880c801709cc005856484070d64385416b9cf2520c2d74123a91639e2084c28d051e0e02083c531077d03e6978846b2355014e39682d700a503c6249838080ab083c1284053934a277c16989c8806f00dc1de801700aa113c07c8449279a0884029896f15423c9c2c083e480ab0ef402a80f1270a1152078c055002e00dc1de810120be066c7958f27074a4f3c0294055802e00f401b83bd0202417c226805305260154421875f104a03c4795868b1a1e17e2078c3bd089a210c1bc8221052616143af88250c8e24142fc4055877a11342c28f2d1ffe22bc1bc852d038a1d6c110871326c61acc2a790bb0b6220742164037802e0ef4078844d00a60a4c224810120be161401b88430eb21d843af875b22f61d0c4128713021232c40b8816b1b2a3ff46338d1d21a214b46a1882b0bf2153c08385c90b8e1a1c2d98203024601543c582af03b500de1498037115e435c0e2817108c103c61de810120be005c9e6852500a616142858557016e15dc86688af095203c22bbc3ef095237cc8654557a41e42fa285c3e70a164332243d50f090d142e4578aa112dd12a69e6822108920f961de803d0526073407c875b15421c4c85a86470d6503c61d290d680a7014c4808ea90b0a436c79b89011d52040402983bd01e2124486340f1a1b203c464183e321b503c686c83e51e5d014e25483a1077a0edc754801721aa42f402981fd117a1c9c8c5963901e112a600b89011d521124867810d01f20d1485340f99b0612a2078c449219d005e00b80f11f3a113c2ab40f181e23ea428585e281e3053c1f68ef101f20f7c45a8fa081cf0eec07840179f4e16f4778801707d63e7200bc5bd1de2192c7d483e71f4202dc7cf80170b6215dc49d8e56802f192c7d485bd1de2175c00b83e71f4202dc7cf93a90eb2462c2bb8e570da2510c07380c0802f15dc00b464b8bae577c009850b1cae16f47788fa70e821d648c5864b07ca3e82325c50b1cae02dca278da51f3d175e2eb85e39202395a2ebc50b077a4cfc2dec2231f4e16f47ce83e91f5116f64e893850aaf155c1c04581a79a14141de8d4d1afa11522bfc23f2949142e48789f11f3a17041118ef107d60f847d38fa51f42142c2b3870f070115de7d493cd0a4a0e047d283e707da0fbc7d08f9d1f4e112405b8fa3016a3e7a2abcfa50a1717bc2b2829f0bde196c9d944fd8d421a9c12d44dda3da571a26dc6bd2569136605c8eca89af1bbc264c0cb1d950da60c583688953113c25481fb2aed12a622784c903f612a47fd44c9889e196c2f78f19051e0a7c48644a983e21da2243c1f11fd1021e4638087085911be0db8137198d)) (q (ReplayFast.packedGroup 6 0x18b42f6470b98020cac53c45c789020e46064839085131c2c9c9406f8eba0e0401e912f0b8e455403781f1051240b43d88abf0ec63db41dc910c8ebb171c03780452366018c92945c7a2aa171c3ae83a918a645023aec2091eda01bc02e8a488b8f44bc48f915480df01bc1de912e81e3042c432406f8eba436c01283a101e201bc3dd85c720591d76165875d0cb61ef60fd81488f770e8449147b78cb6052202bc16700ad1a5626388e28c5f02c464544eba0de058226dc073012d110e27992ef223910f619687ac884307fc0fb82b0868706a412cc0b904dd05ce02e81730686288425d825914310d0e0b984c7097a2c8c12cc17304b212cc1a18a211a7e25ec50881af2bba06e45ec8149143a15ec2109395149e23f450a84130a8a284a210ca111416337426d8694868705cc12c84b3098e269c2108acb1a7e2bdcaee8bd902922cb416d8342884305cc12c954902e6131c4d3825909662bdcaee81b917b205249ca8b2d1bc20d0e4188b1108261514582417781621ad20b9c85f06861084578843d096638dc02e89a1017219cc46687fb02921bbc0b984431f26568c35a92d9164a2b1499585ef25fe4b9459f8b15030603140638033108e05dc666811f09d9110e0588589085905ce33984b30ff62bc40b99579064e587c562825d0c2a568c233801724a223c2210c34310be12cc71b805d0ce610840a4824d0c4e2c94058854500fd10f61a1885f14350d0e77c84c3096610841a1843d192e18ba21ec589068712cc77c86731f2612cc2738ef90986017421087b71426110c21e90490d6a11342758343014a452c65d842a8f6f130c2598ef90842109a317c4271425110e64b86b50ce612b40c58195029a0b2c64b8421029201744bd81b10bde496450b92d92439108630384550886017433986f70c0e0b5c4de862f0842196c17a88f08f6b4b2ca4b92c48f5b1b9c6739354814308340508e428f57152c61047a993fe313a3cec4c729360cac5d947958856537c21647938c9e05223c6c1fd1db51e2e0fe8e628ee700944c547718892246234bc1af28721e7c42087850dde1a5c2f7829d04a64c240c28eca8edf2ee41468bce8ed3151c5da476780ba02c42ab41b3836606c44ef475da6c62b9c07e463b8c7635c23a7c1fb109103de07b8cb68573065415c467d8c5e197228ec1970a390c7e009831e862719f418942d78c0e0b5a1d3c041074d1cb62c18ca8887f065c21f46d5804a1b52393c95f08591c96012892689e31bf4278408f84e6023a002c5b500091c7e1a38d628e3b07ec4574715997e349a385c137113114760c5851c8e0f2a4c77246d1804a244a21fc18b087d0b0612e82c08d9f05bc0cd46a380ba2af44c88acb035e1ba45dd8a0b06a615f62638516854f09249c9419996020a8c4cc8a13186e294c5554149854e2cbc0a48b270332093450f8b2b109a243419686e502922c9c50f805d134a06a40cc870909f62c842bd891d14490d9e8cb92b483330524593885f03310a9e0a4885f164d06663518149164e107c57a8199161e093c4d2891d02922c9c3828b0304922ad498a87330f960a9c9268b1911862c820ccc14908322c9a0a4c4e7029234545978a1f03322b941b3857d16561b3c12589a48d9f19940ab8325255a4c7c05985750f2a0804112457d849a0d9e57a84e7029234545978367143d066627381491a2a2cbc50f819906ce2bd20ccc199156a139c0a48d1511ae092c4d2812d049a2caa0ccc149048a09243514149943e139c3678bbd0da201744d2857d15ea1c1c5c487cf0316065459081990862218c40182cb22e6058403981488e0f15f43678ac08afb01744d286cf0afa2caa36bd29726e11b4657286cf16561b4457a824b134a15f650f88d90af91b4650f8157063a1b4402e89a48da3139c3678bbd223a287a367ca1f049e26941268af50dea1b3c572831d11911b3e1268af50dea162412789a5143e1f3433a86151f262434267832716421b160ac911c8d871184908463b8c76228a356c673099e2382352c6e72aa91a8e5958b2f15ea287c19581ab098e15ec8cb92e08afb091455a44d59296018492544a9877a4f344a587190e22141c2928d99082d10ee00f9584886f325c1b1c5c103850c7e01180a312810b862028719038210ec27c84f700ae33fa137c57b1e05082607b914b0e220ef403ec0f722961c441d08cb700fa0b849eb80f72296024c38880b100fa50cc45a8cb705c242cc051904724520c7c7e3803d21ce20b483b85eb06c608241378271026e11bc92586150896183c5ba8bf1225a24cc7e04209a1ce411c17c820908961dcc896874301750d8e14f81cd04de32643ac431f9f8e355c89242e181ee02c417082870d463f1a170c017051a429203ec0f7196e01f400b831f051a0b8218fc0f722961c441d093d701ee22d40218cb7229601f40519037002e00f4ad98363039a1d744108759230e03f40499433215242ac81a852b0efe2d243ab822705f21714170882d20ae09c409b846f2666492c12885b100ce15f4192831f17a10b8603e80f722961c440588cb7116a427a0f6c287050604fa03ec0f722961c4403e81fb186501f607b914b0e220eec07b914b0e220e840518093196e22d40f684d523f601f20f6c1fb027e3f0c7de82830c9e2a5203ec1fb20820e84143803d05c201f41138207086e) (q (ReplayFast.packedGroup 6 0x14241e894b71b664f3444e84d30d221a140a5842d06ea0f3c4d6401d803a113c09941e583ca13cc3ff87c307e6083c54e89e0841f15ec53487ad13b9074654d80b9140904ee02e83f114ce02e44ed413399b202f40c59143041e0c5a00ec0bd19b20bcc08e82ed05ea01b416584b304d209ac9de85d3003a14441e88147037250d4056957d0f0616346fc40bd82760054227811d0dfe3364179806d0cae18b400e894b0266008c03382ed11ea02f420a81d10a5e134a0e8ccd905e604748a182ed1212464c4e040f5a6020d3450d8b290afa268205ec44f2286047466c82f3296e39644a592d305da4164af382f500da0b2c259805d0e3211c48be84110a0e0f6416b80f511021a8c33b87151cee02f42b340f5859611e407a8707051e035209dc6ff023a336417682f3027506d602e885f0951047666c844f00da1c3408e418d849223aa08ec02519b2113c08e86ff00da019c1768449228606341db83bd06ea0dcc90c92d31b6606d43df8215044906d61248f34831b017466c82f3089e047437f95bf228601b40c684190d8e06e422482ed05ea41d435181d124320c5477981b483a341d4033864114520ec482f85a31fee496c12483db07520744123901b07ce3c320c6c05d19b20bcc227811d00ce0e3c37f95bf08920bd416584b320ea1a8c440867700f2134c246961f015a1fd41ce8eb90cf63ac208eccd90dd2192c374844919b2450c3fc805d004a486412c818d03720474216842b0ade1bdc28f8cd900da1c3228fc05d085610b43749143089217b405b8cd9004a134c1b985a50a3e077c40646f79cb21bdc269837526f115be8a182f505e601b416584b320ea1f1c3bb425999b20bcc17a914300da0b2c259805d04b210ac83a87770ade1f1e40684db171e06d22b7d143029604d43fc8e590dee017437480b704b210ac216802506ea23b406e84d284b31ba405b805d0c820964248917722f20e3c2b7917e8dd31fe4348907504b1065e02e819725a60ef402286588d2301744e7842d077a4b4a12cc4b319b201b417982f522860dbc5c782cb00da1ddc02e8025101e1a4451a8b87136606a412c8b6f0a920c545be846124311a4616586910dd20d543d187c7148226ec19588e28f8f0b2c34886e906aa1e8c3e3806d0af60fdc1b380b30d160942407c05d148a2ed44df8b8b1cbe02e441887a3167e47645d0807908263fda3bbc05d01161e0c4c88abd1416187c3bb8aca8f071e0c56247f9889e52da3fbc68d1e65008670880208feb02b409f42b5856a483203fc54500fd1e461d082e1122d1e062c5956e8dbb15ec61446818d020a72317c3e71dad01667668e9900b23b7a2c6c08b0af61b744318af68a8b15142a481488acf02e451f40df85660d5c1ac80de8a37113414e441b876a24b2123c06f1f9e20ac84041bb815a0d72094cf071ffe0fb47fc4103820613e42164101a67e325c28d8129267e1704214840507f204043fa878102e63cac85c8ea7288632948d34129848e4cfc28d81bb0fee092c64b81010252106c3c087dc82534cfc64b851b0f2206ec3fb824b043e093c0808575078e1e04317808b15d2566409441bb992e093c2b3840519da06ec38c86fb0b191fde751810182024cfc2f187f7267e325c2168d3f043e2fac64b842d1a7e09440dc924506d2475414847f78b824cfa3fad0b10f0205ca3f5c28704ea3e5a3f4c3ad1a351f9e04886590e22059a3f2c3a703991f8e340822486270c4c05647dd82e656423ecc05d08511f5e26595dc813b00cc04e47bf804a01c4437811c8f771c1492147a791c623ca3cbcc6d10c63052271d2d909c50e6e1cd82f680a306e4028475d89863a4236dc6e709821e5a34bc0b90f39161e5c5886317610e7605683b080db10dc42f85c100da58c42c384370372325c02e91d52a7e45f44f88bf325a600441ce8f0480cb0194238462f81162aa450490df0db5136e10592f888870b4c418439190c6286a148c23d128e00d2142cac513220e44551425d9a9a48446c440b1852a24f2045c0b10f762c940458b2d143a01744d18245156605de0649354816328740458b2d01622bca093c20b272d02c63dd930f1649022e05888d1011502c60458607004a1c3409385870b063e52045c05d13461eec59281b1177a022c9438af3016212cc98084f32af6202431d87a5292246ea058c08b0c2a097402e81768117097450e87bb177a2b1c04580b1050a01744d18b25036205cc05c8442850b0174190862f15c502c6045805d143a1eec5de814913462c940d884b3099e2c7c05c84f302b220044018285223a538442091730522275c58b84db02c1022e50e87bb164a2bcc193808b016212cca5540b195e61eec592805d04ba2874193808b0f4e1e8c402814901621ad496c85ef08462c5c97f875d163d097602e89a302921eec5928b01090205cc3df92870c2a2bcc14e8a1d01724c04abd825d15ae524434b47bf958e1efc165808b2b4a2bca3dfcac70f7601740a48b25160212044d18a1d01724924579824507222aca3ddc17310be287459687bb0fae1efc58f47d780ba268c05c8af3004e2cb23dfc05d0f762bcc4d187bf15c61f3c12847bf8172241a3ddc7bb109a2b1a3ddc05d1346091455980c90e12490c42f954909662cb458f832d20c5022e16582db059a05240458ad68ebb06ac25c8b308bdb) (ReplayFast.packedGroup 6 0x73c12981af28721e6c8f6878f03ae29d413a8c2f1b2609aa13ac1af0b4202e476581830f3a312437c812f04b62f94330831d0605075e20c827482a30b0c0e981d7026e0542161c1d300ba18cc09b82c7058605460a88c46858f04dc0a889e685870d1c31981b503a606bc13a943908321e8c53a873b053724040b04275826e1c640a8c1b9007205420e9c1d310c612cc13a85c1004a0b0c5d786f905350b0e0e98863096609d42e092d88537096c339834a83a70d1c16581d3036909d613a805d0dea085498784e7068e06d40f288632ace11f44ab932f14e109d614d82cb00ba1bd410a930f09ce074c1a3827505a6292a14dc05d0dea248410ac21513d909ae1248b4e849729e41418c30842b092c582821505960b640949619173108560d78214849706bc1a381b5042b0d543d1873b14f602e498a824916a505de0e1829b042a2ffc53b8177187e064e25f8192842b09ac0bb8c3f14ee577425984d1189a064c5ff824b042a02e44f441938356009c3da832b07ce0dfa0bbc17709965774aa4819317fd05de62282c7189a05dc16187ad14ed0b1e1638bff05f719cc267821f8c4e01b4ad24177858e2ffc0bb8c4d099e19cc356862714ee2e54036832106b62f9c0c5821f062d05de1638bff0586311453b824502ee2d42163c347058e226c26786730ff6064a163cc45116e29da161c05d13d1064e1638a768033017464b80190b8201b42ce401980ba091411f8019028701742f140198b8201b400c86b702864f1c2b0829e828701b40c94019992e01b401285390e46076416180190286064e290829e828718f403681430b82064c21686370e0211d45ba85c1011601b417d8545089a07fc08043d180da017464b8cf4879f01b43b3439587421d144394309828e271c1848e8e867308e41058e8e861b0ec470442fb99261eda13acaff15d23c7c842930083cb30040f28c468483120407041298cbe04a401c86ff0cfa196c35f824f0e3200941b480910c160bea094c0390e32075c32d8d6708961bfc33e865b004a04a42d288b88253213c269403989aa107c1278483007221d2079c24f036a03cc0294039849e06e420c803900c6090411b81e306d2251a01cc24f083e10641ca8091090604a41268339079e1574307950f0b82323c1868ad100720ebc13a8256879f1704647830d0f2500e634c80390b8216c4647830d075e193c0b58e968673093c20f84192326120c2e0865b053e0ce21ced01720ee34947e3412989aa0e549128249049e107c3dd87110832120c12687050b8201cc094839d218a0c341ea84a11e490e760a48af915d222b44cc412989aa0e54912824f083e120c2e086410aba4e4c094830d0f663c84094804111190e5620f81b9083256d4314438f86b20bbc174896286eb0f1c2694349835e205219ac64501310c56aed828f2862208a189c3b50be50b5e4cb930113410b3e8e487f70ebe13fc6fd42c7868e0b1c62288b709860c9c18e889b10c62e545f3863b2ac50b1e045805d13d2536c62582df058e060c26c42c780ba27a405c81ab0f3a0a6e42f8c4c850702e45cf426baa9206f4135931b189909ae61f8a771896092c4f4826b109a2e52135c6e3065a17c405c8f3c84b30ae405581a4842b1ce40ac8663098e092c4f481a9109a0bd45ca8c4b065a1d32107c1ab0a2507fe02e81b504b210b20dac1ff2ac64c1416581b5297a09ac31e824f041e04dc2e0933d24960b1c2028395029e22a44a58d17042a25d485b41b5849e07fc1078259109601cc0da82df15fe2bec32480e0836b4c14ab181370596212c1a4825903fe170462381e5189e1be430a95a3099e06d4aa0426b95be0b7c5f44259aac604dc165924a842b284c16f8a7883ff558c09b82cb2496093c4e98bfd036222a4600821517f213d4401917315d207fc52f42478192091a0ffc1ff02c10856ab182cb0429091e1248b46842b52749ad9332841f266416f89ea83cb1c2c96b8a7883a32f645fd4197835206bc52f416b8a5614b4808413b8942134a099c439023b0ecc70b40f3949e02e434c40dd8b8201b464b811d2b36017406e829b085a13e427b91db01e5047602e8c9700da0374acd842d1a7e0a6c079c3130b79037664b80dd004a01b414b85b90b7e16244bb8d9c81bb03742ff869f089a0174012844f0a46577c216842900264c6c448818b031e12b419a89290821037602e852300da58c410f959b085a10a428a9323052e1864ae187da817b15dc141828d002d018602e842a80b3017402c801d0b3d016603082f505e601b405e801d2bba017432083b7077a01648a194b72b6e0374036907504a208d43458dbe81bb0174248869080b3017400e8061076e0ef4406811d029603cc22686550ca60e8417a82f300da02f4aee836f004a19041ba842b107616ac47683c1092215ac06e868b117225442949093096236e4099854d102e207c3ea87630e820162099c5b50af607446b2930103c903ce1db86550ca617bc1de82f505e601b4165801d2bba0dbc02e8641101a047411a878302d603cc41a883b0cc20f04248868b1b72161c2bd82cf0dca068c09d411d8ca626f2030c061029e1dcc4a5406180ba05340a7806110f102f600e81971c2602f432d82f31e9102f6709860f2419007600e818f032d007605e8cd905e60474176805d004a007456c920d0a2a))))) (q (q (q (ReplayFast.packedGroup 6 0x10b4206840b12561ce40ec84e0812b3a7c0fd8641027e02fc01e82871d6a529c04a8ead1d6e1484695802f1d5e0f7475540d388e63aba060c05d018251d200dc01b1d720a4c09f401b80ba04fc13e8e8d286637a2004c27d027d001602e8f4f2afa00140048227046e39fc00d817d00da3adc8fe8e410ab607343ac9187040e024cb17401b80da3adc7558041239a0f7c3b08eaf0f5e0e541b8400980da3adc02e848f001239041f38eaf0036170c2dd825b00da034c112401b80da0384112400980ba002417782508013123c0368eb70b8616ec12d80090136006c17281e281370174b1740099d560fa41ef8eb51c523aba002c0051e9e01b475b81f12afa07ec02e8009091e522c04d8b3b04a20d5c15c8141175a05440bb80d581aa3aca0a8c05d1376104c3bd8b9c82832cec02e89bb019206c4077873322e647b440188570d7613d423b880d0849026eabe81fb1e9e01b400280092916123c02e824d01362ccc4d485f9082a106459a8b3901aa559a04dc24d0b76170c12d806d03e207ec02e809b13660504033890d05ee152c1a781510f46107c99e8805137213a428641419d6e390411283e71d5e034e10d913c8137032404d87f301de06a451a409b81921ccc12a91ed045e364c1008b7f044a10540338b7d0a962432004ceb7044e08dc73f91fd049201744dd824501d60d245c340059e9e01b475b81f12afa07ec02e85b10a9216cc2da85410a8e050473f88b301a6089c11f8009121a072c002809b2226000c757835f06c23aac05b8eac800b01b475b85b50b66326c04c866119a63ae45c785c9000a244400141cb80ba1ccc3cd80eb258e09144d9409b8ba2173c746893d1d6100267a781fb2afa07c42d8854900da3adc2d985b50a82151c069822700ba05044598e411cfe002417387231d5a0d8404d80038ab61d5c3aa87590eea000c0e6409b8396026c74641cb9cfe0a5409f8eb9126a367c75584911d5d026e2e6860f1d710026113805d00da3adc2d88141116639fc64d824500120a841598e8d0136072c2ea85d10131072e09f803d02162d8a04dc05d0e661e6c07592c713bd00260368eb70ab6326c3918ead06c2072c3ac918723161d5c10382050efe002404d8669070e0e1431284930801034e02e806d1d6e050473f855b2916075475680df06b23a340fa82f105c6078c79a804b0cc2034c3ac81cb839a05f601e813e81a70d848c58757070e0e142e882ff01a62d0a0a0c23701c2123c128890d06ae1c0c1758d7b0a6602aa070c237091e0944171835706b218e42998258817f04fc1658eb30b7a1d3c2278eaa812b04fc143803d03f6072c3ad8713012a0fa475c8eab0a4a0de475983b71d5a193c359407da7c6078a01fc6f90b82038420a8249007e12cc059824f00fa113ca1993db0f9a0934033817d017e166c48a80cf06e61c940a086df20ea243487082df10c61bbc52b89b925ce2ce20bec41f01c102fe2e086f9007e01f412780e1082a033c9ed894b00ce113c12687cd049212cc0a782cb0b36163c99e8a47017e24c203ec07d0756038601f84d101c1050614581e30d425622070c24f27b6038430a829f0c2a1f3412786f9049a019c696943305ca0e6a070cd17007e133c127824d00ce092c124803f096602cc0be822d04d60f84070827505ba2bc40a0899684eb30840a089de84d70b6416d8148845b243413582df158a1204142417d849e0934033824b049200fc25980b302fa243413588630dde08b2135c3e1170a28d40a089b282fb093c12680670496092401f84b3016605f413589970a96277a135c24f0166092c033824d007e12cc124817d01c20f840a087ab15e105060a081490b8e2aa20a0c07901d61ccc8b987ed100613bc279848108f61ae460d831902b2125c0a0842f0e4103865358a1114ce2604240807901c105f6431817d143628ac4c38a9900f239f20bec86310fa0c9c1a687a30e9647640be815913f9092e12793db1a2e170437c824f03a2019ca198d2d049a053c4b08dd50c2a0e6a0f7c5270da900fe2e08f930ce64b64127943327b607bc067803f12964cf4644403f807e053a0f7c24f27b600fc68b814e807f170435a86150b822e9435a824f049a092407b943300ce0b2c7c9867309c6474c2f786750df2177496c89610dbe1f0409b935b10be4ccc12385c1049e00fcb1781ef1b76069c1188173127e092c52b85f5027d092e5488423096908c67a68a5710c648ec92c8230848f2e9c0f9890d1e02295c5b98d6524b1075e2e086751f25074602e815103a6106412689d317ee09340cb8a5f01722e7c39987ed10be093452f8c030c1207420e9c24d02a22ff452f81d322e6200c12388a903ad091e0a8934706d6300a0ebcc011aee10c45fc932f17f5074e0a88a5f00ba2ff44e980b9048e3a520a8c1510596017417681d30832075c4c189e313d6386c3d1879910be27b43048bd913c9075e0e9885f03a60d1c0a882e51fee0b2c0d7834d0f46017420c82ed0e76092c377821503ae17c40d7870524862f6425985d70d2a29ca0ebc695146d074e0a882e505da0b2c0e9805d13ce29d46238b931c360c9c3d181d70d2a31220ebc15105da074c62382cb14ea386c3d182e517260c9c0eb8c3d00ba279c25e88e283af170426786731f2505461a381510c8206d437782c303a6017496892e9058e) (ReplayFast.packedGroup 6 0x692228c45110da3fda1aac4db1581097612e85350cb9099e0ac81ea834702141dd83a482ff0d5451a81a902fe0fe41148b870b1202e40d1846903422e2a0d1ca3506aa02e40bf8229170e032c5c286f10eb905fe5bf845f02fe104c1148b87170a068c1338b330b2e23042b74267946a0e145c28229170e0d545c59347098a1ffc3e1857b01720fd41e082670d6d05fe11481c3070a08a438084fb02fd117e486845f045311f4114841916fd08a61aa847d146a08a414187330fda2f647f2447d946a2e141148b8b0dce12ec5be847d268d08a642f8b85146a08a45be8577097508a65c28355070a2434240822908fb200c8b9835508fa058225dca3506aa10545bf80b90986032c748445f88be2e1a0bfc58906aa2e1c5c18b8b146a2af42a48b7d02fe104c5c2417f817206a425d86630af61b942448523004231f42a3803302fd16261aa8b83170e2dfc1e187d30e7a0a0c51a45878af612ec1fa417b819605ea0d0c0cb034111f603c8abc88d3133c922445f8a8e2af2133c3550172161c5be837b170a2e1c1aa81a308d22dfc1c58b8104ce24341c28b8b098a28cc63e8d4516de01cc599820b25f2117c0a744698dae3502133c47d0c4211a40c282668b0f2e1c2a48abc8aef1bb4373890d0adf0e145c544e18ae613821c2c60720761c321a0c14700b1084e326825b0682084c1c2456b99c20d2a2b4c637086d0a0e0d482828ac719d442845618b823e4a2a9c5c10e1d01be0378eea810f01b4043454f8b8235a22a6c5c123a9150613981128a7f1a7c7734281850235fa25ac4371ba912160fe87e887c3170c24243cb80ce103a08bd217022d0d8e2a7830e84cf099c74a42bd872a0af200cc22300310af66b283cb07c106f697c8ac08227325c0de806d0cb6044c2e09161241506f60368767037a2dc421b41bd8b82478429085c100da10dc9e3937f192e24ac0de89590fb106f62e08ac0822710dc0de82bd022609b4288806d03720d8a0dec2bd022609a421b85c118d606f456084db0fb10d8e91e9211006906f60de84b48227044c64b806d24960d8a15ecc97086e06e415e44b580da1c248ed42bd896a0af4036814c896b01b425a453383ba2b0200cc01907a114be687864f1b190bf617e8d1c8a4740e40c18e908a3f333c996911889631b3c78c43838962147c00783ed04fa0e0a28fcf1b04fa3bfa28ac03f01ee18546ba84991582181c17b81dd085a1cb48d181c2879706bc1e542e385c609140f144af974a12ba289c4a31add126630a849889ff39946c28fcc893300fc24c84ff158114366e7888089ff03dc1ab933a8933091424c821d01ee0bdc04286050bf64b4c391801f0485138e13b8f8a8933014401f84e2881f07444b043139422126457740e18c8e0e04774803d062624ec815948b227d017602e80e0804b0094207421580ba085207ac05d01e90b5e02e82d689ef01743f344ef804a1b0a0d9c05d0365028602e80a089d300943094071804a01c2271c05d0f29066602e819889c3009444944d980ba20ea1f0c05d07c1135602e94be88c30094230405580ba01520c8c05d032112f602e8e42896b017467a44af804a3b72256c0251af1067e02e819e895300942b144a180ba1382048c05d0121125e012897286670174199449380ba15a20d1c05d034512460128f16890701744e7447780ba1c9a07fc02501fd11d602e93a088e70094697447180ba1f6a21cc05d196910be02e908680a70174029442d804a4baa215c05d270510a602e908c884b01744bf42c9804a0b22200c0250ef90fc601288ec872b017443e4163804a058a1c3c0250bbd061e02e8186870b0094452437f80ba19621bcc05d13090dce02e94ee86e30094448436b804a223a1b0c02510f50d76012886e86b701744df435580ba26ca1a7c05d137100ae012802a869b01744ce434b80ba263a1a4c05d13210c7602e8992863301744bd430380ba265a17fc05d13290bc602e89aa85d701744cd42e780ba275216ec05d14050b6e02e89d2858f01744f642c380ba266215cc05d13b90aa602e89ba850b01744d0427580ba27aa12cc05d1361095602e897c84a301744d3424f80ba2602125c05d140d08fe02e89ae845f01744ed422d80ba277a103c05d13c107d602e89b683ab01744cf41cb80ba27620bec1fd0009009e5848a151622009c575415183fa3b620a0d62502b9035614a8c3481a71fac66a40bfa6ca12ba05ad4af075e3aea04ac3b106b9001604a8eab000a3adc0368e9f1e9e04fc2de8b3d089a04347584005800a390405a83ef1d6902d600280951d56390475983e71d5e02dc2278449016902560028e41029e01b41f68eb68037191c0a44005803600147558eb3012a05243238eb9089e05cc75a401b80363d3a002c2231d6e0f7c757800507d23ad2002ceb3075e08740528753027e02fc0028e9f1d724f5ca00827304fa55f474685e105662702002c293000a0aa205aceb11d5a02d475c4095812a034c00dd57d00360012069c13f29261d6c38980670c82017475986b31d5a034c1d0950306f210b402385252c064f6c15240d38c82524c3ad87130d663ab401e888d0aa639bc069960f1cfd034e04a864129261d6c38986b31d5a019c0458759230e14b429f8e6f0552522c3918eb9044e18cc32a877f01a5025632d809501aa0e84033805d0852)) (q (ReplayFast.packedGroup 6 0x271c00e84f724c6103a06ace052366017c00085c10176033c38c87050072093492181b910be13ec16589c7003a13dc4b480d501c30de48398073061a0a741ed84291cfa05fa06ac3e50761033e2d084168177192c01b81fb278a141c0af83d706f246cc325803702520d741ec88f908323814031804b0002052457d81730a5e0bf433c93a908921d641268d4922f610bc16a81da8003082400040678a26090a02dcc0318921bd410a403f896600fc02d83dd02a1016e0fe88a6807f0fa41f186d8807707f40f88e7507be39c2000c14f059600fc05985c10b620934033827305e60b9407c80011aea380402d836f008e38148be809b043a0a7428285090492024ca1a813d04e20be401d8149210a02ec20c84d312a239140708ee10336454a01dc5b1019e1d942ad8b49230e1dd441187592bb600ec1c040bb829210ac01380cb07260c4a02dc00101f2093402d80bb0f2200fc0ae821d02820dd420c91ee8177016c05d814f000203e412682cb007e087406a83c702822dd403c842481ab00fc8f78419080a254408e81fd17b902ee03380f904e603543f287610e8603fc72d80bb1d8103fe0a780d51cb600fc126806705ca03e40008d7502560e9c2d88273059e2194762810d02160a54225907081ab00fc0a7824d00ce0b9407c80011aea016c09580a501fe03540ae83e9038a1d4c10e9219062d07160f08e7881ab016c0a7806705ca0fa43c880d481ff03e401f814f049a019c13982e5000235d409582cb05e603fc34681490dc610ac84280b30fca1d8c2bc80eb0e6e21041af8543075e1d5430e8650825717040679085088a3b8a02dc5c100ce000407c8273049a00fc02d81c5210a2dd417c87e50eb2461c09581e31db2485410e8e8883c70f7c75e83af1da9071602d814f00ce00046ba80f905ca0bcc139824d007e033c3f28759230e07c40e2815d05f204ac1ef81e11ce907162a5923305f204ac1ef8e2d0e4639d2095c21d06ed03fe0a4842b14422bdc07dc1612562386a067c5c103c239ea02dc14f0596093403382f305ca03e400085c100b600fc0fe908507660ed4894405b807e07f46988149210a10ac1da80fb0d1a033c508805b1419033e0d480ce81f700fc0598af727160e4c20c80cb1621033e371868d06562b3c3118651108a20143f086a5153e014457840018002107c0a78067007e0eac90c80ce8003107c0a7806705ca00fc00083ab243235d47008951008e1cc48e8821d092204f428d4001800203fc73c40cf85ca113c14e8e0109a603ec10e85e9027900060a7806705ca09cc00080cf0742071401e812a838b16c472e952d285104ae2d88d37038a1d6c38994290aa239cc294812a8003033c0a7806707420b9413985b1006612140e28d370ec21d6c3a1872b0e2602042a8804b0a5207a40008f7482670004040412b9aea07a207cc06704e600142d880f9074204fc018817d0be6033c07f8119890a401207fc14f00ce09241728d7503c503e60a7806705ca35d407c81e12af903e60a780ff049a0b2c01f8bdd2a0603fc38c814f0b4200fc165824d17ba046420281731c0235d403382e505e6011c70282a5126e170c1cd80f909a504666dd809b10e503fe0a78067000a0b94126803f0166107c20c8051037235d41cc824903c62ae4abe8bd90296009c09580ff075a0ed487740ff8b622c4c6e28b0514261d4457e40d5a1ca04ca033c067029e093401f827b01fe0354056962509a503ee398950881ab053c12680ff000a486496982f7128e09ec06a82cb007e16ec2e180fb09a6046499786df03fa41d40f940ff829e093413d921901aa00fc22c80ff027e00140fe8173126e0f1488540ff8e622eec05692bd12a239e410e8717062103560a7824d007e019c8cd8be3060a0eac2928d7501aa09248ef80fe860b019c0a7824d04f600fc0a783cb270a245ca81935b177643ac18288da85570ed4155438782ca511a05fc163017d0c2613e863e85c30ed41d48ecc833700cc167414383720e944e641258f9a48b41058ac0820741d42b2854104e6040c22b83bd02be360402f8501008a0894184850922f9040e83a856502060adc2a08273235a046c1708125265e066c62994b102860c0467883870d0e2b021c3c5410e0a1f8a170d1ad1ca219fc1f080c0833741d408d8273235a17ac2b28103056615040928c530a4e066c560820b003e08940218940833709cc83a812518a646b43e6846c8287009405389cb0449040e2b2827320b20bdc0a181032ab5050e2b2827305ee416413683310207007422a40c18f9e2b02020c86b0082040c0a18386808301041b7819b1e0e072429681010eb21d6c1e8918b0e260e1c2a882e10b620304791438786de4312081c1431e5a040c0e885c326e6053c0af875308c5050e2a093d6820715d49b981c309ce05dc02087451e4603f4081844b1e4e500422e854726d5040e7978935002d039e104814e810f00dc0a7808704123c82043c037029e02cc08080fd002e4274059808721660ee4112875923160f9c85580e7232638c48e090a907f242b429593de810f088c64b8101010e15342a785c10206050c089829f0a420e1c2b485a7029911f64a18436806f00dc0a744698526005a155c2ab1c96391c1f18e4c85570aac3178e4488bf2c14509861f15d106960dc86c10ada490c69e8d532c4e) (q (ReplayFast.packedGroup 6 0x107c20a808912ea0b2c0578225051a10e411489c710c6118452b40718b8200e412682cb00b600044ba8071005a107c6828783051a02ba038c5c10002016c2d88cc506c601c432080d480e3016c2e08001061e16c41b18cc50be6006c01c824d059625842078137083e02ec05480010b82016c2dd885d0072348415d84fd17e9006e05f805b00021704072807101f2280400d849481f300e412680e5017e01c44b080f900b600042e080ff0202042c087878d00df0f9c037410f817e191c486828f02f9042e71d8e4f0566191cb0d890c8203000405f80390596052405d86471c9d03fe0fe8039049a02fc03880f9059600042d8814901760ed43238033081e0edc6888f5680e303e40728039049a02fc16586ff05da450c07f801d02160ed40808071076e1f72085c039059600041248f3501e205cc05d8e4a80e3039407c80ff000200743208039049a0b2c03881018dfe195c01c80f10492123a07fc0bf2c0a00e412682cb00b600042e085b11402331424a830f06c625143ee85f31a4246fa07cc0e50072093402d80010b821c14921827b003a1254682830f06c60f12072c02d077a00b40728038817f016c00085c107f600e4165805b000217042d880f3017e07f40b980f9049a02ec79c8f671eca3d6c2278559062a3d2a07cc5c100b6000420f84190b6203cc05f893b02863d4489c83e7226103ce1de802c81ab51142aa40398072053a05fc0010b820e8a01cc039005a0ef402d80010b8243141fd885d0c9e023404487bd0cb6213c91080bf09a502a67878f1307be3c2a02dc05b0152105406a405b80b60bcc02d82ed01e6092400085c1044a511c620913c81e7016c1c280a90b42106400e813b19a61daa038c173017636e202dc0a9049a01c420c82cb082a00b42e0840501f2258407987dd01fe040402d824911d639da02dc05b03ca1f74016817d0492564c475886301e21dc45fc41018152106400085c1096a482207fc4b32b4616a2079c0a9082a01c4202802d0002170407f871501e60ea472e8ecf07de0b8422784490e0e483c76440ff876a03ca07cc0a9082a0744202824d08320b2c01680010b821c5499980f315f60ed407c83ef194103e62a5847508f61e5a079c0a9080a105401680010e2a01c42e092fd07de44dc22784490e0e342c9078e631a623f2a038c0a9082a10642028409005a00042e082490b86245c0e9840f0092089489e88cb0436098479a8cfb00e103c600085c112a90356016814e819f4c0450887ad15ed02ee0b98041085e02e41c840a98002464c43a40658b8205cc03283ef0bb607f400085c10611019600085c103fa18fc13e8e3880bf285405c82ea80830c0c4318284805b00042e085b102be017c022802d00ca021c00b90c502022fb43a9804107da42ec52e8d5903a21c742e1846280cb09340168039025206d403280a903f62bc2054c07303f610bc181824102910196039802d007204a40da806502be017c008804504d602a416f84810dea0af427a88090f4a200c8b982490176014c18c820f05fe0df41a440bb8fde058450440a981522432055c4c309d502a60a48039000202a41be824927261602054c149000202a437c858104920a7c29f828a8153296c29b930080cb00b4094803900ca119c13580a905be2b141be9578815324341be8f1480cb00b401c812908ce09ac15e807300ca243454c82dd02c245cc3d083530dc211d42e0837d17de055c947832314c614da032c2bd05be1bbc0b982d71436145c1a9402d8002017c02285c1019e34141fd885d01561c642d080910b8600b41d483af017610344e380a902ca129424f806523424a8c41b8257073a34948d840a98002017c02285c1019e02ac38c840d138e21742d0801102be02442698167025e12d462b930312c100b6000805f008a170406785c31a0a25d442e80ab0e32168412682cb005a0244ac881d103e2234c054840f01aa134c34184b50c2a20dc24a82811fe502a62d08147049a0b2c00085c101520bcc168850d04fa3fca06ac5c100020b2c4ba959103e20744682840f04e6035406680e181e23fca06ac5c100020fec42e84950c8e0794267805a819f02ac38c80f9081203fc4e340ab849216ec02f80450b821c149218419005a00042d88373138e070468280ab03a24e4c11280af0a3a0a3406a40bb800217044a740ab802200042e083fb075e0ea411280ab0d9633fc4a6869880c7031c077405f849a017c09491b301c21c6406785a106f202ec031800101f2232ca2380f3021606d434c80b50b020a1c497830c8217170c048922503a2258cb0f40f3a36602ec070871906f2033c07c88cb00be04a4031815f06ba000413982c101e6021c912801700820facac884b1021d017e07087192366017c06789c701f203fe1c388ca81f3000443a40e1817646cc02f806306f200042e08705007209340dc82cb138e16ec12480f90a4e002c0f7822501561b2c07f82d10d46139422880ad01c2084c1f240ff853a0b9428e40f9807209248d9805f138e10643829243038216ec00080bb0b82018c1bc82250156194c07c830d0d3202d40b783fb1ac20ea44a640f9800245142e080910b62074420780cd04e6341406ac1cd1a6e1d847f987430216377205dc2492366035407c87190176033a07cce052366017c00085c10e0a00e492181b909f6) (ReplayFast.packedGroup 6 0x2e42f281eb16ea05549968496841f0e14594405f80be083c508405f80be0af404586410742084c98784c5268e0c0c3ff88030f8645cc217857b087a05841fb802100661272109c05f15e2083e02f82bd0d06022c0b9857b06ce2dd40a184ef24424d42101c08b0b2a1b941818a11019606a405c8d32827306e4318813880bf577420995c30d06132c02f88c50116165466e8203041e2b4c0ea8831059a2b0a107d2070115080e0458a1125822bba02fc05f004d03062a2808a8003000406041f380020d520f7c00106810176000805c82ef00040bb40598002016203fc00100fd022e000808a83cb00043d441e380021da20ccc0010331078600082a283b7000426c41d78002080a0e9c0011291074600084a0838b00045de41c380021aa2041c001010506f60008492836b0004241419b80022f2a0cac00108e10646000929e831b0004905416f8002109a0b6c00106a105a60008a5882a70004a7a4151800254320a1c001158105060008a40827700045b4412f80022cea095c001173904a60008c08824b00045e441238002317a08ec0010571043e00082a882170004534410780022efa080c001184903fe0008bac81f3000460f40f580022f7a079c001183103c60008b5c81cb000412540e1800208fa06ac0011769033e0008b58817f000451640bb80022d02052c00118f501f60008bcc80e30004609406f80021f62030c00100c101960008c2680b70004630405780022f4a02ac00116bd01060008c86807300045d4402d80022d5a015c4d10002018401586ab005a00e49178001037900e612293f700220892016c02d245e48b2016c6ab031606542b88225000201840e1844f0da632ea015c0010d4e1a8426f802b0bba1aac30884d1089e491c0e1806119761b4c112402b8002101c95384cd00c1008e000880c802b00040e140118002008c0238043002a004442f8437070a00ac30885ff029e12640208c890d421a9c01c8f5f00c2041c02d8cbb085a00b423780548083008c015885f0086011c969814f086e19cc26794fb043e000428a84a08057217c011804700860054059814f2432115c01582ef05ca0a7409293c88057486421b802b0f0e0492015c457086e1ad426784b3122a0e14a8e9075029e0b2c96980410dfa0d5c04b8168804708240a7821d10be00ac01186150539008e00080231aba217c10e802b059635d4104838500ae17fc22786a10d4e12640328ac105ee0dac251831e80cb00048dc81c300b70efc7af8e9c80af000410e80231aea1ca47008db50966082442f8437070a02cc48a858f20ea010437e809704b611dc6ec404180020af40bf871f10c61e8c52b8a3f23b20d3a015c0011aba027c6ba87291c0210dc01580d104d23cfc48a846f094100ae000861505de0b9448a84a11bfe09c2011c00101ce217c21b86b50bfe1844ad18ba5041208741c2802305ee00ac2998db5005900ae00092d30941008e073885f086e1ad42ff861125b22e9410482450dfa322c10c8357237212a44ad933b0a7600ac01183f08057000401580a508ee3222015c057005500e6000885f038500b61b085732231006e20484d4802739ec3468440800300e4020802d0036004c172805b00021704500818d00c9010600d805b0002170402080f303e201bc054800100b6170420a80390026107c02080f310ba170c172939308c608f44e381910f7101be00d85c100b6010401c801301e607c417282a70ef2295481140418036016c00085c102a6107c02085bb0b8601bc009803900360b94179817d00e212d4928866f049201f41f240718072004c179824d000217049198249044a123c8d5868080df00e400982f3083e0104000805b0b82006c50083b707420a540378537089e113406a406f8c2a004a020c3a10072004c1728273000216c403780f30082451414a8d37054e016c00085c11a0a004c13980e080df006c02d80010b8228041db806f089e004c01c9219052a000402d85c10036280420f83a104e6185422684ab12a207f427f958110c901be00d80bf00b6191c3c681fd000217040378e4e808302fc02d80010b8203cc3238494803700e400982f3049a0b2c0a4801b082a107c0b980bb008201c458584d715e101c637688631d22032c575401b80e200e4016801305e6093405f805b000217041b180cf0832006c1da8100819f004c00080bf005a01c401c82f3029211fc38c8143074a32fc30d834c80e300e400982f30292093416587dd05862ba450984190dde02e42648af880cb016c00085c1140203c473d88890892113c1f3878d1da6483c3b6401b889e02fc02d80010b820aaa009c001003601c412480cf00ca381422780130ac2075c29f406580720934038801b019e181c22687210a4a1be407985bb0bba113c2f7805b28aa09ec12482cb03ae091c1db85c1095e122c20a82bd00ca08c2067c07101e601c400d844d0072093412482cb00b6486406783a1083e113c255895101ca05f409190eb10c605fc14684fe81cb033c20f8039049a006c0389219089a016c22784ab12a20b2c0008bbb01763cea067c24d0492006c038921925a6113402d844f0f7612ac38c89510b421044091935b17760af401c82cb1cf20b5c07a80cf15e1035605f80010b8207f476f863f02da3b32038c2490072093402d80010b8201c45008d05005a)))) (q (q (ReplayFast.packedGroup 6 0x21406ac413021d02160428aed02922bc4ae18acf0c5604c4aee84b310be2bdc1818a110352022c03780b90af633241378add0416136c0ca81cf07820fd43e287c90f0a1cf415881bf02c102160a480852bce035457881b92b86577402c95b505e600e482c812315d2112c6a3412390be2bdc1c5810f84062baa06ac149010a0decaf3845b0606022c27386f1036204e41c58aeb0196165420183850559030649c8142816b190406040a58532458401c4097a04a11a486d407d852e02f401c40758aca0a7c01c405b8d2a20bc42992b280af0db44174041a68e1ffc41c87fd0f1e131433283250e8e4d7490f803904a62352014cd3f096600a469f84b30172238c3c48041024a188c210818503021d22020cd3f0966238c3c480b90e12046403980cb0e9206040ac8097033613ec210807c807f217c01c832d0a8e015c02d8283048a1ccc26e80548053046442f803f065a318c5ea8041048a032c141802916c100fe08c885f007e318c05c80cb0e920564aa48c7e807f046401f81230172032c3a481592a92029201fc6e50352046405c857b03422894aa48c5c807300fc0878075028206a401c812b082602d40bf8119031900e608780d5007e02d40bf80751a7e050426580b9007218243f89173173d043e08780d5016a05fc03a82451546290c505410f807e02d40bf811911c9035601f80b502fe0464486885f034902d605a8075007e217c087890d01aa04bcae1841316da2e8441882d3159504be06a810f121a02d401f95c3082601d430f8a311472110c505410f8c8202d403a803f10be035408781bb1062104c5d0410f81aa00fc05a810f0af604bc2098a388277118490c412f80ea0d1c01f885f07fe151c5dd410f81aa187c03a40d580ea00fc42f80d502820cac07fc57d259502d601f80b5068e217c35140b5816a05dc0978075035e00fcaee80ff021e050425982d30f4d04be03a8079007e217c06a81af121a3d8434e81830d2e050205ac18d007e217c05a80750c3e152451b410f807e570c09d407580ea00fc08c885f04aa06e40bf835b1a72064a03ac349121a151c087403f825e01d412a838506b600fc511930f02fd04be0978075121a151c1a4407580ea050c097818b1446243401f88d90a8e282a0c5c075144624340978547154501d603a8385031501d603a890d025e151c0b9418b846a01d6097803f250a20243d281d3048a05fc91f88ab00ea3d845dd4075807e04bc122817f247e4a1440487a500ea074c45582cb04fe48849a8818b1c25074e01f812f250a20243d28437002209140bf923f11560e147b08687072d01d61228075007e074c5b6817f10c60e1416241d380ea00fc518930f03a501d601f812f250a20243d2824502fe218c41f82d500ea4c3c5054075921a0e14565406380ea018a0e9c24502fd04be01f81e5121a1bb40e9817f021e0504122812f019207ae05c875c83cb074c511817e83a7074c486803f03ca20243d2872f0115079637a810f036213cc261814083a700fc07f92af0f4620140e9838501a9074e08781b10d4903fe1c280d50656050201fc1d3069e05fc07f803f1762187c51f403f82fe00fc1c28f611589078e1c290ea83a7288c07f88e5158900fe562803f03ca074a01fc0ff069e2b140f5801503a610dc0bf88ab0f461e6c39d87d123da07d459c81e306f60edc6a08b9b080a00fc51f81f30c3e238c39182b31762158c52b41e3869e03fc0bf88ab0f461cec0f18161147d078e1a780ff158a05fc455879f0f0a074c07f854703ee2434176808503c62d9a0fac5970fe607dc42b41f3958a136c52b957c83d7074c0f581e5158907ae03980ff069e05fc2b38b3e83cb03fc17a88e483c74db45d141d381fa039c04383af1725064e0c981f48377217c7b08aca82330bd439c409d82fa001404e8118833b0cd43cd40c18a9603020b2c19d0569046e08d8c29045a0404535816514862d2a0b2c11b185208b40808a6b06861f3c5f0411b823630841168101037629ac46c8b4b03a605945c441d382021bc41168be120b623220ddc11b086e133cad1411b94d6046c5f08101045a0d0c42f8c288237040408d8c2902ca19fc11687cf1696165c0648903104e47b41198201062d046e0b2867f232a1bec2668f5d252648dc91685830b1617ac08d91930d620dc430a84ac81cf0e8404393ad002e1ec43b18e8306de325c0738dee8357021c93e8016834b078c565416782aa074c2a581e4816b055405a81ab00de051417982f50372016438095c302ce06ec01184db0d6e0694231416782be024417a95dd0e02570c20587231ace103412d89c7094a07cc0b341ab816a0bcc17a806d037201640aa83a500de4b4c01185ad122e07640e8868b2a0502d60a78701037224ac12e8cc100b205541b48c75244a1a6405a828706b602e45224155827231240d58c0303d6083cae18155178d07ae0d58c03058e05dc45587a30e7607ac14d8a7a83d707ac107cc4f1c4605da0f5c1ab18060b1c1658139189229ec0d495dd05e612cc7fb87a6835705dc582855705ea151c627415585a62c1209cc4e70029017e1c2817300be2bdc09c820f0116094446e86f1057a13cc9808b7508ca13bc9109351156d04e602f808b2b8604e4209838515ee094458d8b1115b6032c4188131059a2b2c510808b15ee1bcc19b82510356) (ReplayFast.packedGroup 6 0x1cc40ca806e806b019c0368065016a05241d0854502de039403c8005061a0ec401a804329a20ebc798406780ca00040a180b5029200c40dc83a12496053c1b48dc1026a345c6c0806707423c640ec809480cf217c52d80750f9e082c99681150aa60892032c0b5029200c442f83a10a8a059c0b7884d01ca00e403c832d0e720914174800527261392031c84d0071015e02b807480b3061c10f40318742005200ec1fb1d41000604280010152020404788c50072007460e843d14c900760428001015202044628039003a019421e810a803b021400081b1015205b40478c8509e61ffc3e18081003a00c41b780590286063c0cf81b507820cfc1f9857b153900c60008085036202a40b6808f190a13cc3fe87cb078600c498880670102231401c801d086e134c041806314da30345a68159223a02b426d845908a648640a780b110c1018e1d081b102da13cc401917300c61ffc3e187fd0fda10f403880770d1d023e0008085015205b404080311f82231401c80ab087a02e40f580651a8a060c5a6808f255902ae0d8816d1f8213cc0858a6d0af64c444608a270d7a4a24047c7cf0159020e0d8816d1f8213cc401917300e6058407780eb021629b406480b3010615ec460868b0d7a4a22000c08f039602a4000408f849e02a41038663010a12dc08e816d010200741ca8159237a341c2bd86350852109417380210782050c2f78bab011d02a61c28080811f082c9d140778af606c446085930b2202cc2c386db18fa0fdc1e4818300ee10cc9454001849e081c08e8085237a00042124085803a020404283851845021600e8081010a023c0f1822f01f2016e372857b098e016a047c8c50101021600e8a668103020403383a1003a0214610811b045a06cc60d808f18524dd43ff91e70f861b7453584b70cc6056421e8489017205e493d83f6811f021408d8c1b0102007461086f1045a10dc0088a6b086223643fe8b4b0f1e046c60d81590de208b461c911d00e648645c4905b17c2185414e866d044a094c1008306810b031404040839ea60bc2040c01d023a03e408580830072020421e80648103020c0408073003a04040a880f90286021490c8b88810b042c08e80f502a62322041c08100e6042c080811d003a10dc018814f05ca041c04180650022030405c8888810700740a880f9023a10dc01884c51e864d1c07a88010f0a020c05982250416050a041c6231d2206142104081803a04040a880f9023a042c03ec1b10155019e00e801480af271403e4035957e030200ec031003a152401a401d80ae01cc01a801d0106297c42f815505b606e4b0c8d391fee2fec34a822080af015c01a801d10be00c42a482db02aa065c372857b23ee2fdc52f80b902c2290c1a184c70e6a1cec5a38bd70f8620e4417820b07ea16dc1e086bd12b23c743494057803a020a01dc503028500d600e8083006a1f5c0794035803a020c085815910be019425f811d035206e42468031003a05dc03c8059006a02e4947832d0072183caa040358216056442f8065097e047405c928f065a00e43079602803b0074042885f0062104c01a80710a8e30a460d822d0102302a01ac11d0216019409480f30c121fc48b98282803b104c00e8e0110be02144b28031006a00ec04d844f0c1e17f41de817d007216bc73c8d73011d00ee00e8d7503461c04018803b103608ac6e081d0807735d464b80f7077e079c01d8e7a806b325c00e808523de00d410e8701228652dc27040359aea1c0404d809f0146050c8a1865b296e019a00ed5dd003a104c042885f006a01c405c811d040e0b9c02b81ca80e3042c5368a6100ae299201ac0850346577403880312b8613e43808807006a1cfc64b81f1015100d640381c107aa0f4c01a80db028501c642f85ef0c1e031c01c95c301aa02e4065810d00e204a408380f3067604c43a840cb8352305c6068bc3183a032c19d813104cd04360d480b903420cb437288cf180d035608e820705ce21a40e540c7821629b4530886914c9021604281b91a72046c062c5470061021642f811d0216019405c84c70996104c09480cb010a05a461d80f4810b327495e403b873e49a428791dd007500c60188af110be2bdc06a81228103198c0bd403182e628440458303250a200c8b9803105062baa018c08115ba055c0458303250a1ffc8f3817911b22aa4217803115de0494190839716ea1f0c40087df09ce10dc09183a1018a0f041e683f306de031c567927b080a021448c91eb09364b62042c0850c822dec1fe40c7818e038c20287812232077443840c78c02097a062c5ad01c6139c09180850c821cb435b81b506f60e2c1c6878116f62a7c274825f223100c6045812307420c0c45d808115ba4a143fe87ed25aa056c0ab87ff23ce02143758c3903d605e41e48031018e0432040c08b06064a143ff91e702460e8404286eb117604ac1e38aef0a7a056461c81eb02f200c406380c501021224086c10d09d9020601886670cd6202c38d8080824b022c181812515ba0004577812f250a1ffc8f38a1102b24e1a097c12515ba000457784b91421049604580850dd60494181412b91760c0c045820b155205cc096412591922842091c0850c82020a087c06d08f9015e02b8bda810b021409c8a110292017c1798039060602141c2843d15ed0216578885f15ee)) (q (ReplayFast.packedGroup 6 0x38c35b89c702c649dc200402180360bbc17980010016052416580730062284c07d82c28037006c39c885f0042039c00581b9272a022c02f8001149e014c30f8de0803700841de8021001600b413983a101ce325c10483bb038e1d648c5827300c20fe4a0789390036193c80a4021802a1ce442f800b0042022c000803102aa284c30f82c2804306e414f87012b8618341b4889f1036015c33e8518803705ac6e4400b8016050c01082090036217c02881130d160152028c2730042014404391cd0ec21ebc7a280fc8037006c00a405592723c62028c00b0036000416c8039118a014200dc01b004301b4104822500420bcc01882730016050c104806300da08dc02a93d71e622ee452692351b963b4202ac00b0286082c01082e500c60a5446f40218016050c0a3820900420154046808900ca0bdc38b82b700d208e405382c880d3082425e805480cb050c17684bd00b708e421f89c680ab00e40058103001600840488143041201b434380d0807f0244176950f00f5008601c800b028601b4104893903e200841468054804304fc13b8068802f015409f400b80e6002c00b82e905ea00c40108176802f002c048803f04e607c40fd8017052609f4032805b090e400202dc03f04e60194005809100b651ac91e405b848a0a22005c00b003707ec073400b8412018c1e7803f036e0ba417a83590016091411280a7004a07c40a2805b051a09dc7be80d900d2035c1f3801b1eed016e01f8063036e0ba417a835900161dbc10483cf00b5002e044808d04e615fc6349393247a467c11e85050a22271c005861902c613f408a403f80720bbc01f406780624f5a031c063048a011403181b7077a0dfc048815f144600c41d8858504120894033855702ee288c17785470a61019e2c286fd09e2113c3644063876216141048143044a082c03181ef00620ef400a885f02b9018e0a185850412089411d820b00020dbc04382d900720ef400a8091052e0144ae18701106d016eaaf83ed1c19016602c828d24f10166271813e80ab09f47f540218a8e09d45e28245038600840d4868880a300c40ff402981161bac5108a19142a15ec331859506da00a2020c245005500fe2378066805b050c015c02d0042022c2cb802b007e010418c8a2103622302020c02d005600fc01081ad0116165c02088c104a1010646c808a807f0084142808b1652290c50d402b805a0084ad2928705d200fc50d802b05f62c72015ca2302922b543118039038a022c2cb8437002208445708c8b0f0e113c01580af1a0a047c1a2403fa50e569417482cb005a288c0e281490042022c2cb833d007e0c6418e81ad00a201040c282fb03aa188c045920110021ff43c28099055e19b412982ff027648da028c4b309720162020ca2302920c7431181c50dfa022c21b88e70ffa010417d81d48083022c2cb833d23da026411986610cda0804357811705fd00fe0458021007e2364443403f836e1bf4ad282e912b60b2c010808b0b2e00b421b82fb007e12cc6a29285205e04b41f387fd11b21fb450792d5143100fe04588fb0362288c0a486fd043e1ad4338866f0bde184421684af24b211cc1bd838d25e62c1a016c7090232217c010924308262134259808b0292437c01c802d0632288450a80c9120615ec2f88827105221a48f68839143208cc34d8201078e0afa016c08b02320524375884d0072217c0168251037a17c41968c04805b022c42f80c90352290c05c8b1101da1ccc3e583c32a922c8a010c021008100a643486430c8e38740884021828600a4016803f0982014407882590af606c401085ef145e10f401c82ef053d00fe0a18a23005a00a40a180f104b22d6c517805b065a018a016c029007e00b40288b6110be2d6a01fc0290286288c12c402d8052050c01692872b4a00e416582f505d22d0c517802901e21bc40a181b7098630e40f580b911ce01cc0c18523100244743c28279266e4cec5aa402d8052050c5118b608053151c01680730286038403c8177017e0154067884d082646e401c803f005101560708143017e00b403986ed0362130c0f584f3030a20043c291b90176188c210402d805a151c07080cf0dda01f405f402d80ee00e402a85f110be01c40a1854701c202fc19680b91e7a5524016405590be151c02a4077909a050a038c6eb0dc60152034c1f11edd019e0db91db113e155c012916500ad019609b81b7029901065048041156201940008119069606a442f8ab7011615ac0d08aad0062104c55540658696022c0208ab110be187c55b404182860d2c50480410072019421e8ab680cb010401c80510292282404586f106960bec5578159097210c440087ff0f0a479cad282cb05d22a940f586c502f2061413c9308808301049438ab680830144504808b00822a9c20e81b705de09848ed803122ca2aac012814e80a3288c0a14043a04a03f2009c0132af900d61da8004806300c401a83a507420244018803500a200e418080650762010c4a1838f0a15019601c803110be0e840b3832d02dd0146018803500a202d442f884d028600040218a5b0416043c1124043800200c41d080b510be15140b3816f01fe039201ac0650002050c05a803110be019c036803514b6082c11280f700ca019c018885f016a00d446d806d0286000452d820b044a0e840348127122e) (q (ReplayFast.packedGroup 6 0x1601380018596002c002800700720b9417982ef006200040a18051077e1c8c004821d00210026001800b243221840a48049044a08341f881a7037250e4030879f0f36005c3c28024800f000c02c8007123641f2002c00300164864004803905de050c009852510c2005430a802f16ea001409f84852332418200ac03900160bbc0a182f30062089449c8201002a217c5ba8333076e027200ac03905de0bcc0058015076e113c04e95a30321004e004800d804600e2004c029001209140158012801300a4292827300164864001800102860034017800700122184698838920c1003600681428053000c83a402783fa001a011c0030539004600180110c2e008c1318b74804b24b419b814927f63a1c026804f035e4d9c0ba8acd02ae2832006c9390019007e21b885f0006037200bc00b080a0c3a009d3230029002613b8008801b00e4001907d000e0ed44968003001a0a340c4400d8006005a003c0030016001414682771ca9000e0128003007200dc00683570016001c012804700060ba490c92d307e2399c0518364801b00940018039006e00940018007001a050c2f08525003e0874009800b23e20acca2b88f50e62076a009c00b10a9003600382230166000c01c80010016042423c8005008a37e401a93fb1d0e2d9404540078006001c006846b0016000c003800d06ae05940a5400d80ea001c001803900160424002813f0526288c018892d1a62403c8f890f2800f000c01c8025001600342f085250226050c11289390472082c06893bd020a0a84438844f00820e5c0028013022602dc00340138016456c0e487610e8600e420d8013051a048480581711e11004e7768f7b07de3df2006c003003a01b40a189390072002c084813f08f200141498035125a403a003c00b07461d043ac917b2692409c81083e71e21000e02980250026088c02382730016050c0008227043a007414a82e524324b4c3988195004e0114006806103720e9473383f1052201ac04985110a52176410b82f922ca490c2f3802900660e042ed868d007647fc0e68e531cc2001c2e5800280770e043ac875f230e209401d957f1f0500ce01e81cd0eb2461c01d81fd008500a6005878b007a07343ac875f230e209401940278026087400e82e5004a002c398819505e64b4c90c8223052a0b2c00083370286011c0598273011605240e386f30eb21d7c8c388250096018442f81b9074a399c1f8829100d6024c28885d9042e04f417c9165248619842f38029004e00cc72f85950339012e13980130446007414a81c70ec21cac3a182f30062002c9699219043a07443668915062e012c01e8054801b002c220803f1cf61d9401e88430ab61d643b091870e864614102800d1921004e009805385de0072009c2730016050c00e806d052a0304112915b0472082c0e687610ebe1d0c395882505e60b94018805310be06e40258ebf0b8a015422080130bed01565ba81330009014e0a1801d00da089410582e500160a54179915b04e600940e687610e8608ec11c80c100a61ad426794470369014e14a827303ae0e6c0828ddd009704fc01f8b748087002c7458e5315423a1201dc00b169248547ea914d094e3b62019c03320a241348278f851c6640f2019cb49242a451a012c03b00720074012800b048a0004019804323e21c5c1c28045064e0ca41df891714f50116005817c808700ec01980390083002cabe828d007f002c0214033804a091401d801d001600fc17b8641070a2eec002950300664fec492804b0a5207a4011403f8076007415082b305da00c401c800b074e07243ac917b280200fc011403b804a007403682950a4e002c17292d324320914aad845706624f2400f87cf0a3e00ec223853903be4c32016c1fd0016407a012c01d0286037c0128039001600b4011828d00825004021c1fd0b3101060058f73125a396a011c00b000a55f4a008022805b009401c801d0286037c016835700160e840188f910abe01bc206920c805b002c0168109190255f4a00403f851a3dcc9a48e5a805b002c0848ec707660012012c01d05de050a011c92d20050086139860f00cd0076005814e80370074005c021077a006c01c803f00160084020802318660162011c5ef0bc2008c016824501160524375802d011202340a28147059600e4039800105ee1c5c0508339056e4be401282c9097a099445f80c3016603a417f834d05d60c6c31084230b2a4b1c142879b10be07e4128402385da008c02d80cd1c0212f2020c00b00420e84021403f8042039c00d8039001600fc010800b0082017a01fc02d04d6091400040218042011400d803907623814084403783da00da010c209001601cc010808b007e00c41618051048a284c0cc8c3910be01fa028c2c301160b2c3ee885f08bd010ea008042807f002c00d8113004205cc0488145028e00e4176802305ea00fc30380cd0d160e0c1128571015d00fe010801b0072002c01f8d4728020cba021c01b190200e2010d1450036044c01c800b06d237040e487610f5e008400a885f0372227c4a380432a1e034c01881e08087006c01c9025012e010c04381ab07da10d2010c01b0072196c40d801503721c042ae889f0bba09b405e401b8036002c010802d0112023417782e500da0ef41dd805100c2217c07b84bd2326082c5ba80ae80a3) (ReplayFast.packedGroup 3 0xc2a08000800700e4000806d003e000c00c801b00420292000c01d000a00e41798007000a0004018800927ae00b2004c009000a00e46ba82e3000e001401c800900020114006861500620874001800b05ca486494088fe8013001c00280010072089402e800b1cf622241f6802c800f001401c800105e6001c10e800900161d9404d80930e62002c73d855b008a00e4001829d007e113c4168e7907c607f47494009800e087402380450072000c6ba86d1053a026c04f87311aea149430a844f0c0610ec0da8d3f0321001e112803900ba002c73d8889008a000c01f830b001d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35720 : (runProg 6 (evenMask 217) (s35720,get4 s35720 0) p35720).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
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
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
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
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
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
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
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
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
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
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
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
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [30] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 53] [30] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h18 h38 h52 h74 h76 h78 h82 h84 h86 h88 h94 h102 h104 h106 h108
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u50 := (R u52 (R u49 (R u18 Z2545 18) 49) 52)
  have u116 := (R u52 Z2647 52)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s35720 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3760,Z7342,(R u1 Z3 1)⟩,⟨Z1023,Z4896,Z1023,Z1023⟩,⟨(R Z2001 u40 40),Z5715,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2998,Z6626,Z2998,Z2998⟩⟩,⟨⟨(R Z165 u12 12),Z4044,Z7603,(R Z165 u12 12)⟩,⟨Z1298,(R Z5168 u78 78),Z1298,Z1298⟩,⟨Z2259,Z5869,Z2259,Z2259⟩,⟨Z3175,Z6783,Z3175,Z3175⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4374,(R Z7719 u94 94),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1465,(R Z5274 u84 84),Z1465,Z1465⟩,⟨(R u49 Z2521 49),(R Z6123 u74 74),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3296 127),(R Z6899 u74 74),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4757 u78 78),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1786,Z5536,Z1786,Z1786⟩,⟨(R u86 Z2783 86),Z6446,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3560,(R (R Z7071 u74 74) u94 94),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3813,(R Z7372 u108 108),(R u65 Z27 65)⟩,⟨(R u86 Z1112 86),(R (R Z5072 u78 78) u84 84),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u104 Z2074 104),Z5748,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u63 Z3024 63),(R Z6683 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4174 u78 78),(R (R Z7638 u94 94) u108 108),(R u65 Z225 65)⟩,⟨Z1341,(R Z5192 u78 78),Z1341,Z1341⟩,⟨Z2329,Z5992,Z2329,Z2329⟩,⟨Z3209,Z6819,Z3209,Z3209⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4462,Z7747,(R (R Z481 u12 12) u42 42)⟩,⟨Z1506,(R Z5305 u84 84),Z1506,Z1506⟩,⟨(R u113 Z2572 113),(R (R Z6152 u74 74) u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3335,Z6972,Z3335,Z3335⟩⟩,⟨⟨(R u79 Z753 79),(R Z4780 u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1818,Z5565,Z1818,Z1818⟩,⟨(R u127 Z2840 127),(R Z6503 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3617,(R Z7110 u74 74),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3860,Z7445,(R u18 (R u1 Z45 1) 18)⟩,⟨Z1167,(R Z5112 u78 78),Z1167,Z1167⟩,⟨(R u106 Z2113 106),Z5781,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3071,(R Z6720 u94 94),Z3071,Z3071⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z4216 u84 84),(R Z7662 u108 108),(R (R Z295 u78 78) u102 102)⟩,⟨Z1388,(R Z5229 u84 84),Z1388,Z1388⟩,⟨(R u38 Z2362 38),Z6040,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3248 127),Z6844,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4546,Z7796,(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5440,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u52 Z2654 52),Z6264,(R u52 Z2654 52),(R u52 Z2654 52)⟩,⟨Z3417,Z6992,Z3417,Z3417⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4827,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1871,Z5606,Z1871,Z1871⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6549 u108 108),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,⟨Z3671,(R Z7131 u74 74),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3885,(R Z7579 u94 94),(R u65 Z116 65)⟩,⟨Z1267,(R Z5140 u78 78),Z1267,Z1267⟩,⟨Z2197,Z5836,Z2197,Z2197⟩,⟨Z3124,(R Z6742 u74 74),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z344 79),Z4314,(R Z7691 u94 94),(R u79 Z344 79)⟩,⟨(R Z1418 u12 12),(R Z5254 u84 84),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6082 u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3264,(R Z6874 u108 108),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z658 79),Z4688,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5508,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2719 49),Z6402,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3495,Z7015,Z3495,Z3495⟩⟩,⟨⟨Z963,Z4858,Z963,Z963⟩,⟨(R u38 Z1931 38),Z5661,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2947 113),(R Z6584 u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3722,(R Z7169 u74 74),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3764,(R (R Z7348 u94 94) u108 108),(R u1 Z8 1)⟩,⟨(R (R Z1048 u17 17) u22 22),(R (R Z5058 u78 78) u84 84),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R u104 Z2007 104),Z5729,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z3004,(R Z6656 u108 108),Z3004,Z3004⟩⟩,⟨⟨(R u76 Z176 76),(R Z4130 u78 78),Z7608,(R u76 Z176 76)⟩,⟨(R u18 Z1303 18),(R Z5179 u78 78),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R (R Z2266 u12 12) u42 42),Z5890,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3190,Z6791,Z3190,Z3190⟩⟩,⟨⟨(R u1 Z411 1),Z4406,(R Z7728 u94 94),(R u1 Z411 1)⟩,⟨Z1490,(R Z5287 u84 84),Z1490,Z1490⟩,⟨(R u113 Z2527 113),(R Z6131 u74 74),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3300 127),(R Z6921 u94 94),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4765 u78 78),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1791,Z5540,Z1791,Z1791⟩,⟨(R u86 Z2794 86),Z6454,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3578,(R (R Z7096 u74 74) u94 94),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3827,(R Z7391 u108 108),(R u65 Z32 65)⟩,⟨Z1141,(R Z5094 u78 78),Z1141,Z1141⟩,⟨(R u104 (R Z2079 u102 102) 104),Z5752,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u63 Z3035 63),(R Z6688 u108 108),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4182 u78 78),Z7643,(R u65 Z233 65)⟩,⟨Z1356,(R Z5211 u84 84),Z1356,Z1356⟩,⟨Z2342,Z6000,Z2342,Z2342⟩,⟨Z3217,Z6828,Z3217,Z3217⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z4492,(R Z7761 u108 108),(R (R Z485 u12 12) u42 42)⟩,⟨Z1513,(R Z5309 u84 84),Z1513,Z1513⟩,⟨Z2594,(R Z6163 u74 74),Z2594,Z2594⟩,⟨Z3352,(R Z6977 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z760 15),Z4799,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u52 Z1826 52),Z5578,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u127 Z2849 127),(R (R Z6516 u94 94) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3632,(R Z7116 u74 74),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3866,Z7452,(R (R Z87 u74 74) u82 82)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z5116 u78 78),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u106 Z2167 106),Z5785,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u52 Z3086 52),(R Z6726 u108 108),(R u52 Z3086 52),(R u52 Z3086 52)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4236 u84 84),(R Z7673 u108 108),(R u15 Z308 15)⟩,⟨Z1393,(R Z5233 u84 84),Z1393,Z1393⟩,⟨(R Z2371 u42 42),(R Z6058 u94 94),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u127 Z3252 127),Z6850,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),Z4576,(R Z7811 u108 108),(R u76 (R Z612 u74 74) 76)⟩,⟨Z1619,Z5458,Z1619,Z1619⟩,⟨(R u52 Z2666 52),Z6280,(R u52 Z2666 52),(R u52 Z2666 52)⟩,⟨Z3455,Z6997,Z3455,Z3455⟩⟩,⟨⟨(R (R (R u18 (R Z887 u17 17) 18) u22 22) u50 50),Z4836,(R (R (R u18 (R Z887 u17 17) 18) u22 22) u50 50),(R (R (R u18 (R Z887 u17 17) 18) u22 22) u50 50)⟩,⟨(R u38 Z1880 38),Z5629,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u49 Z2917 49),Z6556,(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3679,(R Z7136 u74 74),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3982 u84 84),(R Z7586 u94 94),(R u65 Z127 65)⟩,⟨Z1282,(R Z5145 u78 78),Z1282,Z1282⟩,⟨Z2214,Z5856,Z2214,Z2214⟩,⟨(R u63 Z3137 63),(R Z6747 u74 74),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z374 u24 24),Z4328,(R Z7696 u94 94),(R Z374 u24 24)⟩,⟨(R u76 Z1426 76),(R Z5258 u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2466,Z6095,Z2466,Z2466⟩,⟨(R u63 Z3268 63),Z6880,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z676,Z4708,Z676,Z676⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5518,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2733 113),Z6410,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3505,(R Z7030 u108 108),Z3505,Z3505⟩⟩,⟨⟨(R Z967 u84 84),Z4865,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u38 Z1941 38),Z5670,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u113 Z2956 113),Z6596,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3730,Z7320,Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3771,Z7353,(R u65 Z19 65)⟩,⟨(R u86 Z1057 86),(R (R Z5062 u78 78) u84 84),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2029,Z5739,Z2029,Z2029⟩,⟨(R u106 Z3008 106),Z6668,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4142 u78 78),Z7622,(R Z190 u84 84)⟩,⟨Z1307,(R Z5184 u78 78),Z1307,Z1307⟩,⟨Z2303,(R Z5957 u74 74),Z2303,Z2303⟩,⟨Z3197,Z6809,Z3197,Z3197⟩⟩,⟨⟨(R u1 Z426 1),Z4419,(R Z7736 u108 108),(R u1 Z426 1)⟩,⟨(R Z1494 u94 94),(R Z5291 u84 84),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2531 113),(R Z6138 u74 74),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3319,(R Z6927 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z745 79),(R Z4770 u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1799,Z5546,Z1799,Z1799⟩,⟨(R u63 Z2808 63),(R Z6474 u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3591,(R Z7101 u74 74),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3832,(R Z7418 u108 108),(R u1 Z37 1)⟩,⟨(R Z1151 u24 24),(R Z5102 u78 78),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2099,Z5766,Z2099,Z2099⟩,⟨(R u127 Z3050 127),Z6700,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z244,(R Z4196 u84 84),Z7648,Z244⟩,⟨Z1366,(R Z5218 u84 84),Z1366,Z1366⟩,⟨Z2347,Z6016,Z2347,Z2347⟩,⟨(R Z3226 u94 94),(R Z6833 u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 Z531 15),Z4516,(R Z7771 u108 108),(R u15 Z531 15)⟩,⟨(R Z1522 u22 22),Z5419,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u113 Z2632 113),Z6236,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3378,(R Z6982 u94 94),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z767 15),Z4811,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1833,Z5583,Z1833,Z1833⟩,⟨Z2859,Z6535,Z2859,Z2859⟩,⟨Z3641,(R (R Z7120 u74 74) u94 94),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3875,(R Z7482 u108 108),(R u1 Z91 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5126 u78 78),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R (R u106 Z2183 106) u108 108),Z5823,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨Z3094,(R Z6732 u74 74),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z318 15),(R Z4242 u84 84),(R Z7678 u108 108),(R u15 Z318 15)⟩,⟨Z1398,(R Z5237 u84 84),Z1398,Z1398⟩,⟨(R u106 Z2386 106),Z6063,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3256 127),Z6855,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4628,(R Z7844 u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1629,Z5470,Z1629,Z1629⟩,⟨(R u52 (R Z2670 u50 50) 52),Z6292,(R u52 (R Z2670 u50 50) 52),(R u52 (R Z2670 u50 50) 52)⟩,⟨Z3462,(R Z7004 u108 108),Z3462,Z3462⟩⟩,⟨⟨Z922,Z4848,Z922,Z922⟩,⟨Z1917,Z5650,Z1917,Z1917⟩,⟨(R u49 Z2927 49),Z6566,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3686,(R Z7144 u74 74),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z139,Z4006,Z7591,Z139⟩,⟨Z1287,(R Z5151 u78 78),Z1287,Z1287⟩,⟨(R Z2236 u108 108),Z5860,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3152 127),Z6769,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4354,(R Z7701 u94 94),(R (R Z379 u24 24) u40 40)⟩,⟨Z1433,(R Z5264 u84 84),Z1433,Z1433⟩,⟨Z2477,(R Z6106 u74 74),Z2477,Z2477⟩,⟨(R u63 Z3272 63),(R Z6889 u74 74),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z689,Z4716,Z689,Z689⟩,⟨(R (R Z1736 u42 42) u50 50),Z5522,(R (R Z1736 u42 42) u50 50),(R (R Z1736 u42 42) u50 50)⟩,⟨(R u113 Z2745 113),Z6420,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3521,(R (R Z7057 u74 74) u94 94),Z3521,Z3521⟩⟩,⟨⟨(R u52 (R u18 Z974 18) 52),Z4878,(R u52 (R u18 Z974 18) 52),(R u52 (R u18 Z974 18) 52)⟩,⟨(R (R u38 Z1945 38) u40 40),Z5704,(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨Z2978,Z6607,Z2978,Z2978⟩,⟨Z3738,Z7328,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3794,Z7361,(R u65 Z23 65)⟩,⟨Z1065,(R (R Z5068 u78 78) u84 84),Z1065,Z1065⟩,⟨(R u104 Z2064 104),Z5744,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z3013,(R Z6675 u108 108),Z3013,Z3013⟩⟩,⟨⟨(R u1 Z201 1),(R Z4152 u78 78),Z7629,(R u1 Z201 1)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5188 u78 78),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2319,Z5968,Z2319,Z2319⟩,⟨Z3201,Z6814,Z3201,Z3201⟩⟩,⟨⟨(R u65 Z450 65),Z4428,Z7742,(R u65 Z450 65)⟩,⟨Z1499,(R Z5301 u84 84),Z1499,Z1499⟩,⟨(R u113 Z2536 113),(R Z6147 u74 74),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3325,Z6961,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z749 79),(R Z4774 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1813,Z5550,Z1813,Z1813⟩,⟨(R u63 Z2824 63),(R Z6494 u94 94),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3613,(R Z7106 u74 74),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3847,(R Z7429 u108 108),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u88 Z1158 88),(R Z5107 u78 78),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2107 u42 42),Z5777,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3061 127),(R Z6713 u74 74),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4210 u84 84),Z7656,(R u38 Z262 38)⟩,⟨Z1375,(R Z5222 u84 84),Z1375,Z1375⟩,⟨Z2352,Z6027,Z2352,Z2352⟩,⟨(R u63 Z3232 63),(R Z6838 u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4538,(R Z7789 u108 108),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5427,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2636 113),(R Z6252 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3395,(R (R Z6987 u94 94) u108 108),Z3395,Z3395⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4822,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1848,Z5594,Z1848,Z1848⟩,⟨(R u88 Z2889 88),Z6540,(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3649,(R (R Z7126 u74 74) u94 94),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3881,(R Z7573 u108 108),(R u1 Z103 1)⟩,⟨(R Z1259 u17 17),(R Z5135 u78 78),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u108 108),Z5827,(R (R u106 (R Z2188 u74 74) 106) u108 108),(R (R u106 (R Z2188 u74 74) 106) u108 108)⟩,⟨(R Z3120 u108 108),(R (R Z6737 u74 74) u94 94),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4248 u84 84),Z7684,(R u79 Z335 79)⟩,⟨Z1405,(R Z5245 u84 84),Z1405,Z1405⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6068,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3260 127),Z6861,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4648,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u88 Z1650 88),Z5503,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2706 49),(R Z6330 u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3488,Z7010,Z3488,Z3488⟩⟩,⟨⟨(R Z940 u17 17),Z4854,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R Z1922 u102 102),Z5655,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2935,Z6572,Z2935,Z2935⟩,⟨Z3703,(R Z7162 u74 74),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z160,Z4032,Z7596,Z160⟩,⟨Z1294,(R Z5155 u78 78),Z1294,Z1294⟩,⟨Z2241,Z5865,Z2241,Z2241⟩,⟨(R u127 Z3163 127),Z6775,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u104 Z392 104),Z4364,(R Z7708 u94 94),(R u104 Z392 104)⟩,⟨Z1447,(R Z5269 u84 84),Z1447,Z1447⟩,⟨(R u104 Z2495 104),(R Z6112 u74 74),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3292 127),(R Z6893 u74 74),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z693,Z4732,Z693,Z693⟩,⟨(R Z1761 u102 102),Z5530,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u38 Z2761 38),(R Z6432 u108 108),(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3540,(R (R Z7063 u74 74) u108 108),Z3540,Z3540⟩⟩,⟨⟨(R u18 Z984 18),Z4891,(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z1977,Z5711,Z1977,Z1977⟩,⟨(R (R Z2991 u42 42) u50 50),Z6616,(R (R Z2991 u42 42) u50 50),(R (R Z2991 u42 42) u50 50)⟩,⟨Z3749,Z7333,Z3749,Z3749⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3761,(R Z7343 u94 94),(R u1 Z4 1)⟩,⟨(R (R Z1044 u17 17) u22 22),Z4899,(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨(R Z2002 u40 40),Z5716,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u106 Z3001 106),Z6627,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R Z166 u12 12),Z4048,Z7604,(R Z166 u12 12)⟩,⟨(R u18 Z1299 18),(R Z5169 u78 78),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R Z2263 u42 42),Z5870,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3177,Z6784,Z3177,Z3177⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4378,(R (R Z7723 u94 94) u108 108),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1470,(R Z5275 u84 84),Z1470,Z1470⟩,⟨(R (R u49 (R Z2524 u17 17) 49) u50 50),(R (R Z6126 u74 74) u94 94),(R (R u49 (R Z2524 u17 17) 49) u50 50),(R (R u49 (R Z2524 u17 17) 49) u50 50)⟩,⟨(R u127 Z3297 127),(R Z6900 u74 74),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4758 u78 78),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1787,Z5537,Z1787,Z1787⟩,⟨(R u86 Z2788 86),Z6447,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3572,(R Z7076 u74 74),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3817,Z7375,(R u65 Z28 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z5088 u78 78),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u104 Z2076 104),Z5749,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u63 Z3025 63),(R Z6684 u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4176 u78 78),(R Z7639 u94 94),(R u65 Z226 65)⟩,⟨Z1344,(R Z5208 u84 84),Z1344,Z1344⟩,⟨Z2330,Z5995,Z2330,Z2330⟩,⟨Z3211,Z6820,Z3211,Z3211⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z4464,(R Z7754 u108 108),(R (R Z482 u12 12) u42 42)⟩,⟨Z1507,(R Z5306 u84 84),Z1507,Z1507⟩,⟨(R u113 Z2573 113),(R Z6155 u74 74),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3341,Z6973,Z3341,Z3341⟩⟩,⟨⟨(R u79 Z754 79),(R Z4781 u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1820,Z5573,Z1820,Z1820⟩,⟨(R u127 Z2841 127),(R Z6511 u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3618,(R Z7112 u74 74),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3861,(R Z7448 u108 108),(R u65 Z62 65)⟩,⟨Z1181,(R Z5113 u78 78),Z1181,Z1181⟩,⟨(R u106 Z2115 106),Z5782,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u52 Z3073 52),Z6721,(R u52 Z3073 52),(R u52 Z3073 52)⟩⟩,⟨⟨Z300,(R Z4224 u84 84),Z7663,Z300⟩,⟨Z1389,(R Z5230 u84 84),Z1389,Z1389⟩,⟨(R u38 Z2363 38),Z6043,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3249 127),Z6846,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4548,Z7806,(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5441,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u52 Z2655 52),Z6270,(R u52 Z2655 52),(R u52 Z2655 52)⟩,⟨Z3418,Z6993,Z3418,Z3418⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4832,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1873 38),Z5607,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6551 u108 108),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3672,(R (R Z7132 u74 74) u108 108),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3886,(R Z7580 u94 94),(R u65 Z117 65)⟩,⟨Z1268,(R Z5142 u78 78),Z1268,Z1268⟩,⟨Z2198,Z5837,Z2198,Z2198⟩,⟨(R u63 Z3127 63),(R (R Z6743 u74 74) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4318,(R (R Z7692 u94 94) u108 108),(R u79 Z346 79)⟩,⟨Z1421,(R Z5255 u84 84),Z1421,Z1421⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6083 u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3265 63),(R Z6876 u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4692,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5509,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2727 113),(R Z6406 u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3496,Z7025,Z3496,Z3496⟩⟩,⟨⟨(R Z964 u84 84),Z4860,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u38 Z1932 38),Z5662,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2952 113),Z6587,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3725,(R Z7172 u74 74),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3765,(R Z7349 u94 94),(R u1 Z9 1)⟩,⟨(R u86 Z1051 86),(R (R Z5059 u78 78) u84 84),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u104 Z2009 104),Z5730,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u106 Z3005 106),Z6659,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u76 Z178 76),(R Z4134 u78 78),Z7611,(R u76 Z178 76)⟩,⟨Z1304,(R Z5180 u78 78),Z1304,Z1304⟩,⟨(R (R Z2268 u12 12) u42 42),Z5915,(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z3194,Z6792,Z3194,Z3194⟩⟩,⟨⟨(R u1 Z414 1),Z4410,(R Z7729 u94 94),(R u1 Z414 1)⟩,⟨Z1491,(R Z5288 u84 84),Z1491,Z1491⟩,⟨(R u113 Z2528 113),(R Z6132 u74 74),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3316,Z6922,Z3316,Z3316⟩⟩,⟨⟨(R u79 Z742 79),(R Z4766 u78 78),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1796,Z5541,Z1796,Z1796⟩,⟨(R u86 Z2797 86),Z6455,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3579,(R Z7097 u74 74),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3829,Z7394,(R u65 Z34 65)⟩,⟨Z1142,(R Z5098 u78 78),Z1142,Z1142⟩,⟨(R u104 (R Z2080 u102 102) 104),Z5762,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u63 Z3037 63),Z6695,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4184 u78 78),Z7644,(R u65 Z237 65)⟩,⟨Z1357,(R Z5212 u84 84),Z1357,Z1357⟩,⟨Z2343,Z6007,Z2343,Z2343⟩,⟨Z3220,(R Z6829 u94 94),Z3220,Z3220⟩⟩,⟨⟨Z512,Z4498,(R Z7762 u108 108),Z512⟩,⟨Z1516,(R Z5310 u84 84),Z1516,Z1516⟩,⟨(R u52 (R u49 Z2597 49) 52),(R Z6164 u74 74),(R u52 (R u49 Z2597 49) 52),(R u52 (R u49 Z2597 49) 52)⟩,⟨Z3357,Z6978,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z761 15),Z4802,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1827,Z5579,Z1827,Z1827⟩,⟨(R u127 Z2850 127),(R Z6519 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3633,(R Z7117 u74 74),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z88,Z3868,Z7467,Z88⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5117 u78 78),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u106 Z2168 106),Z5786,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3087,Z6727,Z3087,Z3087⟩⟩,⟨⟨(R u15 Z309 15),(R Z4238 u84 84),Z7674,(R u15 Z309 15)⟩,⟨Z1394,(R Z5234 u84 84),Z1394,Z1394⟩,⟨(R u106 Z2375 106),(R Z6059 u94 94),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3253 127),(R Z6851 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u108 108),Z4578,Z7813,(R (R u76 (R Z613 u74 74) 76) u108 108)⟩,⟨Z1622,Z5462,Z1622,Z1622⟩,⟨(R u52 Z2667 52),Z6288,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3456,Z6999,Z3456,Z3456⟩⟩,⟨⟨(R (R u18 (R Z888 u17 17) 18) u50 50),Z4838,(R (R u18 (R Z888 u17 17) 18) u50 50),(R (R u18 (R Z888 u17 17) 18) u50 50)⟩,⟨Z1897,Z5640,Z1897,Z1897⟩,⟨(R u49 Z2920 49),Z6562,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3680,(R (R Z7140 u74 74) u108 108),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3984 u84 84),(R Z7587 u94 94),(R u65 Z128 65)⟩,⟨Z1283,(R Z5146 u78 78),Z1283,Z1283⟩,⟨Z2229,Z5857,Z2229,Z2229⟩,⟨(R u63 Z3138 63),Z6764,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4346,(R Z7697 u94 94),(R (R Z376 u24 24) u40 40)⟩,⟨Z1427,(R Z5260 u84 84),Z1427,Z1427⟩,⟨Z2467,Z6096,Z2467,Z2467⟩,⟨(R u63 Z3269 63),Z6883,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z682,Z4710,Z682,Z682⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5519,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2738 113),Z6411,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3506,Z7032,Z3506,Z3506⟩⟩,⟨⟨Z969,Z4866,Z969,Z969⟩,⟨(R u38 Z1942 38),Z5671,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u113 Z2958 113),Z6598,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3732,(R Z7321 u94 94),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3773,Z7354,(R u65 Z20 65)⟩,⟨(R u86 Z1058 86),(R (R Z5063 u78 78) u84 84),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u104 Z2061 104),Z5740,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z3009,Z6670,Z3009,Z3009⟩⟩,⟨⟨Z194,(R Z4146 u78 78),(R Z7623 u108 108),Z194⟩,⟨(R u18 Z1308 18),(R Z5185 u78 78),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2304,(R Z5958 u74 74),Z2304,Z2304⟩,⟨Z3198,Z6810,Z3198,Z3198⟩⟩,⟨⟨(R u65 Z446 65),Z4420,Z7737,(R u65 Z446 65)⟩,⟨(R Z1495 u94 94),(R Z5298 u84 84),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2532 113),(R Z6139 u74 74),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3320,Z6930,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z746 79),(R Z4771 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1808,Z5547,Z1808,Z1808⟩,⟨(R u63 Z2811 63),(R Z6476 u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3595,(R (R Z7102 u74 74) u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3837,Z7422,(R u18 (R u1 Z38 1) 18)⟩,⟨(R Z1153 u24 24),(R Z5103 u78 78),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2102,Z5774,Z2102,Z2102⟩,⟨(R u127 Z3051 127),Z6710,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z247,(R Z4198 u84 84),Z7650,Z247⟩,⟨Z1369,(R Z5219 u84 84),Z1369,Z1369⟩,⟨Z2348,Z6023,Z2348,Z2348⟩,⟨(R Z3227 u94 94),(R (R Z6834 u94 94) u108 108),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4524,Z7774,(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1525 u22 22),Z5420,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2633 113),Z6242,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3392,(R Z6983 u94 94),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z768 15),Z4815,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u52 Z1834 52),Z5584,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u52 Z2860 52),Z6536,(R u52 Z2860 52),(R u52 Z2860 52)⟩,⟨Z3642,(R (R Z7122 u74 74) u94 94),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3878,Z7485,(R u1 Z92 1)⟩,⟨Z1235,(R Z5127 u78 78),Z1235,Z1235⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u108 108),Z5824,(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R u106 (R Z2184 u74 74) 106) u108 108)⟩,⟨Z3101,(R Z6733 u74 74),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z320 15),(R Z4244 u84 84),(R Z7680 u108 108),(R u15 Z320 15)⟩,⟨Z1399,(R Z5242 u84 84),Z1399,Z1399⟩,⟨(R (R Z2398 u78 78) u102 102),Z6064,(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨(R u127 Z3257 127),Z6857,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u108 108),Z4636,(R Z7845 u108 108),(R (R u76 (R Z617 u74 74) 76) u108 108)⟩,⟨(R Z1630 u24 24),Z5472,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u52 (R Z2671 u50 50) 52),Z6310,(R u52 (R Z2671 u50 50) 52),(R u52 (R Z2671 u50 50) 52)⟩,⟨Z3464,Z7005,Z3464,Z3464⟩⟩,⟨⟨Z934,Z4849,Z934,Z934⟩,⟨(R Z1918 u102 102),Z5651,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2929 49),Z6567,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3688,(R Z7148 u74 74),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z141,Z4008,(R Z7592 u108 108),Z141⟩,⟨Z1288,(R Z5152 u78 78),Z1288,Z1288⟩,⟨(R Z2237 u108 108),Z5861,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3153 127),Z6770,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u88 Z385 88),Z4356,(R Z7704 u94 94),(R u88 Z385 88)⟩,⟨(R u76 Z1436 76),(R Z5265 u84 84),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R Z2478 u40 40),(R Z6107 u74 74),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3273 63),(R (R Z6890 u74 74) u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z690,Z4720,Z690,Z690⟩,⟨(R u106 Z1752 106),Z5526,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2750,Z6426,Z2750,Z2750⟩,⟨Z3524,(R Z7058 u74 74),Z3524,Z3524⟩⟩,⟨⟨Z978,Z4879,Z978,Z978⟩,⟨(R (R u38 Z1946 38) u40 40),Z5706,(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨(R (R Z2986 u42 42) u50 50),(R Z6610 u108 108),(R (R Z2986 u42 42) u50 50),(R (R Z2986 u42 42) u50 50)⟩,⟨Z3739,Z7330,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3797,Z7362,(R u65 Z24 65)⟩,⟨Z1075,(R (R Z5069 u78 78) u84 84),Z1075,Z1075⟩,⟨(R u104 Z2065 104),Z5745,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z3018,(R Z6676 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z206 1),(R Z4160 u78 78),Z7632,(R u1 Z206 1)⟩,⟨(R (R Z1338 u74 74) u82 82),(R Z5189 u78 78),(R (R Z1338 u74 74) u82 82),(R (R Z1338 u74 74) u82 82)⟩,⟨Z2326,(R Z5985 u94 94),Z2326,Z2326⟩,⟨Z3202,Z6816,Z3202,Z3202⟩⟩,⟨⟨(R u65 Z452 65),Z4448,(R Z7743 u108 108),(R u65 Z452 65)⟩,⟨Z1501,(R Z5302 u84 84),Z1501,Z1501⟩,⟨(R u113 Z2537 113),(R Z6148 u74 74),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3326,Z6967,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z750 79),(R Z4776 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1814,Z5562,Z1814,Z1814⟩,⟨(R u63 Z2826 63),(R Z6495 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3614,(R (R Z7107 u74 74) u94 94),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3848,(R Z7434 u94 94),(R u1 Z42 1)⟩,⟨(R u88 Z1159 88),(R Z5109 u78 78),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2108 u42 42),Z5778,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3062 127),Z6715,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4211 u84 84),Z7658,(R Z268 u22 22)⟩,⟨Z1376,(R Z5223 u84 84),Z1376,Z1376⟩,⟨(R u38 Z2356 38),(R Z6030 u74 74),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3234 63),Z6839,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4540,(R Z7790 u108 108),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5428,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2645 u116 116),Z6255,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3397,(R Z6988 u94 94),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z793 79),Z4823,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u104 Z1851 104),Z5598,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6546,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3651,(R (R Z7127 u74 74) u94 94),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3882,Z7576,(R u1 Z104 1)⟩,⟨(R Z1260 u17 17),(R Z5136 u78 78),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2189,Z5828,Z2189,Z2189⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z6738 u74 74),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4250 u84 84),Z7687,(R u79 Z340 79)⟩,⟨Z1407,(R Z5246 u84 84),Z1407,Z1407⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6071,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3261 127),Z6862,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4676,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1655 u94 94),Z5504,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2707 49),Z6335,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3489,(R Z7011 u108 108),Z3489,Z3489⟩⟩,⟨⟨(R Z941 u17 17),Z4855,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1923,Z5657,Z1923,Z1923⟩,⟨(R u113 Z2940 113),Z6579,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3704,(R (R Z7163 u74 74) u108 108),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4034,Z7599,(R Z162 u12 12)⟩,⟨Z1295,(R Z5156 u78 78),Z1295,Z1295⟩,⟨Z2247,Z5866,Z2247,Z2247⟩,⟨(R u127 Z3164 127),Z6777,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u104 Z394 104),Z4366,(R Z7710 u94 94),(R u104 Z394 104)⟩,⟨Z1452,(R Z5271 u84 84),Z1452,Z1452⟩,⟨(R Z2503 u108 108),(R Z6118 u74 74),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3293 127),(R Z6895 u74 74),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z694,(R (R Z4751 u78 78) u84 84),Z694,Z694⟩,⟨Z1765,Z5531,Z1765,Z1765⟩,⟨(R u38 Z2767 38),Z6434,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3542,(R Z7064 u74 74),Z3542,Z3542⟩⟩,⟨⟨(R u52 (R u18 Z985 18) 52),Z4893,(R u52 (R u18 Z985 18) 52),(R u52 (R u18 Z985 18) 52)⟩,⟨Z1989,Z5712,Z1989,Z1989⟩,⟨Z2992,Z6621,Z2992,Z2992⟩,⟨Z3756,(R Z7338 u108 108),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3762,(R Z7344 u94 94),(R u1 Z5 1)⟩,⟨(R (R Z1045 u17 17) u22 22),Z4900,(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨(R u104 Z2004 104),Z5726,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z3002,(R Z6654 u108 108),Z3002,Z3002⟩⟩,⟨⟨(R Z167 u12 12),(R (R Z4122 u78 78) u84 84),Z7606,(R Z167 u12 12)⟩,⟨Z1300,(R Z5171 u78 78),Z1300,Z1300⟩,⟨(R (R Z2264 u12 12) u42 42),Z5871,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3182,Z6787,Z3182,Z3182⟩⟩,⟨⟨Z406,Z4384,(R (R Z7725 u94 94) u108 108),Z406⟩,⟨Z1471,(R Z5276 u84 84),Z1471,Z1471⟩,⟨(R u113 Z2525 113),(R (R Z6128 u74 74) u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3298 127),Z6919,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4763 u78 78),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1788,Z5538,Z1788,Z1788⟩,⟨Z2790,(R Z6450 u94 94),Z2790,Z2790⟩,⟨Z3575,(R (R Z7077 u74 74) u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3823,(R Z7383 u108 108),(R u65 Z29 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R Z5090 u78 78),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨(R u104 (R Z2077 u102 102) 104),Z5750,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u63 Z3030 63),(R Z6686 u108 108),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4178 u78 78),(R Z7641 u94 94),(R u65 Z227 65)⟩,⟨Z1349,(R Z5209 u84 84),Z1349,Z1349⟩,⟨Z2331,Z5996,Z2331,Z2331⟩,⟨Z3214,(R Z6824 u108 108),Z3214,Z3214⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z4470,Z7757,(R (R Z483 u12 12) u42 42)⟩,⟨Z1510,(R Z5307 u84 84),Z1510,Z1510⟩,⟨(R u113 Z2575 113),(R Z6156 u74 74),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3345,Z6974,Z3345,Z3345⟩⟩,⟨⟨(R u79 Z757 79),(R Z4782 u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u52 Z1821 52),Z5574,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u127 Z2846 127),(R (R Z6514 u94 94) u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3619,(R (R Z7113 u74 74) u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3863,Z7449,(R u65 Z65 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z5114 u78 78),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u106 Z2116 106),Z5783,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u52 Z3079 52),Z6722,(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4232 u84 84),Z7665,(R u15 Z302 15)⟩,⟨Z1390,(R Z5231 u84 84),Z1390,Z1390⟩,⟨Z2364,Z6050,Z2364,Z2364⟩,⟨(R u127 Z3250 127),Z6847,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u76 Z599 76),Z4552,(R Z7808 u108 108),(R u76 Z599 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5446,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u52 Z2664 52),Z6272,(R u52 Z2664 52),(R u52 Z2664 52)⟩,⟨Z3420,Z6995,Z3420,Z3420⟩⟩,⟨⟨(R (R u18 (R Z885 u17 17) 18) u22 22),Z4833,(R (R u18 (R Z885 u17 17) 18) u22 22),(R (R u18 (R Z885 u17 17) 18) u22 22)⟩,⟨(R u38 Z1874 38),Z5615,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2912,(R Z6552 u108 108),Z2912,Z2912⟩,⟨Z3674,(R Z7133 u74 74),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3978 u78 78),(R (R Z7583 u94 94) u108 108),(R u65 Z118 65)⟩,⟨Z1273,(R Z5143 u78 78),Z1273,Z1273⟩,⟨Z2203,Z5853,Z2203,Z2203⟩,⟨(R u63 Z3128 63),(R Z6744 u74 74),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z349,Z4322,(R Z7693 u94 94),Z349⟩,⟨(R u76 Z1423 76),(R Z5256 u84 84),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6087,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3266 63),(R Z6877 u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4696,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5510,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2731 113),(R Z6408 u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3498,(R Z7027 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R Z965 u84 84),Z4863,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u38 Z1933 38),Z5668,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2953 113),Z6588,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3726,Z7294,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3767,(R Z7351 u94 94),(R u1 Z12 1)⟩,⟨(R u86 Z1052 86),(R (R Z5060 u78 78) u84 84),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u104 Z2010 104),Z5731,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z3006,Z6660,Z3006,Z3006⟩⟩,⟨⟨(R u76 Z182 76),(R Z4136 u78 78),(R Z7618 u108 108),(R u76 Z182 76)⟩,⟨(R u18 Z1305 18),(R Z5182 u78 78),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2295,Z5955,Z2295,Z2295⟩,⟨Z3195,(R Z6807 u94 94),Z3195,Z3195⟩⟩,⟨⟨(R u1 Z415 1),Z4414,(R Z7732 u94 94),(R u1 Z415 1)⟩,⟨Z1492,(R Z5289 u84 84),Z1492,Z1492⟩,⟨(R u113 Z2529 113),(R Z6135 u74 74),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3317,Z6923,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z743 79),(R Z4767 u78 78),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1797,Z5543,Z1797,Z1797⟩,⟨(R Z2800 u102 102),Z6460,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3585,(R Z7098 u74 74),Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z35,Z3830,Z7397,Z35⟩,⟨Z1145,(R Z5099 u78 78),Z1145,Z1145⟩,⟨(R u104 (R Z2082 u102 102) 104),Z5763,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u127 Z3045 127),Z6696,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4188 u78 78),Z7646,(R u65 Z238 65)⟩,⟨Z1363,(R Z5214 u84 84),Z1363,Z1363⟩,⟨Z2344,(R Z6011 u108 108),Z2344,Z2344⟩,⟨Z3224,(R Z6830 u94 94),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z524 15),Z4500,Z7764,(R u15 Z524 15)⟩,⟨Z1519,(R Z5311 u84 84),Z1519,Z1519⟩,⟨(R u52 (R u49 Z2598 49) 52),(R Z6166 u74 74),(R u52 (R u49 Z2598 49) 52),(R u52 (R u49 Z2598 49) 52)⟩,⟨Z3359,Z6980,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z762 15),Z4808,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u52 Z1828 52),Z5581,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u127 Z2852 127),(R Z6531 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3637,(R (R Z7118 u74 74) u94 94),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3873,(R Z7474 u108 108),(R u1 Z89 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z5123 u78 78),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u106 Z2170 106),Z5787,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u52 Z3088 52),Z6729,(R u52 Z3088 52),(R u52 Z3088 52)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4239 u84 84),Z7676,(R u15 Z315 15)⟩,⟨Z1395,(R Z5235 u84 84),Z1395,Z1395⟩,⟨Z2377,(R Z6060 u94 94),Z2377,Z2377⟩,⟨(R u127 Z3254 127),Z6852,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u108 108),Z4584,Z7817,(R (R u76 (R Z614 u74 74) 76) u108 108)⟩,⟨(R Z1627 u24 24),Z5463,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u52 (R Z2668 u50 50) 52),Z6290,(R u52 (R Z2668 u50 50) 52),(R u52 (R Z2668 u50 50) 52)⟩,⟨Z3458,Z7000,Z3458,Z3458⟩⟩,⟨⟨(R (R (R u18 (R Z889 u17 17) 18) u22 22) u50 50),Z4844,(R (R (R u18 (R Z889 u17 17) 18) u22 22) u50 50),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u50 50)⟩,⟨Z1911,Z5644,Z1911,Z1911⟩,⟨(R u49 Z2921 49),Z6563,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3682,(R Z7141 u74 74),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3998,Z7588,(R u65 Z129 65)⟩,⟨Z1285,(R Z5147 u78 78),Z1285,Z1285⟩,⟨Z2230,Z5858,Z2230,Z2230⟩,⟨(R u63 Z3140 63),Z6767,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4348,(R Z7699 u94 94),(R (R Z377 u24 24) u40 40)⟩,⟨(R u76 Z1430 76),(R Z5262 u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2475 u40 40),Z6098,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3270 63),(R Z6885 u74 74),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z685,Z4712,Z685,Z685⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5520,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2743 113),Z6412,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3517,Z7036,Z3517,Z3517⟩⟩,⟨⟨(R u18 Z972 18),Z4867,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u38 Z1943 38),Z5702,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2961,Z6599,Z2961,Z2961⟩,⟨Z3733,Z7322,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3774,(R Z7357 u108 108),(R u65 Z21 65)⟩,⟨(R u86 Z1059 86),(R (R Z5065 u78 78) u84 84),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u104 Z2062 104),Z5741,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u106 Z3010 106),Z6671,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4148 u78 78),(R Z7626 u108 108),(R u1 Z199 1)⟩,⟨Z1318,(R Z5186 u78 78),Z1318,Z1318⟩,⟨Z2317,(R Z5959 u74 74),Z2317,Z2317⟩,⟨Z3199,Z6812,Z3199,Z3199⟩⟩,⟨⟨(R u65 Z447 65),Z4422,Z7739,(R u65 Z447 65)⟩,⟨(R Z1496 u94 94),(R Z5299 u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2534 113),(R Z6140 u74 74),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3323,Z6936,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z747 79),(R Z4772 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1809,Z5548,Z1809,Z1809⟩,⟨(R u63 Z2814 63),Z6477,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3596,(R Z7103 u74 74),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3842,Z7424,(R u1 Z39 1)⟩,⟨(R Z1154 u24 24),(R Z5104 u78 78),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2104 u42 42),Z5775,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3056 127),Z6711,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z249,(R Z4206 u84 84),Z7654,Z249⟩,⟨Z1370,(R Z5220 u84 84),Z1370,Z1370⟩,⟨(R u38 Z2350 38),Z6024,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R Z3228 u94 94),(R Z6835 u94 94),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4532,(R Z7782 u108 108),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1553,Z5421,Z1553,Z1553⟩,⟨(R u113 Z2634 113),Z6244,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3393,(R Z6984 u94 94),Z3393,Z3393⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4820,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u52 Z1838 52),Z5585,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u52 Z2870 52),Z6538,(R u52 Z2870 52),(R u52 Z2870 52)⟩,⟨Z3644,(R (R (R Z7123 u74 74) u94 94) u108 108),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3879,(R Z7567 u94 94),(R u1 Z100 1)⟩,⟨Z1236,(R Z5128 u78 78),Z1236,Z1236⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u108 108),Z5825,(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R u106 (R Z2185 u74 74) 106) u108 108)⟩,⟨Z3110,(R Z6735 u74 74),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z328 79),(R Z4246 u84 84),(R Z7681 u108 108),(R u79 Z328 79)⟩,⟨Z1401,(R Z5243 u84 84),Z1401,Z1401⟩,⟨Z2401,Z6065,Z2401,Z2401⟩,⟨(R u127 Z3258 127),(R Z6858 u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z618,Z4638,(R Z7848 u108 108),Z618⟩,⟨(R Z1631 u24 24),Z5497,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u52 (R Z2673 u50 50) 52),Z6311,(R u52 (R Z2673 u50 50) 52),(R u52 (R Z2673 u50 50) 52)⟩,⟨Z3465,Z7007,Z3465,Z3465⟩⟩,⟨⟨Z935,Z4851,Z935,Z935⟩,⟨(R Z1919 u102 102),Z5652,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2930 49),Z6568,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3697,(R Z7150 u74 74),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z147,Z4020,Z7593,Z147⟩,⟨(R u18 Z1290 18),(R Z5153 u78 78),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R Z2238 u108 108),Z5862,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3154 127),Z6771,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4358,(R Z7706 u94 94),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u76 Z1439 76),(R Z5266 u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2479 u40 40),(R Z6108 u74 74),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3274 63),(R Z6891 u74 74),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z691,Z4722,Z691,Z691⟩,⟨(R u106 Z1753 106),Z5528,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2753,Z6428,Z2753,Z2753⟩,⟨Z3525,(R Z7059 u74 74),Z3525,Z3525⟩⟩,⟨⟨(R u52 Z979 52),Z4889,(R u52 Z979 52),(R u52 Z979 52)⟩,⟨(R (R u38 Z1948 38) u40 40),Z5707,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R (R Z2989 u42 42) u50 50),(R Z6611 u108 108),(R (R Z2989 u42 42) u50 50),(R (R Z2989 u42 42) u50 50)⟩,⟨Z3746,Z7331,Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3799,(R Z7365 u108 108),(R u65 Z25 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z5070 u78 78) u84 84),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u104 Z2066 104),Z5746,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u63 Z3019 63),(R Z6681 u108 108),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4168 u78 78),(R Z7633 u94 94),(R u1 Z213 1)⟩,⟨(R (R (R Z1339 u74 74) u82 82) u94 94),(R Z5190 u78 78),(R (R (R Z1339 u74 74) u82 82) u94 94),(R (R (R Z1339 u74 74) u82 82) u94 94)⟩,⟨Z2327,(R Z5986 u94 94),Z2327,Z2327⟩,⟨Z3203,Z6817,Z3203,Z3203⟩⟩,⟨⟨(R Z455 u74 74),Z4454,Z7744,(R Z455 u74 74)⟩,⟨Z1503,(R Z5303 u84 84),Z1503,Z1503⟩,⟨(R u113 Z2538 113),(R (R Z6150 u74 74) u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3327,Z6970,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z751 79),(R Z4778 u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1815,Z5563,Z1815,Z1815⟩,⟨(R u127 Z2834 127),(R Z6496 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3615,(R Z7108 u74 74),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3849,(R (R Z7439 u94 94) u108 108),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u88 Z1161 88),(R Z5110 u78 78),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 Z2110 106),Z5779,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3063 127),Z6718,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u86 Z276 86),(R Z4212 u84 84),Z7659,(R u86 Z276 86)⟩,⟨Z1381,(R Z5224 u84 84),Z1381,Z1381⟩,⟨(R u38 Z2357 38),(R Z6031 u74 74),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3238 63),Z6840,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4542,Z7792,(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5429,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u52 Z2652 52),Z6256,(R u52 Z2652 52),(R u52 Z2652 52)⟩,⟨Z3399,(R Z6990 u94 94),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z794 79),Z4824,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u104 Z1857 104),Z5604,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u104 Z2899 104),Z6547,(R u104 Z2899 104),(R u104 Z2899 104)⟩,⟨Z3661,(R Z7128 u74 74),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z113,Z3883,Z7577,Z113⟩,⟨Z1262,(R Z5137 u78 78),Z1262,Z1262⟩,⟨Z2191,Z5830,Z2191,Z2191⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z6739 u74 74),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4251 u84 84),(R Z7688 u94 94),(R u79 Z341 79)⟩,⟨Z1409,(R Z5247 u84 84),Z1409,Z1409⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6072,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3262 127),(R Z6869 u108 108),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4680,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1659,Z5506,Z1659,Z1659⟩,⟨(R u49 Z2713 49),Z6346,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3491,Z7012,Z3491,Z3491⟩⟩,⟨⟨Z961,Z4856,Z961,Z961⟩,⟨(R u38 Z1929 38),Z5659,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2943 113),Z6580,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3706,(R (R Z7166 u74 74) u108 108),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4036,(R Z7600 u108 108),(R Z163 u12 12)⟩,⟨(R u18 Z1296 18),(R Z5166 u78 78),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2248,Z5867,Z2248,Z2248⟩,⟨(R u127 Z3165 127),Z6778,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4368,(R Z7711 u94 94),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1456,(R Z5272 u84 84),Z1456,Z1456⟩,⟨(R u49 Z2515 49),(R Z6119 u74 74),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3294 127),(R (R Z6896 u74 74) u108 108),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z695,(R Z4754 u78 78),Z695,Z695⟩,⟨Z1770,Z5532,Z1770,Z1770⟩,⟨(R (R Z2775 u22 22) u50 50),Z6436,(R (R Z2775 u22 22) u50 50),(R (R Z2775 u22 22) u50 50)⟩,⟨Z3543,(R Z7066 u74 74),Z3543,Z3543⟩⟩,⟨⟨(R u52 (R u18 Z986 18) 52),Z4894,(R u52 (R u18 Z986 18) 52),(R u52 (R u18 Z986 18) 52)⟩,⟨Z1990,Z5713,Z1990,Z1990⟩,⟨(R u106 Z2994 106),Z6623,(R u106 Z2994 106),(R u106 Z2994 106)⟩,⟨Z3758,Z7339,Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3763,(R Z7345 u94 94),(R u1 Z7 1)⟩,⟨(R (R Z1046 u17 17) u22 22),Z4901,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R u104 Z2006 104),Z5727,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u106 Z3003 106),(R Z6655 u108 108),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u76 Z172 76),(R (R Z4123 u78 78) u84 84),(R Z7607 u108 108),(R u76 Z172 76)⟩,⟨(R u18 Z1302 18),(R Z5178 u78 78),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R (R Z2265 u12 12) u42 42),Z5872,(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨Z3188,(R Z6788 u108 108),Z3188,Z3188⟩⟩,⟨⟨(R u1 Z408 1),Z4400,(R (R Z7726 u94 94) u108 108),(R u1 Z408 1)⟩,⟨Z1473,(R Z5286 u84 84),Z1473,Z1473⟩,⟨(R u113 Z2526 113),(R Z6130 u74 74),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3299 127),Z6920,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4764 u78 78),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1789,Z5539,Z1789,Z1789⟩,⟨(R u86 Z2792 86),(R Z6451 u94 94),(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3577,(R Z7081 u74 74),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3826,(R Z7390 u108 108),(R u65 Z30 65)⟩,⟨Z1129,(R Z5091 u78 78),Z1129,Z1129⟩,⟨(R u104 (R Z2078 u102 102) 104),Z5751,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u63 Z3031 63),(R Z6687 u108 108),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4180 u78 78),(R Z7642 u94 94),(R u65 Z232 65)⟩,⟨Z1350,(R Z5210 u84 84),Z1350,Z1350⟩,⟨Z2339,Z5999,Z2339,Z2339⟩,⟨Z3215,Z6825,Z3215,Z3215⟩⟩,⟨⟨(R Z484 u42 42),Z4472,(R Z7759 u108 108),(R Z484 u42 42)⟩,⟨Z1512,(R Z5308 u84 84),Z1512,Z1512⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6162 u74 74),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3351,Z6976,Z3351,Z3351⟩⟩,⟨⟨Z758,(R Z4783 u84 84),Z758,Z758⟩,⟨Z1822,Z5577,Z1822,Z1822⟩,⟨(R u127 Z2847 127),(R (R Z6515 u94 94) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3620,(R Z7114 u74 74),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3864,Z7451,(R u65 Z68 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z5115 u78 78),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2135,Z5784,Z2135,Z2135⟩,⟨(R u52 Z3085 52),Z6723,(R u52 Z3085 52),(R u52 Z3085 52)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4234 u84 84),Z7666,(R u15 Z305 15)⟩,⟨Z1392,(R Z5232 u84 84),Z1392,Z1392⟩,⟨(R u38 Z2368 38),Z6052,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3251 127),Z6848,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u76 Z608 76),Z4568,(R Z7810 u108 108),(R u76 Z608 76)⟩,⟨Z1606,Z5454,Z1606,Z1606⟩,⟨(R u52 Z2665 52),(R Z6276 u108 108),(R u52 Z2665 52),(R u52 Z2665 52)⟩,⟨Z3452,(R Z6996 u108 108),Z3452,Z3452⟩⟩,⟨⟨(R (R (R u18 (R Z886 u17 17) 18) u22 22) u50 50),Z4834,(R (R (R u18 (R Z886 u17 17) 18) u22 22) u50 50),(R (R (R u18 (R Z886 u17 17) 18) u22 22) u50 50)⟩,⟨(R u38 Z1879 38),Z5616,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u49 Z2914 49),Z6555,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3677,(R Z7135 u74 74),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3980 u78 78),(R Z7584 u94 94),(R u65 Z126 65)⟩,⟨Z1280,(R Z5144 u78 78),Z1280,Z1280⟩,⟨Z2212,Z5855,Z2212,Z2212⟩,⟨(R u63 Z3136 63),(R Z6746 u74 74),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z353,Z4326,(R Z7695 u94 94),Z353⟩,⟨Z1424,(R Z5257 u84 84),Z1424,Z1424⟩,⟨Z2454,Z6088,Z2454,Z2454⟩,⟨(R u63 Z3267 63),Z6879,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z669 u78 78),Z4704,(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5517,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2732 113),Z6409,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3501,(R Z7029 u108 108),Z3501,Z3501⟩⟩,⟨⟨(R Z966 u84 84),Z4864,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u38 Z1934 38),Z5669,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2955 113),Z6595,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3729,(R Z7296 u94 94),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3769,(R Z7352 u94 94),(R (R u1 Z18 1) u17 17)⟩,⟨(R u86 Z1053 86),(R (R Z5061 u78 78) u84 84),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u104 Z2013 104),Z5738,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u106 Z3007 106),Z6667,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u76 Z185 76),(R Z4138 u78 78),Z7619,(R u76 Z185 76)⟩,⟨(R u18 Z1306 18),(R Z5183 u78 78),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2300,Z5956,Z2300,Z2300⟩,⟨Z3196,Z6808,Z3196,Z3196⟩⟩,⟨⟨(R u1 Z424 1),Z4416,Z7733,(R u1 Z424 1)⟩,⟨Z1493,(R Z5290 u84 84),Z1493,Z1493⟩,⟨(R u113 Z2530 113),(R Z6136 u74 74),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3318,Z6924,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z744 79),(R Z4769 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1798,Z5545,Z1798,Z1798⟩,⟨Z2806,Z6463,Z2806,Z2806⟩,⟨Z3589,(R Z7099 u74 74),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3831,Z7413,(R u1 Z36 1)⟩,⟨(R Z1150 u24 24),(R Z5100 u78 78),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2083,Z5764,Z2083,Z2083⟩,⟨(R u127 Z3049 127),Z6699,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4194 u84 84),(R Z7647 u108 108),(R u65 Z239 65)⟩,⟨Z1364,(R Z5217 u84 84),Z1364,Z1364⟩,⟨Z2345,Z6015,Z2345,Z2345⟩,⟨(R Z3225 u94 94),(R Z6831 u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u15 Z530 15),Z4502,Z7768,(R u15 Z530 15)⟩,⟨(R Z1521 u22 22),(R Z5312 u84 84),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u49 Z2610 49),(R Z6168 u74 74),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3375,Z6981,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z766 15),Z4810,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u52 Z1832 52),Z5582,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨Z2855,(R Z6532 u94 94),Z2855,Z2855⟩,⟨Z3639,(R (R Z7119 u74 74) u94 94),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3874,(R Z7481 u108 108),(R u1 Z90 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5125 u78 78),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u106 Z2179 106),Z5788,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u52 Z3091 52),Z6730,(R u52 Z3091 52),(R u52 Z3091 52)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4240 u84 84),Z7677,(R u15 Z317 15)⟩,⟨Z1396,(R Z5236 u84 84),Z1396,Z1396⟩,⟨(R u106 Z2380 106),Z6062,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3255 127),Z6854,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),Z4588,(R Z7833 u108 108),(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,⟨(R Z1628 u24 24),Z5469,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u52 (R Z2669 u50 50) 52),Z6291,(R u52 (R Z2669 u50 50) 52),(R u52 (R Z2669 u50 50) 52)⟩,⟨Z3460,Z7001,Z3460,Z3460⟩⟩,⟨⟨Z917,Z4845,Z917,Z917⟩,⟨Z1912,Z5648,Z1912,Z1912⟩,⟨(R u49 Z2926 49),Z6564,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3684,(R Z7143 u74 74),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4002,Z7589,(R u65 Z130 65)⟩,⟨Z1286,(R Z5149 u78 78),Z1286,Z1286⟩,⟨Z2235,Z5859,Z2235,Z2235⟩,⟨(R u127 Z3151 127),(R Z6768 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4350,(R (R Z7700 u94 94) u108 108),(R (R Z378 u24 24) u40 40)⟩,⟨(R u76 Z1432 76),(R Z5263 u84 84),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R Z2476 u40 40),Z6099,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3271 63),(R Z6888 u74 74),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z688,Z4714,Z688,Z688⟩,⟨Z1712,Z5521,Z1712,Z1712⟩,⟨(R u113 Z2744 113),Z6416,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3519,(R Z7055 u74 74),Z3519,Z3519⟩⟩,⟨⟨(R u18 Z973 18),Z4877,(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R u38 Z1944 38),Z5703,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2965,Z6600,Z2965,Z2965⟩,⟨Z3735,Z7324,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3793,Z7360,(R u65 Z22 65)⟩,⟨Z1063,(R (R Z5067 u78 78) u84 84),Z1063,Z1063⟩,⟨(R u104 Z2063 104),Z5742,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u106 Z3011 106),(R Z6674 u108 108),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4150 u78 78),Z7628,(R u1 Z200 1)⟩,⟨(R (R (R Z1335 u74 74) u82 82) u94 94),(R Z5187 u78 78),(R (R (R Z1335 u74 74) u82 82) u94 94),(R (R (R Z1335 u74 74) u82 82) u94 94)⟩,⟨Z2318,(R Z5960 u74 74),Z2318,Z2318⟩,⟨Z3200,(R Z6813 u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z449 65),Z4426,Z7740,(R u65 Z449 65)⟩,⟨(R Z1497 u94 94),(R Z5300 u84 84),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2535 113),(R Z6146 u74 74),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3324,(R Z6960 u94 94),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z748 79),(R Z4773 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1812,Z5549,Z1812,Z1812⟩,⟨(R u63 Z2815 63),Z6491,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3602,(R Z7105 u74 74),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3843,Z7426,(R u1 Z40 1)⟩,⟨(R u88 Z1156 88),(R Z5105 u78 78),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2105 u42 42),Z5776,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3057 127),Z6712,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u38 Z256 38),(R Z4208 u84 84),(R Z7655 u108 108),(R u38 Z256 38)⟩,⟨Z1371,(R Z5221 u84 84),Z1371,Z1371⟩,⟨Z2351,Z6026,Z2351,Z2351⟩,⟨(R Z3229 u94 94),(R Z6837 u94 94),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4536,(R Z7787 u108 108),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5423,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2635 113),Z6248,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3394,(R Z6986 u94 94),Z3394,Z3394⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4821,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u104 Z1845 104),Z5586,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6539,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3647,(R (R Z7124 u74 74) u94 94),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3880,Z7568,(R u1 Z101 1)⟩,⟨(R Z1257 u17 17),(R Z5134 u78 78),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u108 108),Z5826,(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z6736 u74 74),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4247 u84 84),Z7683,(R u79 Z334 79)⟩,⟨Z1403,(R Z5244 u84 84),Z1403,Z1403⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6067,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3259 127),Z6859,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4644,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u88 Z1649 88),Z5500,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2700,Z6316,Z2700,Z2700⟩,⟨Z3467,Z7008,Z3467,Z3467⟩⟩,⟨⟨Z936,Z4853,Z936,Z936⟩,⟨(R Z1920 u102 102),Z5653,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2932 49),Z6571,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3699,(R Z7151 u74 74),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z153,Z4028,Z7595,Z153⟩,⟨(R u18 Z1293 18),(R Z5154 u78 78),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R Z2240 u108 108),Z5864,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3162 127),(R Z6774 u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u88 Z391 88),Z4362,(R (R Z7707 u94 94) u108 108),(R u88 Z391 88)⟩,⟨(R Z1442 u84 84),(R Z5267 u84 84),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u104 Z2494 104),(R Z6110 u74 74),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 Z3291 127),(R Z6892 u74 74),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z692,Z4724,Z692,Z692⟩,⟨(R u106 Z1758 106),Z5529,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2755,(R Z6430 u108 108),Z2755,Z2755⟩,⟨Z3536,(R Z7060 u74 74),Z3536,Z3536⟩⟩,⟨⟨(R u52 Z980 52),Z4890,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R (R u38 Z1950 38) u40 40),Z5709,(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R (R Z2990 u42 42) u50 50),Z6615,(R (R Z2990 u42 42) u50 50),(R (R Z2990 u42 42) u50 50)⟩,⟨Z3747,(R Z7332 u94 94),Z3747,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3800,Z7371,(R u65 Z26 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z5071 u78 78) u84 84),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u104 Z2073 104),Z5747,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u63 Z3023 63),(R Z6682 u108 108),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4172 u78 78),(R Z7635 u94 94),(R u65 Z221 65)⟩,⟨(R (R (R Z1340 u74 74) u82 82) u94 94),(R Z5191 u78 78),(R (R (R Z1340 u74 74) u82 82) u94 94),(R (R (R Z1340 u74 74) u82 82) u94 94)⟩,⟨Z2328,Z5991,Z2328,Z2328⟩,⟨Z3208,(R Z6818 u94 94),Z3208,Z3208⟩⟩,⟨⟨Z465,Z4458,Z7746,Z465⟩,⟨Z1504,(R Z5304 u84 84),Z1504,Z1504⟩,⟨(R u113 Z2540 113),(R (R Z6151 u74 74) u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3328,(R Z6971 u94 94),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z752 79),(R Z4779 u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1817,Z5564,Z1817,Z1817⟩,⟨(R u127 Z2837 127),(R Z6500 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3616,(R Z7109 u74 74),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3854,Z7444,(R u1 Z44 1)⟩,⟨(R u88 Z1162 88),(R Z5111 u78 78),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2112 106),Z5780,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3068,Z6719,Z3068,Z3068⟩⟩,⟨⟨(R u86 Z285 86),(R Z4215 u84 84),Z7661,(R u86 Z285 86)⟩,⟨Z1382,(R Z5225 u84 84),Z1382,Z1382⟩,⟨Z2358,(R Z6032 u74 74),Z2358,Z2358⟩,⟨(R u63 Z3247 63),(R Z6843 u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4544,Z7793,(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5430,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u52 Z2653 52),Z6260,(R u52 Z2653 52),(R u52 Z2653 52)⟩,⟨Z3413,(R Z6991 u94 94),Z3413,Z3413⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4825,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5605,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u88 Z2900 88),Z6548,(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3666,(R Z7129 u74 74),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3884,(R Z7578 u94 94),(R u65 Z115 65)⟩,⟨Z1265,(R Z5138 u78 78),Z1265,Z1265⟩,⟨Z2193,Z5835,Z2193,Z2193⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z6740 u74 74),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4252 u84 84),(R Z7689 u94 94),(R u79 Z343 79)⟩,⟨Z1412,(R Z5248 u84 84),Z1412,Z1412⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6079,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3263 127),Z6870,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4684,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5507,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2718 49),Z6347,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3493,Z7014,Z3493,Z3493⟩⟩,⟨⟨Z962,Z4857,Z962,Z962⟩,⟨(R u38 Z1930 38),Z5660,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2946 113),(R Z6583 u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3719,(R Z7168 u74 74),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z164,Z4038,Z7601,Z164⟩,⟨(R u18 Z1297 18),(R Z5167 u78 78),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2250,Z5868,Z2250,Z2250⟩,⟨(R u127 Z3166 127),(R Z6782 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u88 Z396 88),Z4370,(R (R Z7718 u94 94) u108 108),(R u88 Z396 88)⟩,⟨Z1464,(R Z5273 u84 84),Z1464,Z1464⟩,⟨(R u49 Z2518 49),(R Z6120 u74 74),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3295 127),(R Z6897 u74 74),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4756 u78 78),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1785,Z5534,Z1785,Z1785⟩,⟨Z2781,Z6445,Z2781,Z2781⟩,⟨Z3553,(R Z7067 u74 74),Z3553,Z3553⟩⟩,⟨⟨(R u52 Z990 52),Z4895,(R u52 Z990 52),(R u52 Z990 52)⟩,⟨(R Z1998 u40 40),Z5714,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u106 Z2997 106),Z6624,(R u106 Z2997 106),(R u106 Z2997 106)⟩,⟨Z3759,Z7341,Z3759,Z3759⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35720 ok35720)
